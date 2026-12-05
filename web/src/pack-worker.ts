// Download Lean library packs and inflate them straight into the runtime's shared memory, off the
// Lean worker's thread so several packs decompress in parallel.
import { cachedFetch, forget } from './asset-cache'
import type { PackEvent, PackRequest } from './protocol'

interface Download {
  url: string
  cache: string
  body: Promise<ReadableStream<BufferSource>>
}

// Downloads keep running while the Lean runtime boots: the unbounded queue buffers compressed
// data until the pack is stored.
const downloads = new Map<number, Download>()
// Cache copies of downloaded packs, written when loading is done.
const unsaved: (() => Promise<void>)[] = []

// Bytes received since the last report, sent at most every 100 ms.
let received = 0
let reportTimer: ReturnType<typeof setTimeout> | undefined
function count(bytes: number) {
  received += bytes
  reportTimer ??= setTimeout(() => {
    reportTimer = undefined
    self.postMessage({ type: 'downloaded', bytes: received } satisfies PackEvent)
    received = 0
  }, 100)
}

async function download(url: string, cache: string) {
  const { response, save } = await cachedFetch(url, cache)
  if (!response.ok || !response.body) throw new Error(`HTTP ${response.status} for ${new URL(url).pathname}`)
  const stream = response.body.pipeThrough(new TransformStream<BufferSource, BufferSource>({
    transform(chunk, controller) {
      count(chunk.byteLength)
      controller.enqueue(chunk)
    },
  // Unbounded on both sides, so chunks are counted as they arrive, not when they are inflated.
  }, new CountQueuingStrategy({ highWaterMark: Infinity }), new CountQueuingStrategy({ highWaterMark: Infinity })))
  unsaved.push(save)
  return stream
}

async function store(id: number, memory: WebAssembly.Memory, address: number, size: number) {
  const pack = downloads.get(id)
  downloads.delete(id)
  if (!pack) throw new Error('Lean library pack was not requested.')
  try {
    const reader = (await pack.body).pipeThrough(new DecompressionStream('gzip')).getReader()
    let offset = 0
    for (;;) {
      const { done, value } = await reader.read()
      if (done) break
      if (offset + value.length > size) throw new Error('Invalid Lean library pack.')
      // `memory.buffer` is re-read because the runtime may have grown the memory meanwhile.
      new Uint8Array(memory.buffer, address + offset, value.length).set(value)
      offset += value.length
    }
    if (offset !== size) throw new Error('Invalid Lean library pack.')
  } catch (error) {
    // A damaged copy must not stay cached; the next load downloads it again.
    await forget(pack.url, pack.cache)
    throw error
  }
}

self.onmessage = async ({ data }: MessageEvent<PackRequest>) => {
  if (data.type === 'close') {
    for (const save of unsaved.splice(0)) await save()
    self.postMessage({ type: 'closed' } satisfies PackEvent)
    return
  }
  if (data.type === 'fetch') {
    const body = download(data.url, data.cache)
    body.catch(() => {}) // reported when the pack is stored
    downloads.set(data.id, { url: data.url, cache: data.cache, body })
    return
  }
  try {
    await store(data.id, data.memory, data.address, data.size)
    self.postMessage({ type: 'stored', id: data.id, ok: true } satisfies PackEvent)
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error)
    self.postMessage({ type: 'stored', id: data.id, ok: false, message } satisfies PackEvent)
  }
}
