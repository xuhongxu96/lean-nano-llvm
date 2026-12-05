// Run a persistent Lean server in a worker with an in-memory filesystem.
import { cachedFetch, cacheName, dropOtherVersions } from './asset-cache'
import type { CompileResult, PackEvent, PackRequest, PackResult, Position, Query, Warmup, WorkerEvent, WorkerRequest } from './protocol'

interface VirtualFileSystem {
  mkdirTree: (path: string) => void
  writeFile: (path: string, data: Uint8Array, options: { canOwn: boolean }) => void
}

interface Runtime {
  FS: VirtualFileSystem
  wasmMemory: WebAssembly.Memory
  callMain: (args: string[]) => void
  _malloc: (size: number) => number
  _lean_web_post: (data: number, size: number) => void
  _lean_web_register_file: (path: number, data: number, size: number) => void
  _lean_web_files_complete: () => void
}

interface ModuleConfig {
  noInitialRun: boolean
  locateFile: (file: string) => string
  mainScriptUrlOrBlob: Blob
  instantiateWasm: (imports: WebAssembly.Imports, receive: (instance: WebAssembly.Instance, module: WebAssembly.Module) => void) => object
  print: (line: string) => void
  printErr: (line: string) => void
  onRuntimeInitialized: () => void
  onAbort: (reason: unknown) => void
  onExit: (status: number) => void
}

const host = self as unknown as { Module: ModuleConfig & Runtime }
const report = (message: WorkerEvent) => self.postMessage(message)

// The server prints this line, with the exit code, after each check (see host/LeanWebServer.lean).
// The random token keeps output printed by checked code from ending a response early.
const token = Array.from(crypto.getRandomValues(new Uint8Array(16)), (byte) => byte.toString(16).padStart(2, '0')).join('')
const doneMarker = `\x1eLEAN_WEB_DONE ${token} `
let output: string[] = []
let pending: ((result: CompileResult) => void) | null = null
let runtime: Runtime | null = null
let warmup: Warmup | null = null
// Checks run one at a time, in arrival order.
let queue: Promise<unknown> = Promise.resolve()

function collect(line: string) {
  if (pending && line.startsWith(doneMarker)) {
    const resolve = pending
    pending = null
    resolve({ lines: output, exitCode: Number(line.slice(doneMarker.length)) })
    output = []
  } else {
    output.push(line)
  }
}

function fail(message: string) {
  pending = null
  report({ type: 'error', message })
}

// A crash on one of Lean's threads reaches this worker as an uncaught error, often wrapping the
// thread's own ErrorEvent. The runtime cannot continue, so the page starts a new one next time.
self.addEventListener('error', (event) => {
  event.preventDefault()
  const cause = event.error instanceof ErrorEvent ? event.error.message : event.message || String(event.error)
  const hint = /call stack size/i.test(cause)
    ? '\nThe browser gives Lean much less stack space than native Lean has, and this proof needs more.' +
      ' Firefox gives Lean about twice as much stack as Chrome. Or check it with native Lean:' +
      ' run `npm run lean-helper` in the web folder and set Checker to Native Lean.'
    : ''
  fail(`Lean crashed: ${cause.replace(/^Uncaught /, '')}${hint}`)
})

async function download(url: URL, init?: RequestInit) {
  const response = await fetch(url, init).catch((error: unknown) => {
    throw new Error(`Could not fetch ${url.pathname}: ${String(error)}`)
  })
  if (!response.ok) throw new Error(`HTTP ${response.status} for ${url.pathname}`)
  return response
}

interface Pack {
  file: string
  size: number
  /** Download size; missing in manifests from older builds. */
  compressed?: number
  files: [name: string, offset: number, size: number][]
}

const cores = navigator.hardwareConcurrency || 4
const packWorkers = Math.max(2, Math.min(8, cores - 1))
// Packs each pack worker downloads ahead of the one it is inflating.
const packsInFlight = 3
// Firefox may garbage-collect a worker that nothing references while it looks idle, silently
// dropping its pending replies. Only the awaited replies point at the pack workers, so hold them.
const packWorkerPool = new Set<Worker>()
// Cache writes held until Lean is ready (see asset-cache.ts).
const unsaved: (() => void)[] = []
const relocationThreads = Math.max(1, Math.min(8, cores - 1))

function validName(name: string) {
  return /^[A-Za-z0-9_./'-]+$/.test(name) && name.split('/').every((part) => part && part !== '.' && part !== '..')
}

function cString(runtime: Runtime, value: string) {
  const bytes = new TextEncoder().encode(value)
  const address = runtime._malloc(bytes.length + 1)
  const memory = new Uint8Array(runtime.wasmMemory.buffer, address, bytes.length + 1)
  memory.set(bytes)
  memory[bytes.length] = 0
  return address
}

function registerPack(runtime: Runtime, pack: Pack, address: number, directories: Set<string>) {
  for (const [name, start, size] of pack.files) {
    if (!validName(name) || !Number.isSafeInteger(start) || !Number.isSafeInteger(size) || start < 0 || size < 0 ||
        start + size > pack.size) {
      throw new Error('Invalid Lean library pack.')
    }
    const path = '/lib/lean/' + name
    const dir = path.slice(0, path.lastIndexOf('/'))
    if (!directories.has(dir)) {
      runtime.FS.mkdirTree(dir)
      directories.add(dir)
    }
    // Lean's module reader takes the registered bytes; the empty file only answers path lookups.
    runtime.FS.writeFile(path, new Uint8Array(), { canOwn: true })
    runtime._lean_web_register_file(cString(runtime, path), address + start, size)
  }
}

// Pack workers download packs, from before the runtime boots, and inflate them straight into
// WASM memory, in parallel. The Lean worker then registers each file with Lean's module reader,
// which reads it in place.
interface LoadProgress {
  downloaded: (bytes: number) => void
  stored: (pack: Pack) => void
}

async function loadPacks(
  runtimeReady: Promise<Runtime>, packWorker: string, root: URL, cache: string, packs: Pack[], progress: LoadProgress,
) {
  for (const pack of packs) {
    if (!validName(pack.file) || !Number.isSafeInteger(pack.size) || pack.size <= 0) {
      throw new Error('Invalid Lean library pack.')
    }
  }
  const directories = new Set<string>()
  let next = 0
  await Promise.all(Array.from({ length: Math.min(packs.length, packWorkers) }, async () => {
    // Vite serves pack-worker.ts as a module in development and as a bundle in builds.
    const worker = new Worker(packWorker, { type: 'module' })
    packWorkerPool.add(worker)
    const results = new Map<number, (result: PackResult) => void>()
    let failed: (error: Error) => void = () => {}
    const failure = new Promise<never>((_, reject) => { failed = reject })
    failure.catch(() => {})
    let closed = false
    worker.onmessage = ({ data }: MessageEvent<PackEvent>) => {
      if (data.type === 'downloaded') progress.downloaded(data.bytes)
      else if (data.type === 'closed') close()
      else results.get(data.id)?.(data)
    }
    const close = () => {
      worker.terminate()
      packWorkerPool.delete(worker)
    }
    worker.onerror = (event) => failed(new Error(event.message || 'Lean library worker failed.'))
    const queue: number[] = []
    const fetchAhead = () => {
      while (queue.length < packsInFlight && next < packs.length) {
        const id = next++
        queue.push(id)
        worker.postMessage({ type: 'fetch', id, url: new URL(packs[id].file, root).href, cache } satisfies PackRequest)
      }
    }
    try {
      fetchAhead()
      for (let id = queue.shift(); id !== undefined; id = queue.shift()) {
        fetchAhead()
        const pack = packs[id]
        const runtime = await runtimeReady
        const address = runtime._malloc(pack.size)
        if (!address) throw new Error('Not enough memory for the Lean library.')
        const stored = new Promise<PackResult>((resolve) => results.set(id, resolve))
        worker.postMessage({
          type: 'store', id, memory: runtime.wasmMemory, address, size: pack.size,
        } satisfies PackRequest)
        const result = await Promise.race([stored, failure])
        results.delete(id)
        if (!result.ok) throw new Error(result.message)
        registerPack(runtime, pack, address, directories)
        progress.stored(pack)
      }
      // Once Lean is ready, it writes its cache copies, then it is stopped.
      closed = true
      unsaved.push(() => worker.postMessage({ type: 'close' } satisfies PackRequest))
    } finally {
      if (!closed) close()
    }
  }))
}

// Load lean.js and lean.wasm through the asset cache. Lean's threads start from the same script,
// and receive the compiled module from this worker.
async function boot(root: URL, cache: string, progress: ReturnType<typeof loadingProgress>) {
  const scriptFile = await cachedFetch(new URL('lean.js', root).href, cache)
  const script = await scriptFile.response.blob()
  unsaved.push(() => void scriptFile.save())
  const wasm = new URL('lean.wasm', root).href
  return new Promise<Runtime>((resolve, reject) => {
    const config: ModuleConfig = {
      noInitialRun: true,
      locateFile: (file) => new URL(file, root).href,
      mainScriptUrlOrBlob: script,
      instantiateWasm: (imports, receive) => {
        cachedFetch(wasm, cache).then(async ({ response, save }) => {
          unsaved.push(() => void save())
          if (!response.ok || !response.body) throw new Error(`HTTP ${response.status} for ${new URL(wasm).pathname}`)
          // Count the bytes as they arrive. Once all are in, what is left is compiling.
          const counted = new Response(response.body.pipeThrough(new TransformStream<Uint8Array, Uint8Array>({
            transform(chunk, controller) {
              progress.runtimeReceived(chunk.byteLength)
              controller.enqueue(chunk)
            },
            flush() { progress.phase('compile') },
          })), { headers: response.headers })
          // Compile while it downloads; that needs the application/wasm content type.
          const { instance, module } = response.headers.get('Content-Type')?.startsWith('application/wasm')
            ? await WebAssembly.instantiateStreaming(counted, imports)
            : await WebAssembly.instantiate(await counted.arrayBuffer(), imports)
          progress.phase('start')
          receive(instance, module)
        }).catch((error: unknown) => {
          reject(error instanceof Error ? error : new Error(String(error)))
          fail(`Could not load Lean WASM: ${String(error)}`)
        })
        return {}
      },
      print: collect,
      printErr: (line) => output.push(line),
      onRuntimeInitialized: () => resolve(host.Module),
      onAbort: (reason) => {
        reject(new Error(String(reason)))
        fail(`Lean runtime aborted: ${String(reason)}`)
      },
      onExit: (status) => fail(`Lean runtime exited with status ${status}.\n${output.join('\n')}`),
    }
    host.Module = config as ModuleConfig & Runtime
    // This is a module worker, so it can import other modules, and module workers have no
    // `importScripts`. An indirect eval runs lean.js as a classic script in the global scope, which
    // is what `importScripts` did.
    script.text().then((source) => (0, eval)(`${source}\n//# sourceURL=${new URL('lean.js', root).href}`))
      .catch((error: unknown) => reject(error instanceof Error ? error : new Error(String(error))))
  })
}

const megabytes = (bytes: number) => Math.round(bytes / 1e6)

type Phase = 'download' | 'compile' | 'start' | 'ready'

// Progress of loading, reported to the page at most every 100 ms. The runtime (lean.wasm) and the
// library download at the same time; the runtime is then compiled and started. With download
// sizes in the manifest, the bar follows the bytes received, which take most of the time.
function loadingProgress(packs: Pack[], runtimeSize: number) {
  const sum = (values: number[]) => values.reduce((total, value) => total + value, 0)
  const size = sum(packs.map((pack) => pack.size))
  const compressed = packs.every((pack) => Number.isSafeInteger(pack.compressed) && pack.compressed! > 0)
    ? sum(packs.map((pack) => pack.compressed!)) : 0
  let runtime = 0
  let phase: Phase = 'download'
  let received = 0
  let stored = 0
  let storedPacks = 0
  let reported = 0
  const library = () => compressed
    ? received < compressed ? `library ${megabytes(received)} of ${megabytes(compressed)} MB` : 'unpacking library'
    : `library ${storedPacks}/${packs.length}`
  const report = (force: boolean) => {
    const now = performance.now()
    if (!force && now - reported < 100) return
    reported = now
    let label: string
    if (phase !== 'ready') {
      const step = phase === 'download'
        ? `runtime ${megabytes(runtime)}${runtimeSize ? ` of ${megabytes(runtimeSize)}` : ''} MB`
        : phase === 'compile' ? 'compiling runtime' : 'starting runtime'
      label = `Loading Lean: ${step}, ${library()}…`
    } else if (compressed) {
      label = received < compressed
        ? `Loading Lean library: ${megabytes(received)} of ${megabytes(compressed)} MB…`
        : 'Unpacking Lean library…'
    } else {
      label = `Loading Lean library ${storedPacks}/${packs.length}…`
    }
    // Downloads take most of the time; unpacking the library the rest.
    const total = (runtimeSize || 0) + compressed
    const loaded = Math.min(runtime, runtimeSize || 0) + Math.min(received, compressed)
    const fraction = total ? 0.9 * loaded / total + 0.1 * stored / size : stored / size
    self.postMessage({ type: 'progress', fraction, label } satisfies WorkerEvent)
  }
  return {
    downloaded: (bytes: number) => { received += bytes; report(false) },
    stored: (pack: Pack) => { stored += pack.size; storedPacks++; report(storedPacks === packs.length) },
    runtimeReceived: (bytes: number) => { runtime += bytes; report(false) },
    phase: (next: Phase) => { phase = next; report(true) },
  }
}

async function start(assetRoot: string, packWorker: string) {
  report({ type: 'progress', label: 'Checking for a new Lean build…' })
  let manifest
  try {
    // Ask the server every time; the manifest names the current build.
    manifest = await (await download(new URL('manifest.json', assetRoot), { cache: 'no-cache' })).json()
  } catch {
    throw new Error('Lean WASM assets are missing or unreadable. Build them using the instructions in web/README.md.')
  }
  if (manifest.format !== 2) throw new Error('Unsupported Lean WASM asset format. Rebuild them using web/README.md.')
  const root = new URL(manifest.version + '/', assetRoot)
  const packs: Pack[] = manifest.packs
  const cache = cacheName(manifest.version)
  // `runtimeSize` is missing in manifests from older builds.
  const runtimeSize = Number.isSafeInteger(manifest.runtimeSize) ? manifest.runtimeSize as number : 0
  const progress = loadingProgress(packs, runtimeSize)
  progress.phase('download')
  // Linked with PROXY_TO_PTHREAD: main runs on a pthread, so this worker's event loop stays free
  // to create the threads Lean asks for. The server initializes Lean and relocates library files
  // on its own threads while the packs load.
  let booted: (runtime: Promise<Runtime>) => void = () => {}
  const runtimeReady = new Promise<Runtime>((resolve) => { booted = resolve }).then((runtime) => {
    runtime.callMain([token, String(relocationThreads)])
    progress.phase('ready')
    return runtime
  })
  // Request the first packs before running lean.js blocks this thread; they download while the
  // runtime boots.
  const loading = loadPacks(runtimeReady, packWorker, root, cache, packs, progress)
  booted(boot(root, cache, progress))
  const [runtime] = await Promise.all([runtimeReady, loading])
  runtime._lean_web_files_complete()
  void dropOtherVersions(cache)
  return runtime
}

// Each check or query is one request to the persistent Lean server, which reuses imported
// modules (see host/LeanWebServer.lean for the requests).
function send(runtime: Runtime, request: object) {
  const bytes = new TextEncoder().encode(JSON.stringify(request))
  const address = runtime._malloc(bytes.length)
  new Uint8Array(runtime.wasmMemory.buffer, address, bytes.length).set(bytes)
  return new Promise<CompileResult>((resolve) => {
    pending = resolve
    runtime._lean_web_post(address, bytes.length)
  })
}

function request(body: object) {
  const result = queue.then(() => {
    if (!runtime) throw new Error('Lean runtime is not ready.')
    return send(runtime, body)
  })
  queue = result.catch(() => {})
  return result
}

const compile = (code: string) => request({ check: code })

// A query answers with one JSON line (see host/LeanWebServer.lean).
async function query(kind: Query, position: Position) {
  const { lines, exitCode } = await request({ [kind]: position })
  const answer = exitCode === 0 ? lines.find((line) => line.startsWith('{')) : undefined
  if (!answer) throw new Error(`Lean could not answer the ${kind} query.\n${lines.join('\n')}`)
  return (JSON.parse(answer) as Record<string, unknown>)[kind] ?? null
}

self.onmessage = async ({ data }: MessageEvent<WorkerRequest>) => {
  try {
    if (data.type === 'start') {
      warmup = data.warmup
      runtime = await start(data.assetRoot, data.packWorker)
      report({ type: 'progress', label: 'Importing Lean modules…' })
      const imported = await compile(warmup.imports)
      if (imported.exitCode !== 0) throw new Error(`Lean could not import its modules.\n${imported.lines.join('\n')}`)
      report({ type: 'ready' })
      for (const save of unsaved.splice(0)) save()
    } else if (data.type === 'warm') {
      // Only a speed-up: a failure here shows up again in the user's own check.
      if (warmup) await compile(warmup.proof)
    } else if (data.type === 'query') {
      // A failed query only leaves the goal view empty; it does not stop the runtime.
      const value = await query(data.query, data.position).catch(() => null)
      report({ type: 'answer', id: data.id, value })
    } else {
      report({ type: 'result', ...(await compile(data.code)) })
    }
  } catch (error) {
    fail(error instanceof Error ? error.message : String(error))
  }
}
