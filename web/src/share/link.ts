// Share links carry the playground's inputs in the URL's hash: "#1" and then the inputs as
// codec.ts codes them. The "1" names the version of the codec, its model and corpus. A new
// version gets a new character and keeps the old ones, so that old links still open.
import type { Shared } from './codec'
import type { ShareCall, ShareRequest, ShareResponse } from './share-worker'
import ShareWorker from './share-worker?worker'

export type { Shared } from './codec'

const VERSION = '1'

let worker: Worker | undefined
let nextId = 0
const pending = new Map<number, (response: ShareResponse) => void>()

/** Ask the share worker, which starts on first use. */
function ask(request: ShareCall): Promise<string | Shared> {
  if (!worker) {
    worker = new ShareWorker()
    worker.onmessage = ({ data }: MessageEvent<ShareResponse>) => {
      pending.get(data.id)?.(data)
      pending.delete(data.id)
    }
  }
  const id = nextId++
  return new Promise((resolve, reject) => {
    pending.set(id, (response) => 'value' in response ? resolve(response.value) : reject(new Error(response.error)))
    worker!.postMessage({ ...request, id } satisfies ShareRequest)
  })
}

/** The hash of a link to these inputs. */
export async function shareHash(shared: Shared): Promise<string> {
  return `#${VERSION}${await ask({ type: 'encode', shared }) as string}`
}

/** The inputs a link's hash carries, if it is a share link that reads. */
export async function readShareHash(hash: string): Promise<Shared | undefined> {
  if (hash.length < 3 || hash[1] !== VERSION) return undefined
  try {
    return await ask({ type: 'decode', link: hash.slice(2) }) as Shared
  } catch {
    return undefined // Not a link of ours, or cut short.
  }
}
