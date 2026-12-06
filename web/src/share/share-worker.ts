// Codes share links off the page's thread: training the model takes a moment (see codec.ts).
import { LinkCodec, type CorpusEntry, type Shared } from './codec'
import corpus from './corpus-v1.json'

export type ShareCall = { type: 'encode'; shared: Shared } | { type: 'decode'; link: string }
export type ShareRequest = { id: number } & ShareCall
export type ShareResponse = { id: number } & ({ value: string | Shared } | { error: string })

const codec = new LinkCodec(corpus as CorpusEntry[])

self.onmessage = ({ data }: MessageEvent<ShareRequest>) => {
  try {
    const value = data.type === 'encode' ? codec.encode(data.shared) : codec.decode(data.link)
    self.postMessage({ id: data.id, value } satisfies ShareResponse)
  } catch (error) {
    self.postMessage({ id: data.id, error: error instanceof Error ? error.message : String(error) } satisfies ShareResponse)
  }
}
