export type WorkerRequest =
  // `packWorker` is the URL of pack-worker.ts, which the page's bundler resolves, so the page
  // passes it in.
  | { type: 'start'; assetRoot: string; buildRoot: string; packWorker: string; warmup: Warmup }
  | { type: 'compile'; code: string }
  // Check `warmup.proof` in the background; its result is not reported.
  | { type: 'warm' }
  // Ask about a position in the last checked file; answered with `answer` and the same `id`.
  | { type: 'query'; id: number; query: Query; position: Position }

/** Queries about the last checked file (see host/LeanWebServer.lean). */
export type Query = 'goals' | 'hover'

/** A position in a file, as in the Language Server Protocol: both from 0, `character` in UTF-16 units. */
export interface Position {
  line: number
  character: number
}

/** `goals`: the goals at a position, or `null` outside a proof. */
export type GoalsAnswer = string[] | null

/** `hover`: Markdown and the range it describes, or `null`. */
export type HoverAnswer = { contents: string; range: { start: Position; end: Position } } | null

/** Lean files the worker checks before the user's first check. */
export interface Warmup {
  /** Imports the modules every check uses; the worker reports `ready` after it. */
  imports: string
  /**
   * A representative proof. It makes Lean generate the equation lemmas the LLVM tactics unfold,
   * which the server keeps, so the user's first check is as fast as later ones.
   */
  proof: string
}

export type WorkerEvent =
  // `fraction` (0 to 1) is set while the library loads.
  | { type: 'progress'; label: string; fraction?: number }
  | { type: 'ready' }
  | ({ type: 'result' } & CompileResult)
  | { type: 'answer'; id: number; value: unknown }
  | { type: 'error'; message: string }

export interface CompileResult {
  lines: string[]
  exitCode: number
}

/**
 * Requests to a pack worker. `fetch` starts downloading a library pack, from the Cache Storage
 * cache named `cache` when it has the pack, buffering it until the Lean runtime exists; `store`
 * then inflates it into `memory` at `address`.
 */
export type PackRequest =
  | { type: 'fetch'; id: number; url: string; cache: string }
  | { type: 'store'; id: number; memory: WebAssembly.Memory; address: number; size: number }
  // Sent once Lean is ready: the worker writes its cache copies, then replies `closed`.
  | { type: 'close' }

/** Messages from a pack worker: `downloaded` counts bytes received since its last report. */
export type PackEvent =
  | { type: 'downloaded'; bytes: number }
  | { type: 'closed' }
  | { type: 'stored'; id: number; ok: true }
  | { type: 'stored'; id: number; ok: false; message: string }

export type PackResult = Extract<PackEvent, { type: 'stored' }>
