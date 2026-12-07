export type WorkerRequest =
  // `packWorker` is the URL of pack-worker.ts, which the page's bundler resolves, so the page
  // passes it in.
  // `deepStack` is for a proof that overflowed the stack: Lean then continues deep recursion on
  // other threads (scripts/upstream/web_stack.inc), which is slower.
  | { type: 'start'; assetRoot: string; buildRoot: string; packWorker: string; deepStack: boolean }
  // One message of the Language Server Protocol for Lean's file worker, as JSON.
  | { type: 'lsp'; message: string }

export type WorkerEvent =
  // `fraction` (0 to 1) is set while the library loads.
  | { type: 'progress'; label: string; fraction?: number }
  // The runtime is loaded and takes messages.
  | { type: 'ready' }
  // One message from Lean's file worker, as JSON.
  | { type: 'lsp'; message: string }
  | { type: 'error'; message: string }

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
