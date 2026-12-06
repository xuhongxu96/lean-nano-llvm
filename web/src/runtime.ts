import type { CompileResult, Position, Query, Warmup, WorkerEvent, WorkerRequest } from './protocol'
import packWorker from './pack-worker.ts?worker&url'

interface Session {
  worker: Worker
  ready: Promise<void>
  label: string
}

/** What the runtime is loading, with the loaded fraction (0 to 1) when it is known. */
export interface Loading {
  label: string
  fraction?: number
}

interface PendingCheck {
  resolve: (result: CompileResult) => void
  reject: (error: Error) => void
  timer: ReturnType<typeof setTimeout>
}

const TIMEOUT = 300_000

// Keeps one Lean server alive across checks so imports are paid once per page.
export class LeanWorker {
  private session: Session | null = null
  private pending: PendingCheck | null = null
  private queries = new Map<number, (value: unknown) => void>()
  private nextQuery = 0
  private failStartup: ((error: Error) => void) | null = null
  onProgress: (label: string) => void = () => {}
  /** Called while the runtime loads, whether or not a check waits for it; `null` when done. */
  onLoading: (loading: Loading | null) => void = () => {}

  constructor(private readonly warmup: Warmup) {}

  /** Start loading Lean in the background. Failures surface on the next check. */
  warm() {
    if (!this.session && crossOriginIsolated) this.session = this.start()
    this.session?.ready.catch(() => {})
  }

  private start(): Session {
    const worker = new Worker(new URL('./lean-worker.ts', import.meta.url), { type: 'module' })
    const session: Session = { worker, label: 'Loading the Lean worker\'s code…', ready: Promise.resolve() }
    this.onLoading({ label: session.label })
    session.ready = new Promise((resolve, reject) => {
      this.failStartup = reject
      worker.onmessage = ({ data }: MessageEvent<WorkerEvent>) => {
        if (this.session !== session) return
        if (data.type === 'progress') {
          session.label = data.label
          this.onLoading({ label: data.label, fraction: data.fraction })
          if (this.pending) this.onProgress(data.label)
        } else if (data.type === 'ready') {
          this.failStartup = null
          this.onLoading(null)
          // A check the user already started runs first; warming up would only delay it.
          if (!this.pending) worker.postMessage({ type: 'warm' } satisfies WorkerRequest)
          resolve()
        } else if (data.type === 'result') {
          this.finish(null, data)
        } else if (data.type === 'answer') {
          this.queries.get(data.id)?.(data.value)
          this.queries.delete(data.id)
        } else {
          this.stop(new Error(data.message))
        }
      }
      worker.onerror = (error) => {
        if (this.session === session) this.stop(new Error(error.message || 'Lean worker failed.'))
      }
    })
    const assetRoot = new URL('./lean-wasm/', document.baseURI).href
    worker.postMessage({
      // manifest.json comes with the page. Its build folder may live elsewhere (see VITE_LEAN_WASM_BUILDS).
      type: 'start', assetRoot, buildRoot: buildRoot(assetRoot),
      packWorker: new URL(packWorker, document.baseURI).href, warmup: this.warmup,
    } satisfies WorkerRequest)
    return session
  }

  compile(code: string): Promise<CompileResult> {
    if (this.pending) throw new Error('Lean is already running.')
    if (!crossOriginIsolated) {
      return Promise.reject(new Error('Lean WASM needs cross-origin isolation. Use the documented local preview server.'))
    }
    const session = this.session ??= this.start()
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => this.stop(new Error('Lean timed out after five minutes.')), TIMEOUT)
      this.pending = { resolve, reject, timer }
      this.onProgress(session.label)
      session.ready.then(() => {
        if (this.session !== session || this.pending?.timer !== timer) return
        this.onProgress('Running Lean…')
        session.worker.postMessage({ type: 'compile', code } satisfies WorkerRequest)
      }, (error: Error) => this.finish(error))
    })
  }

  /**
   * Ask about a position in the last checked file. Answers `null` when no runtime is ready: the
   * goal view then stays empty rather than starting Lean. Queries wait behind a running check.
   */
  query(query: Query, position: Position): Promise<unknown> {
    const session = this.session
    if (!session) return Promise.resolve(null)
    return session.ready.then(() => new Promise((resolve) => {
      if (this.session !== session) return resolve(null)
      const id = this.nextQuery++
      this.queries.set(id, resolve)
      session.worker.postMessage({ type: 'query', id, query, position } satisfies WorkerRequest)
    }), () => null)
  }

  private finish(error: Error | null, result?: CompileResult) {
    if (!this.pending) return
    const pending = this.pending
    this.pending = null
    clearTimeout(pending.timer)
    if (error) pending.reject(error)
    else if (result) pending.resolve(result)
  }

  /** Cancel the running check. The server is discarded; the next check starts a new one. */
  stop(error = new Error('Check cancelled.')) {
    if (this.session) this.onLoading(null)
    this.session?.worker.terminate()
    this.session = null
    for (const resolve of this.queries.values()) resolve(null)
    this.queries.clear()
    this.failStartup?.(error)
    this.failStartup = null
    this.finish(error)
  }
}

/** Where the build folders live: `VITE_LEAN_WASM_BUILDS` if set at build time, else next to manifest.json. */
function buildRoot(assetRoot: string) {
  const builds = import.meta.env.VITE_LEAN_WASM_BUILDS as string | undefined
  return builds ? new URL(builds.endsWith('/') ? builds : builds + '/', document.baseURI).href : assetRoot
}
