// A client of Lean's language server for one document: the proof file the page generates.
import { browserStack, type Connect, type Connection, type Loading, type Message } from './connection'

export interface Position {
  /** From 0. */
  line: number
  /** From 0, in UTF-16 units, as in the editor. */
  character: number
}
export interface Range {
  start: Position
  end: Position
}
export interface Diagnostic {
  range: Range
  /** The whole range; `range` is cut to its first line. */
  fullRange?: Range
  /** 1: error, 2: warning, 3: information, 4: hint. */
  severity?: number
  message: string
}
/** A finished check of one version of the document. */
export interface Checked {
  text: string
  diagnostics: Diagnostic[]
}

interface Session {
  connection: Connection
  /** What the server answered to `initialize`. */
  initialized: unknown
  nextId: number
  pending: Map<number | string, { resolve: (value: unknown) => void; reject: (error: Error) => void }>
  /** The document as the server has it; version 0 is not open. */
  version: number
  text: string
  diagnostics: Diagnostic[]
  closed: boolean
}

/** What the parts of the page that follow the server hear. */
export interface Listener {
  /** A notification of the server. */
  notification?: (method: string, params: unknown) => void
  /** A notification sent to the server. */
  sent?: (method: string, params: unknown) => void
  /** A server is ready; `initialized` is its answer to `initialize`. */
  start?: (initialized: unknown) => void
  /** The server stopped or was stopped. */
  stop?: (error: Error) => void
  /** The server asks to change the document (`workspace/applyEdit`). */
  applyEdit?: (edit: unknown) => void
  /** The server asks the editor to read something again, such as `workspace/semanticTokens/refresh`. */
  refresh?: (method: string) => void
}

/** A check that a later one replaced. */
export class Superseded extends Error {}

const TIMEOUT = 300_000
// `?lsp-trace` logs every message to the console, to see what the page and Lean say.
const trace = new URLSearchParams(location.search).has('lsp-trace')

export class LeanClient {
  private session: Session | null = null
  private starting: { promise: Promise<Session>; cancel: (error: Error) => void } | null = null
  /** Called while the server loads; `null` when done. */
  onLoading: (loading: Loading | null) => void = () => {}
  private readonly listeners = new Set<Listener>()

  constructor(private readonly connect: Connect) {}

  /** Follow the server. Returns the function that stops following. */
  listen(listener: Listener) {
    this.listeners.add(listener)
    return () => { this.listeners.delete(listener) }
  }

  private emit<K extends keyof Listener>(event: K, ...args: Parameters<NonNullable<Listener[K]>>) {
    for (const listener of [...this.listeners]) (listener[event] as ((...values: unknown[]) => void) | undefined)?.(...args)
  }

  /** The document's URI on the running server. */
  get uri() { return this.session?.connection.uri }
  get initialized() { return this.session?.initialized }
  /** The text the server has. */
  get text() { return this.session?.version ? this.session.text : undefined }
  get diagnostics() { return this.session?.diagnostics ?? [] }

  /** Start the server in the background. A failure surfaces on the next check. */
  warm() {
    this.start().catch(() => {})
  }

  private start(): Promise<Session> {
    if (this.session) return Promise.resolve(this.session)
    if (this.starting) return this.starting.promise
    let session: Session | null = null
    const { connection, cancel } = this.connect({
      onLoading: (loading) => this.onLoading(loading),
      onMessage: (message) => { if (session) this.receive(session, message) },
      onClose: (error) => this.closed(session, error),
    })
    // The start this function belongs to; `stop` replaces `this.starting`.
    const own = { cancel } as { promise: Promise<Session>; cancel: (error: Error) => void }
    const promise = own.promise = (async () => {
      const raw = await connection
      const opened: Connection = !trace ? raw : {
        ...raw, send: (message) => { console.log('lean ←', JSON.stringify(message)); raw.send(message) },
      }
      const started: Session = session = {
        connection: opened, initialized: null, nextId: 1, pending: new Map(), version: 0, text: '', diagnostics: [], closed: false,
      }
      started.initialized = await this.call(started, 'initialize', {
        processId: null,
        clientInfo: { name: 'Lean Nano LLVM playground' },
        rootUri: null,
        // With widgets, the server sends diagnostics the infoview can show interactively.
        initializationOptions: { hasWidgets: true },
        capabilities: {
          textDocument: {
            completion: { completionItem: { documentationFormat: ['markdown', 'plaintext'] } },
            hover: { contentFormat: ['markdown', 'plaintext'] },
            codeAction: { codeActionLiteralSupport: { codeActionKind: { valueSet: ['quickfix', 'refactor'] } } },
          },
          window: { showDocument: { support: true } },
          workspace: { applyEdit: true },
          lean: { silentDiagnosticSupport: true },
        },
      })
      opened.send({ jsonrpc: '2.0', method: 'initialized', params: {} })
      if (this.starting !== own) throw new Error('Lean was stopped.')
      this.starting = null
      this.session = started
      this.emit('start', started.initialized)
      return started
    })()
    this.starting = own
    promise.catch(() => { if (this.starting === own) this.starting = null })
    return promise
  }

  private receive(session: Session, message: Message) {
    if (trace) console.log('lean →', JSON.stringify(message))
    if (message.method === undefined) {
      const pending = message.id !== undefined ? session.pending.get(message.id) : undefined
      if (!pending) return
      session.pending.delete(message.id!)
      if (message.error) pending.reject(Object.assign(new Error(message.error.message), { code: message.error.code, data: message.error.data }))
      else pending.resolve(message.result)
    } else if (message.id !== undefined) {
      // The server asks the editor for something.
      if (message.method === 'workspace/applyEdit') {
        this.emit('applyEdit', (message.params as { edit: unknown }).edit)
        session.connection.send({ jsonrpc: '2.0', id: message.id, result: { applied: true } })
      } else {
        session.connection.send({ jsonrpc: '2.0', id: message.id, result: null })
        if (message.method.endsWith('/refresh')) this.emit('refresh', message.method)
      }
    } else {
      if (message.method === 'textDocument/publishDiagnostics') {
        const params = message.params as { uri: string; diagnostics: Diagnostic[] }
        if (params.uri === session.connection.uri) session.diagnostics = params.diagnostics
      }
      if (session === this.session) this.emit('notification', message.method, message.params)
    }
  }

  /** A connection ended: one that was starting (`session` may not exist yet) or the running one. */
  private closed(session: Session | null, error: Error) {
    if (session?.closed) return
    const active = this.starting !== null || (session !== null && session === this.session)
    if (session) {
      session.closed = true
      for (const { reject } of session.pending.values()) reject(error)
      session.pending.clear()
    }
    if (session && session === this.session) this.session = null
    else this.starting = null
    if (active) this.emit('stop', error)
  }

  private call(session: Session, method: string, params: unknown, signal?: AbortSignal): Promise<unknown> {
    const id = session.nextId++
    return new Promise((resolve, reject) => {
      session.pending.set(id, { resolve, reject })
      session.connection.send({ jsonrpc: '2.0', id, method, params })
      signal?.addEventListener('abort', () => {
        if (!session.pending.delete(id)) return
        session.connection.send({ jsonrpc: '2.0', method: '$/cancelRequest', params: { id } })
        reject(new Error('Cancelled.'))
      })
    })
  }

  /** Ask the running server. Rejects when none runs: an editor feature then shows nothing. */
  request(method: string, params: unknown, signal?: AbortSignal): Promise<unknown> {
    if (!this.session) return Promise.reject(new Error('Lean is not running.'))
    return this.call(this.session, method, params, signal)
  }

  notify(method: string, params: unknown) {
    if (!this.session) return
    this.session.connection.send({ jsonrpc: '2.0', method, params })
    this.emit('sent', method, params)
  }

  private sync(session: Session, text: string) {
    if (session.version && session.text === text) return
    const uri = session.connection.uri
    session.text = text
    session.version++
    session.diagnostics = []
    if (session.version === 1) {
      this.notify('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version: 1, text } })
    } else {
      // A change without a range replaces the text. Lean still reuses the unchanged start.
      this.notify('textDocument/didChange', { textDocument: { uri, version: session.version }, contentChanges: [{ text }] })
    }
  }

  /**
   * Give the server this text of the document, and wait until Lean has checked all of it.
   * Rejects with `Superseded` when another text replaces it first.
   */
  async check(text: string, onProgress: (label: string) => void = () => {}): Promise<Checked> {
    try {
      return await this.checkOnce(text, onProgress)
    } catch (error) {
      // The proof recursed deeper than the browser's stack, and Lean crashed. Check it once more
      // with a new Lean that has a deeper stack, and keep that one for the checks that follow.
      if (browserStack.deep || !(error instanceof Error) || !/call stack size/i.test(error.message)) throw error
      browserStack.deep = true
      return this.checkOnce(text, onProgress)
    }
  }

  private async checkOnce(text: string, onProgress: (label: string) => void): Promise<Checked> {
    const loading = this.onLoading
    // While the server loads, the check's progress is what it loads.
    this.onLoading = (state) => { loading(state); if (state) onProgress(state.label) }
    let session: Session
    try {
      session = await this.start()
    } finally {
      this.onLoading = loading
    }
    onProgress('Running Lean…')
    this.sync(session, text)
    const version = session.version
    const timer = setTimeout(() => this.stop(new Error('Lean timed out after five minutes.')), TIMEOUT)
    try {
      await this.call(session, 'textDocument/waitForDiagnostics', { uri: session.connection.uri, version })
    } finally {
      clearTimeout(timer)
    }
    if (session.version !== version) throw new Superseded('A newer text replaced this check.')
    return { text, diagnostics: session.diagnostics }
  }

  /** Stop the server. The next check starts a new one. */
  stop(error = new Error('Check cancelled.')) {
    const session = this.session
    const starting = this.starting
    if (!session && !starting) return
    this.closed(session, error)
    if (session) session.connection.close()
    else starting!.cancel(error)
  }
}
