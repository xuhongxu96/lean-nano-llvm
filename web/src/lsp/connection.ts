// How the page reaches a Lean language server: one in this page (WASM), or a native one through
// scripts/lean-helper.ts. Both speak the Language Server Protocol, one JSON message at a time.
import type { WorkerEvent, WorkerRequest } from '../protocol'
import packWorker from '../pack-worker.ts?worker&url'

export interface Message {
  jsonrpc: '2.0'
  id?: number | string
  method?: string
  params?: unknown
  result?: unknown
  error?: { code: number; message: string; data?: unknown }
}

/** What a connection is loading, with the loaded fraction (0 to 1) when it is known. */
export interface Loading {
  label: string
  fraction?: number
}

export interface Connection {
  /** The URI the checked document must have on this server. */
  readonly uri: string
  send(message: Message): void
  close(): void
}

export interface ConnectionEvents {
  onMessage: (message: Message) => void
  /** The connection ended; `error` says why when that was not asked for. */
  onClose: (error: Error) => void
  onLoading: (loading: Loading | null) => void
}

/** Opens a connection. The promise resolves once messages can be sent. */
export type Connect = (events: ConnectionEvents) => { connection: Promise<Connection>; cancel: (error: Error) => void }

// Lean's own server is two programs. The watchdog talks to the editor and starts one file worker
// for each open file. A browser cannot start programs, so the WASM runtime is one file worker
// (host/LeanWebServer.lean), and this part stands in for the watchdog:
// - it answers `initialize`, which the watchdog answers itself;
// - it starts the worker with `initialize` and the first `didOpen`, as the watchdog does;
// - it keeps the worker's messages for the watchdog (its index of names) from the page.
// The capabilities are the ones the watchdog announces (Lean.Server.Watchdog) that a single file
// worker can serve.
/** Lean's semantic token names (Lean.Lsp.SemanticTokenType.names), in the order its tokens number them. */
export const semanticTokens = {
  tokenTypes: ['keyword', 'variable', 'property', 'function', 'namespace', 'type', 'class', 'enum', 'interface', 'struct',
    'typeParameter', 'parameter', 'enumMember', 'event', 'method', 'macro', 'modifier', 'comment', 'string', 'number',
    'regexp', 'operator', 'decorator', 'leanSorryLike'],
  tokenModifiers: ['declaration', 'definition', 'readonly', 'static', 'deprecated', 'abstract', 'async', 'modification',
    'documentation', 'defaultLibrary'],
}
const capabilities = {
  textDocumentSync: { openClose: true, change: 2, willSave: false, willSaveWaitUntil: false, save: { includeText: true } },
  completionProvider: { triggerCharacters: ['.'], resolveProvider: true },
  hoverProvider: true,
  declarationProvider: true,
  definitionProvider: true,
  typeDefinitionProvider: true,
  documentHighlightProvider: true,
  documentSymbolProvider: true,
  foldingRangeProvider: true,
  semanticTokensProvider: { legend: semanticTokens, full: true, range: true },
  codeActionProvider: { resolveProvider: true, codeActionKinds: ['quickfix', 'refactor'] },
  inlayHintProvider: { resolveProvider: false },
  signatureHelpProvider: { triggerCharacters: [' '] },
  experimental: { rpcProvider: { highlightMatchesProvider: {} } },
}
// Not a `file:` URI: for a file, Lean's worker would start Lake to set the file up.
export const browserUri = 'untitled:Rewrite.lean'

/**
 * A browser gives Lean a small stack. After a proof overflowed it, the page starts Lean with
 * `deep` set: Lean then continues deep recursion on other threads, which is slower.
 */
export const browserStack = { deep: false }

/** Lean in this page. It needs cross-origin isolation, for the threads Lean starts. */
export const connectBrowser: Connect = ({ onMessage, onClose, onLoading }) => {
  let worker: Worker | null = null
  let fail: (error: Error) => void = () => {}
  const stop = (error: Error) => {
    if (!worker) return
    worker.terminate()
    worker = null
    onLoading(null)
    fail(error)
    onClose(error)
  }
  const connection = new Promise<Connection>((resolve, reject) => {
    fail = reject
    if (!crossOriginIsolated) {
      return reject(new Error('Lean WASM needs cross-origin isolation. Use the documented local preview server.'))
    }
    const started = worker = new Worker(new URL('../lean-worker.ts', import.meta.url), { type: 'module' })
    const post = (message: Message) => started.postMessage({ type: 'lsp', message: JSON.stringify(message) } satisfies WorkerRequest)
    let initialize: Message | null = null
    let opened = false
    let ready = false
    const send = (message: Message) => {
      if (message.method === 'initialize') {
        initialize = message
        onMessage({ jsonrpc: '2.0', id: message.id, result: { capabilities, serverInfo: { name: 'Lean 4 Server', version: __LEAN_VERSION__ } } })
      } else if (message.method === 'initialized' || message.method === 'exit') {
        // For the watchdog.
      } else if (message.method === 'shutdown') {
        onMessage({ jsonrpc: '2.0', id: message.id, result: null })
      } else if (message.method === 'textDocument/didOpen' && !opened) {
        opened = true
        if (initialize) post(initialize)
        post(message)
      } else if (opened) {
        post(message)
      } else if (message.id !== undefined && message.method) {
        onMessage({ jsonrpc: '2.0', id: message.id, error: { code: -32002, message: 'No document is open.' } })
      }
    }
    onLoading({ label: 'Loading the Lean worker\'s code…' })
    started.onmessage = ({ data }: MessageEvent<WorkerEvent>) => {
      if (worker !== started) return
      if (data.type === 'progress') {
        // Nothing loads once Lean is ready; a late report must not bring the loading label back.
        if (!ready) onLoading({ label: data.label, fraction: data.fraction })
      } else if (data.type === 'ready') {
        ready = true
        onLoading(null)
        resolve({ uri: browserUri, send, close: () => stop(new Error('Lean was stopped.')) })
      } else if (data.type === 'lsp') {
        const message = JSON.parse(data.message) as Message
        const method = message.method ?? ''
        if (message.id !== undefined && method.startsWith('$/lean/')) {
          // A question for the watchdog, such as where another file defines a name.
          post({ jsonrpc: '2.0', id: message.id, error: { code: -32601, message: 'Not available in the browser.' } })
        } else if (!/^\$\/lean\/(ilean|importClosure)/.test(method)) {
          onMessage(message)
        }
      } else {
        stop(new Error(data.message))
      }
    }
    started.onerror = (event) => {
      stop(new Error(event.message || 'Lean worker failed.'))
    }
    const assetRoot = new URL('./lean-wasm/', document.baseURI).href
    started.postMessage({
      // manifest.json comes with the page. Its build folder may live elsewhere (see VITE_LEAN_WASM_BUILDS).
      type: 'start', assetRoot, buildRoot: buildRoot(assetRoot), packWorker: new URL(packWorker, document.baseURI).href,
      deepStack: browserStack.deep,
    } satisfies WorkerRequest)
  })
  return { connection, cancel: stop }
}

/** Where the build folders live: `VITE_LEAN_WASM_BUILDS` if set at build time, else next to manifest.json. */
function buildRoot(assetRoot: string) {
  const builds = import.meta.env.VITE_LEAN_WASM_BUILDS as string | undefined
  return builds ? new URL(builds.endsWith('/') ? builds : builds + '/', document.baseURI).href : assetRoot
}

// The helper in scripts/lean-helper.ts. `?helper=http://127.0.0.1:PORT` picks another port.
export const helperUrl = new URLSearchParams(location.search).get('helper') ?? 'http://127.0.0.1:8737'

/** Native Lean (`lake serve`), through a WebSocket to the local helper. */
export const connectNative: Connect = ({ onMessage, onClose, onLoading }) => {
  let socket: WebSocket | null = null
  let cancelled: Error | null = null
  const connection = (async (): Promise<Connection> => {
    onLoading({ label: 'Connecting to native Lean…' })
    try {
      // A page cannot read why a WebSocket was refused, so ask over HTTP first.
      let response: Response
      try {
        response = await fetch(new URL('/status', helperUrl))
      } catch (error) {
        throw new Error(`Could not reach the native Lean helper at ${helperUrl}.\n` +
          'Start it from the web folder with: npm run lean-helper', { cause: error })
      }
      const status = await response.json() as { uri?: string; error?: string }
      if (!response.ok || !status.uri) throw new Error(status.error ?? `Native Lean helper: HTTP ${response.status}`)
      if (cancelled) throw cancelled
      const url = new URL('/lsp', helperUrl)
      url.protocol = 'ws:'
      const opened = socket = new WebSocket(url)
      await new Promise<void>((resolve, reject) => {
        opened.onopen = () => resolve()
        opened.onerror = () => reject(cancelled ?? new Error(`Could not connect to the native Lean helper at ${helperUrl}.`))
      })
      opened.onmessage = ({ data }) => onMessage(JSON.parse(String(data)) as Message)
      opened.onerror = null
      opened.onclose = ({ reason }) => {
        if (socket !== opened) return
        socket = null
        onClose(new Error(reason || 'The native Lean helper closed the connection.'))
      }
      return {
        uri: status.uri,
        send: (message) => { if (opened.readyState === WebSocket.OPEN) opened.send(JSON.stringify(message)) },
        close: () => opened.close(),
      }
    } finally {
      onLoading(null)
    }
  })()
  return {
    connection,
    cancel: (error) => {
      cancelled = error
      const open = socket
      socket = null
      open?.close()
      if (open) onClose(error)
    },
  }
}
