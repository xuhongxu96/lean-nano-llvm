import { useEffect, useRef } from 'react'
import type { LeanClient, Position, Range } from '../lsp/client'
import { browserUri } from '../lsp/connection'
import type { FrameMessage, PageMessage } from './bridge'

/** A text edit of the proof file, as the server writes it. */
export interface FileEdit {
  range: Range
  newText: string
}

interface InfoviewProps {
  client: LeanClient
  /** The cursor, as a position in the proof file; `undefined` while it is not in the file. */
  position?: Position
  dark: boolean
  /** Change the proof file: the infoview's "Try this" suggestions, for example. */
  onEdit: (edits: FileEdit[]) => void
  /** Show a place of the proof file: a message's location, for example. */
  onReveal: (range: Range) => void
  /** The infoview's **Restart File**: start Lean again and check the file again. */
  onRestart: () => void
}

const stored = (key: string) => `infoview:${key}`

/**
 * Lean's infoview, as in VS Code: the goals at the cursor and the messages, with terms that show
 * their types and documentation when pointed at. It runs in a frame (see frame.ts); this
 * component is the editor it talks to.
 */
export function Infoview({ client, position, dark, onEdit, onReveal, onRestart }: InfoviewProps) {
  const frame = useRef<HTMLIFrameElement>(null)
  const ready = useRef(false)
  const current = useRef({ position, dark, onEdit, onReveal, onRestart })
  current.current = { position, dark, onEdit, onReveal, onRestart }
  const post = (message: PageMessage) => frame.current?.contentWindow?.postMessage(message, location.origin)
  const api = (method: string, ...args: unknown[]) => { if (ready.current) post({ kind: 'api', method, args }) }
  const location_ = (at: Position | undefined) => at && client.uri
    ? { uri: client.uri, range: { start: at, end: at } } : undefined

  useEffect(() => {
    // Notifications the infoview asked to hear, with how many times it asked.
    const server = new Map<string, number>()
    const sent = new Map<string, number>()
    const count = (map: Map<string, number>, method: string, change: number) => {
      const next = (map.get(method) ?? 0) + change
      if (next > 0) map.set(method, next)
      else map.delete(method)
    }
    // The server drops a session of the infoview that is not kept alive.
    const sessions = new Map<string, ReturnType<typeof setInterval>>()
    const closeSessions = () => {
      for (const timer of sessions.values()) clearInterval(timer)
      sessions.clear()
    }
    const fileEdits = (edit: unknown) => {
      const { changes, documentChanges } = (edit ?? {}) as {
        changes?: Record<string, FileEdit[]>
        documentChanges?: { edits?: FileEdit[] }[]
      }
      return [...Object.values(changes ?? {}).flat(), ...(documentChanges ?? []).flatMap((change) => change.edits ?? [])]
    }

    // The infoview's EditorApi (see @leanprover/infoview-api).
    const editor: Record<string, (...args: any[]) => unknown> = {
      sendClientRequest: (_uri: string, method: string, params: unknown) => client.request(method, params),
      sendClientNotification: (_uri: string, method: string, params: unknown) => client.notify(method, params),
      subscribeServerNotifications: (method: string) => count(server, method, 1),
      unsubscribeServerNotifications: (method: string) => count(server, method, -1),
      subscribeClientNotifications: (method: string) => count(sent, method, 1),
      unsubscribeClientNotifications: (method: string) => count(sent, method, -1),
      copyToClipboard: (text: string) => navigator.clipboard.writeText(text),
      insertText: (text: string, kind: 'here' | 'above', at?: { position: Position }) => {
        const where = at?.position ?? current.current.position
        if (!where) return
        const start = kind === 'above' ? { line: where.line, character: 0 } : where
        current.current.onEdit([{ range: { start, end: start }, newText: kind === 'above' ? text + '\n' : text }])
      },
      applyEdit: (edit: unknown) => current.current.onEdit(fileEdits(edit)),
      showDocument: (show: { selection?: Range }) => { if (show.selection) current.current.onReveal(show.selection) },
      restartFile: () => current.current.onRestart(),
      createRpcSession: async (uri: string) => {
        const { sessionId } = await client.request('$/lean/rpc/connect', { uri }) as { sessionId: string }
        sessions.set(sessionId, setInterval(() => client.notify('$/lean/rpc/keepAlive', { uri, sessionId }), 10_000))
        return sessionId
      },
      closeRpcSession: (sessionId: string) => {
        clearInterval(sessions.get(sessionId))
        sessions.delete(sessionId)
      },
      saveConfig: () => {},
      readPersistentState: (_container: string, key: string) => {
        const value = localStorage.getItem(stored(key))
        return value === null ? undefined : { value: JSON.parse(value) }
      },
      savePersistentState: (_container: string, key: string, value: unknown) => localStorage.setItem(stored(key), JSON.stringify(value)),
      deletePersistentState: (_container: string, key: string) => localStorage.removeItem(stored(key)),
    }

    const onMessage = async (event: MessageEvent<FrameMessage>) => {
      if (event.source !== frame.current?.contentWindow || event.origin !== location.origin) return
      const message = event.data
      if (message.kind === 'ready') {
        ready.current = true
        post({ kind: 'theme', dark: current.current.dark })
        const start = { line: 0, character: 0 }
        api('initialize', location_(current.current.position) ?? { uri: client.uri ?? browserUri, range: { start, end: start } })
        if (client.initialized) api('serverRestarted', client.initialized)
      } else if (message.kind === 'call') {
        try {
          const method = editor[message.method]
          if (!method) throw new Error(`The page has no ${message.method}.`)
          post({ kind: 'result', id: message.id, value: await method(...message.args) })
        } catch (error) {
          const { message: text, code, data } = error as { message?: string; code?: unknown; data?: unknown }
          post({ kind: 'result', id: message.id, error: { message: text ?? String(error), code, data } })
        }
      }
    }
    addEventListener('message', onMessage)
    const stopListening = client.listen({
      notification: (method, params) => { if (server.has(method)) api('gotServerNotification', method, params) },
      sent: (method, params) => { if (sent.has(method)) api('sentClientNotification', method, params) },
      start: (initialized) => {
        // The infoview keeps showing the last stop ("Lean is not running") until it is taken back.
        api('serverStopped', undefined)
        api('serverRestarted', initialized)
        api('changedCursorLocation', location_(current.current.position))
      },
      stop: (error) => {
        closeSessions()
        api('serverStopped', { message: 'Lean is not running.', reason: error.message })
      },
      applyEdit: (edit) => current.current.onEdit(fileEdits(edit)),
    })
    return () => {
      removeEventListener('message', onMessage)
      stopListening()
      closeSessions()
      ready.current = false
    }
  }, [client])

  useEffect(() => { if (ready.current) post({ kind: 'theme', dark }) }, [dark])
  useEffect(() => api('changedCursorLocation', location_(position)), [position?.line, position?.character])

  return <iframe className="infoview" title="Lean infoview" ref={frame} src="./infoview.html" />
}
