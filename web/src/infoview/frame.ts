// The infoview's frame: Lean's infoview, as in VS Code, in a document of its own. Its style
// sheets are written for a whole document (they include a CSS reset and utility classes), and it
// listens to the document's selection and keys, so it does not share the page's document.
import { renderInfoview, type EditorApi, type InfoviewApi } from '@leanprover/infoview'
// The package exports only its scripts, so the style sheet is imported by its path.
import '../../node_modules/@leanprover/infoview/dist/index.css'
import './frame.css'
import type { FrameMessage, PageMessage } from './bridge'

const page = window.parent
const post = (message: FrameMessage) => page.postMessage(message, location.origin)
const calls = new Map<number, { resolve: (value: unknown) => void; reject: (error: unknown) => void }>()
let nextCall = 0

// Every EditorApi method is a call to the page.
const editor = new Proxy({}, {
  get: (_, method: string) => (...args: unknown[]) => new Promise((resolve, reject) => {
    const id = nextCall++
    calls.set(id, { resolve, reject })
    // An AbortSignal cannot be sent; the page's requests are short.
    post({ kind: 'call', id, method, args: args.map((arg) => arg && typeof arg === 'object' && 'abortSignal' in arg ? {} : arg) })
  }),
}) as EditorApi

const infoview = renderInfoview(editor, document.getElementById('infoview')!) as InfoviewApi & Record<string, (...args: unknown[]) => unknown>

addEventListener('message', (event: MessageEvent<PageMessage>) => {
  if (event.source !== page || event.origin !== location.origin) return
  const message = event.data
  if (message.kind === 'theme') {
    document.documentElement.dataset.theme = message.dark ? 'dark' : 'light'
    // The infoview's own style sheet looks for VS Code's class.
    document.body.classList.toggle('vscode-dark', message.dark)
    document.body.classList.toggle('vscode-light', !message.dark)
  } else if (message.kind === 'api') {
    void infoview[message.method]?.(...message.args)
  } else if (message.kind === 'result') {
    const call = calls.get(message.id)
    calls.delete(message.id)
    // The infoview reads the `code` of a failed request, for example to retry after an edit.
    if (message.error) call?.reject(message.error)
    else call?.resolve(message.value)
  }
})

post({ kind: 'ready' })
