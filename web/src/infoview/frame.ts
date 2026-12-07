// The infoview's frame: Lean's infoview, as in VS Code, in a document of its own. Its style
// sheets are written for a whole document (they include a CSS reset and utility classes), and it
// listens to the document's selection and keys, so it does not share the page's document.
//
// The infoview is loaded as Lean's loader does it, as modules behind an import map, and is not
// bundled: widgets that Lean sends (such as the suggestions of an error) are modules too, and
// they import `react` and `@leanprover/infoview` by those names.
import type { EditorApi, InfoviewApi } from '@leanprover/infoview'
import { loadRenderInfoview } from '@leanprover/infoview/loader'
import infoviewUrl from '../../node_modules/@leanprover/infoview/dist/index.production.min.js?url'
import reactUrl from '../../node_modules/@leanprover/infoview/dist/react.production.min.js?url'
import reactDomUrl from '../../node_modules/@leanprover/infoview/dist/react-dom.production.min.js?url'
import jsxRuntimeUrl from '../../node_modules/@leanprover/infoview/dist/react-jsx-runtime.production.min.js?url'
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

type Api = InfoviewApi & Record<string, (...args: unknown[]) => unknown>
const absolute = (url: string) => new URL(url, location.href).href
const infoview = new Promise<Api>((resolve) => loadRenderInfoview({
  '@leanprover/infoview': absolute(infoviewUrl),
  react: absolute(reactUrl),
  'react/jsx-runtime': absolute(jsxRuntimeUrl),
  'react-dom': absolute(reactDomUrl),
}, [editor, document.getElementById('infoview')!], (api) => resolve(api as Api)))

addEventListener('message', (event: MessageEvent<PageMessage>) => {
  if (event.source !== page || event.origin !== location.origin) return
  const message = event.data
  if (message.kind === 'theme') {
    document.documentElement.dataset.theme = message.dark ? 'dark' : 'light'
    // The infoview's own style sheet looks for VS Code's class.
    document.body.classList.toggle('vscode-dark', message.dark)
    document.body.classList.toggle('vscode-light', !message.dark)
  } else if (message.kind === 'api') {
    // In order: each call waits for the infoview, and for the calls before it to be made.
    void infoview.then((api) => api[message.method]?.(...message.args))
  } else if (message.kind === 'result') {
    const call = calls.get(message.id)
    calls.delete(message.id)
    // The infoview reads the `code` of a failed request, for example to retry after an edit.
    if (message.error) call?.reject(message.error)
    else call?.resolve(message.value)
  }
})

post({ kind: 'ready' })
