import { useEffect, useMemo, useRef, useState, type ReactNode } from 'react'
import { createRoot } from 'react-dom/client'
import { Panel, PanelGroup, PanelResizeHandle } from 'react-resizable-panels'
import { Editor, setEditorTheme, type EditorHandle, type EditorMarker, type EditorServer } from './editor'
import { Infoview, type FileEdit } from './infoview/Infoview'
import { LeanClient, Superseded, type Diagnostic, type Range } from './lsp/client'
import { connectBrowser, connectNative, type Loading } from './lsp/connection'
import {
  certifyLine, defaultTactic, diagnosticMessage, editorPosition, examples, filePosition, inspectModule, proofFile,
  scriptRange, scriptText, selectPair, theoremHeader, warmup, type Mode, type Pair,
} from './proof'
import { ProgressBar } from './ProgressBar'
import { readShareHash, shareHash, type Shared } from './share/link'
import './style.css'

type Side = keyof Pair
type Theme = 'system' | 'light' | 'dark'
// Where Lean's language server runs: in this page (WASM), or natively through scripts/lean-helper.ts.
type Checker = 'browser' | 'native'
type ModuleInfo = { functions: string[]; hasGlobals: boolean } | { error: string }
interface Result {
  status: 'Proved' | 'Disproved' | 'Unresolved' | 'Select functions' | 'Input error'
  messages: string[]
  revision: number
}
/** The proof file Lean's server has: its theorem and script. */
interface Synced {
  header: string
  script: string
}

const sideNames: Record<Side, string> = { source: 'Source', target: 'Target' }
const sides: Side[] = ['source', 'target']
const available = (result?: ModuleInfo) => result && 'functions' in result ? result.functions : []
const exampleModule: ModuleInfo = { functions: ['@src', '@tgt'], hasGlobals: false }

function parseMarkers(result?: ModuleInfo): EditorMarker[] {
  if (!result || !('error' in result)) return []
  const line = /\bline (\d+)/i.exec(result.error)
  return [{ line: line ? Number(line[1]) : 1, message: result.error }]
}

const repository = 'https://github.com/xuhongxu96/lean-nano-llvm'

const compilerNote = 'This proof uses bv_decide or native_decide, so it also trusts Lean\'s compiler ' +
  '(the axiom Lean.ofReduceBool), not only Lean\'s kernel.'

/**
 * `text`, with the seconds it has been shown once that is 3 or more, so that a slow step can be
 * told from a stuck one.
 */
function useElapsed(text: string) {
  const [since, setSince] = useState({ text, at: Date.now() })
  const [, tick] = useState(0)
  if (since.text !== text) setSince({ text, at: Date.now() })
  useEffect(() => {
    if (!text) return
    const timer = setInterval(() => tick((count) => count + 1), 1000)
    return () => clearInterval(timer)
  }, [text])
  const seconds = Math.floor((Date.now() - since.at) / 1000)
  return text && seconds >= 3 ? `${text} ${seconds} s` : text
}

function Pane({ label, controls, children }: { label: string; controls?: ReactNode; children: ReactNode }) {
  return <section className="pane" aria-label={label}>
    <header className="pane-header"><h2>{label}</h2>{controls}</header>
    {children}
  </section>
}

function App() {
  const [ir, setIr] = useState(examples.addZero.ir)
  const [mode, setMode] = useState<Mode | ''>('')
  const [script, setScript] = useState('')
  const [pair, setPair] = useState<Pair>({ source: '', target: '' })
  const [analysis, setAnalysis] = useState<{ ir: string; value: ModuleInfo }>({ ir: examples.addZero.ir, value: exampleModule })
  const [theme, setTheme] = useState<Theme>('system')
  const [progress, setProgress] = useState('')
  const [loading, setLoading] = useState<Loading | null>(null)
  const [result, setResult] = useState<Result>()
  const [synced, setSynced] = useState<Synced>()
  // Lean's messages about the file it has, as they arrive.
  const [diagnostics, setDiagnostics] = useState<Diagnostic[]>([])
  const [cursor, setCursor] = useState({ line: 1, column: 1 })
  const [dark, setDark] = useState(false)
  // Check a moment after each edit, as an editor does.
  const [live, setLive] = useState(() => localStorage.getItem('live') !== 'off')
  const [revision, setRevision] = useState(0)
  const revisionRef = useRef(0)
  const runs = useRef(0)
  const clients = useRef({ browser: new LeanClient(connectBrowser), native: new LeanClient(connectNative) }).current
  const [checker, setChecker] = useState<Checker>(() => localStorage.getItem('checker') === 'native' ? 'native' : 'browser')
  const lean = clients[checker]
  const scriptEditor = useRef<EditorHandle | null>(null)
  const currentAnalysis = analysis.ir === ir ? analysis.value : undefined
  const selection = currentAnalysis ? selectPair(available(currentAnalysis), pair) : undefined
  const header = mode && selection?.source && selection.target ? theoremHeader(ir, selection, mode) : ''
  const currentResult = result?.revision === revision ? result : undefined
  const status = useElapsed(progress || loading?.label || '')

  useEffect(() => {
    lean.onLoading = setLoading
    const stopListening = lean.listen({
      notification: (method, params) => {
        if (method === 'textDocument/publishDiagnostics' && (params as { uri: string }).uri === lean.uri) {
          setDiagnostics((params as { diagnostics: Diagnostic[] }).diagnostics)
        }
      },
      stop: () => {
        setSynced(undefined)
        setDiagnostics([])
      },
    })
    return () => {
      stopListening()
      lean.onLoading = () => {}
      lean.stop()
      setLoading(null)
    }
  }, [lean])

  useEffect(() => localStorage.setItem('live', live ? 'on' : 'off'), [live])

  useEffect(() => {
    localStorage.setItem('checker', checker)
    // Load the browser's Lean before the first check, and warm it up. Native Lean starts with the
    // first check: the helper may not be running.
    if (checker === 'browser') lean.check(warmup.proof).catch(() => {})
  }, [lean, checker])

  /** Give Lean's server a file, and wait for its messages about it. */
  async function check(text: string, proof?: Synced) {
    setSynced(proof)
    setDiagnostics([])
    return (await lean.check(text, setProgress)).diagnostics.map(diagnosticMessage)
  }

  function cancel() {
    lean.stop()
  }

  useEffect(() => {
    const media = matchMedia('(prefers-color-scheme: dark)')
    const apply = () => {
      const dark = theme === 'dark' || (theme === 'system' && media.matches)
      document.documentElement.dataset.theme = dark ? 'dark' : 'light'
      setEditorTheme(dark)
      setDark(dark)
    }
    apply()
    media.addEventListener('change', apply)
    return () => media.removeEventListener('change', apply)
  }, [theme])

  function invalidate() {
    setRevision(++revisionRef.current)
  }

  function chooseMode(next: Mode | '') {
    const pristine = !mode || script === defaultTactic(mode)
    setMode(next)
    if (pristine) setScript(next ? defaultTactic(next) : '')
    invalidate()
  }

  /** Open the inputs of a share link. */
  function openShared(shared: Shared) {
    setIr(shared.ir)
    setPair({ source: shared.source, target: shared.target })
    setMode(shared.mode)
    setScript(shared.script)
    invalidate()
  }

  // A share link opens its inputs: on load, and when a link is pasted into this tab.
  useEffect(() => {
    const open = () => void readShareHash(location.hash).then((shared) => shared && openShared(shared))
    open()
    addEventListener('hashchange', open)
    return () => removeEventListener('hashchange', open)
  }, [])

  // Share: put a link to the inputs in the address bar, and copy it.
  const [shareState, setShareState] = useState('')
  async function share() {
    setShareState('Making link…')
    try {
      const hash = await shareHash({ mode, ir, script, source: pair.source, target: pair.target })
      const url = new URL(location.href)
      url.hash = hash
      history.replaceState(null, '', url)
      const copied = await navigator.clipboard.writeText(url.href).then(() => true, () => false)
      setShareState(copied ? 'Link copied' : 'Link in the address bar')
    } catch (error) {
      setShareState('Could not make a link')
      console.error(error)
    }
    setTimeout(() => setShareState(''), 2000)
  }

  function loadExample(key: string) {
    const example = examples[key]
    if (!example) return
    setIr(example.ir)
    setAnalysis({ ir: example.ir, value: exampleModule })
    setPair({ source: '', target: '' })
    setMode(example.mode)
    setScript(defaultTactic(example.mode))
    invalidate()
  }

  async function run() {
    if (!mode) return
    // A newer run replaces this one: Lean's server stops checking the older text.
    const id = ++runs.current
    const checkedRevision = revisionRef.current
    const respond = (status: Result['status'], messages: string[]) => {
      if (revisionRef.current === checkedRevision) setResult({ status, messages, revision: checkedRevision })
    }
    setProgress('Preparing check…')
    setResult(undefined)
    try {
      let inspected = currentAnalysis
      if (!inspected) {
        const output = await check(inspectModule(ir))
        const prefix = 'LLVM_WEB_FUNCTIONS '
        const listed = output.find(({ text, error }) => !error && text.startsWith(prefix))
        if (!listed) {
          throw new Error(output.map(({ text }) => text).join('\n') || 'Lean did not return the parsed functions.')
        }
        if (revisionRef.current !== checkedRevision) return
        inspected = (JSON.parse(listed.text.slice(prefix.length)) as { result: ModuleInfo }).result
        setAnalysis({ ir, value: inspected })
      }
      if ('error' in inspected) return respond('Input error', [inspected.error])
      if (!inspected.functions.length) return respond('Input error', ['The IR has no function definitions.'])
      const selected = selectPair(inspected.functions, pair)
      if (!selected.source || !selected.target) {
        return respond('Select functions', [
          'Choose the source and target functions above the IR. ' +
          'By default, they are the first functions whose names start with src and tgt.'])
      }
      const checkedHeader = theoremHeader(ir, selected, mode)
      const checkedScript = script
      const output = await check(proofFile(checkedHeader, checkedScript), { header: checkedHeader, script: checkedScript })
      // The certificate is Lean's message at the `#llvm_web_certify` command, after the script.
      const certificate = 'LLVM_WEB_CERTIFIED'
      const line = certifyLine(checkedHeader, checkedScript) + 1
      const certificates = output.filter(({ text, pos }) => pos?.line === line && (text === certificate || text === `${certificate} compiler`))
      const certified = certificates.length > 0 && !output.some(({ error }) => error)
      // Lean's own messages are in the infoview and the editor; these are the page's.
      const messages: string[] = []
      if (certified) {
        if (certificates.some(({ text }) => text.endsWith(' compiler'))) messages.push(compilerNote)
        if (inspected.hasGlobals) {
          messages.push('This theorem compares both functions under the same well-formed caller memory.')
        }
        if (checker === 'native') messages.push('Checked with native Lean.')
        respond(mode === 'prove' ? 'Proved' : 'Disproved', messages)
      } else {
        const errors = output.filter(({ error }) => error)
        const outside = errors.filter((message) => !scriptRange(message, checkedHeader, checkedScript)).map(({ text }) => text)
        respond('Unresolved', errors.length
          ? [`Lean reported ${errors.length === 1 ? 'an error' : `${errors.length} errors`}; see the messages below.`, ...outside]
          : ['Lean did not certify the theorem.'])
      }
    } catch (error) {
      if (!(error instanceof Superseded)) respond('Unresolved', [error instanceof Error ? error.message : String(error)])
    } finally {
      if (runs.current === id) setProgress('')
    }
  }

  // Live checks: run once the input has not changed for a moment. A run records the revision it
  // checked, and a newer run replaces a running one.
  const runLatest = useRef(run)
  runLatest.current = run
  useEffect(() => {
    if (!live || !mode || result?.revision === revision) return
    const timer = setTimeout(() => void runLatest.current(), 400)
    return () => clearTimeout(timer)
  }, [live, mode, revision])

  // The script editor shows a part of the proof file. While the server has this very text, the
  // editor asks it for hovers, completions and so on, at the file's positions.
  const current = synced && synced.header === header && synced.script === script ? synced : undefined
  const latest = useRef({ current, synced, live, script })
  latest.current = { current, synced, live, script }
  const server = useMemo<EditorServer>(() => ({
    uri: () => latest.current.current && lean.uri,
    request: (method, params) => lean.request(method, params),
    toFile: ({ line, column }) => {
      const file = latest.current.current
      return file ? filePosition(file.header, file.script, line, column) : null
    },
    toEditor: (position) => {
      const file = latest.current.current
      return file ? editorPosition(file.header, file.script, position) : null
    },
    toEditorText: scriptText,
    // Completions are asked for while typing, before the live check has sent the new text.
    prepare: async (text) => {
      const pause = () => new Promise((resolve) => setTimeout(resolve, 20))
      // First the page's state catches up with the editor, then the server with the page.
      for (let waited = 0; waited < 500 && latest.current.script !== text(); waited += 20) await pause()
      if (latest.current.current || !latest.current.live) return
      void runLatest.current()
      for (let waited = 0; waited < 2000 && !latest.current.current; waited += 20) await pause()
    },
    onRefresh: (changed) => lean.listen({ refresh: changed, start: changed }),
  }), [lean])

  // Lean's messages about the script, shown in the editor until the next check of this theorem.
  const proofMarkers = useMemo(() => synced && synced.header === header ? diagnostics.flatMap((diagnostic) => {
    const message = diagnosticMessage(diagnostic)
    const range = scriptRange(message, synced.header, synced.script)
    return range ? [{ ...range, message: message.text, severity: message.severity }] : []
  }) : [], [diagnostics, synced, header])

  // The infoview follows the cursor, at its position in the file the server has.
  const position = synced ? filePosition(synced.header, synced.script, cursor.line, cursor.column) : undefined

  /** Places of the proof file in the script editor; `null` outside the script. */
  function inScript(range: Range) {
    const file = latest.current.synced
    const start = file && editorPosition(file.header, file.script, range.start)
    const end = file && editorPosition(file.header, file.script, range.end)
    return start && end ? { start, end } : null
  }

  // The infoview changes the proof: it inserts a suggested tactic, for example.
  function applyEdits(edits: FileEdit[]) {
    scriptEditor.current?.edit(edits.flatMap(({ range, newText }) => {
      const place = inScript(range)
      return place ? [{ ...place, text: scriptText(newText) }] : []
    }))
  }

  function reveal(range: Range) {
    const place = inScript(range)
    if (place) scriptEditor.current?.reveal(place.start, place.end)
  }

  // The page's verdict, beside the infoview's title: Lean's goals and messages are below it.
  const tone = progress || !currentResult ? 'pending'
    : ['Proved', 'Disproved'].includes(currentResult.status) ? 'certified'
      : currentResult.status === 'Unresolved' ? 'unresolved' : 'invalid'
  function verdict() {
    const text = status || currentResult?.status || (result ? 'Out of date' : mode ? 'Not checked' : '')
    return text && <span className={`verdict ${tone}`} role="status"
      title={!progress && !currentResult && result ? 'Run again to check the current inputs and script.' : undefined}>{text}</span>
  }
  // What the page adds to the verdict, such as what a proof trusts, or why Lean did not run.
  const notes = progress ? [] : currentResult ? currentResult.messages
    : mode ? [] : ['Choose Prove or Disprove, then run Lean.']

  function download() {
    const url = URL.createObjectURL(new Blob([proofFile(header, script)], { type: 'text/plain;charset=utf-8' }))
    const anchor = document.createElement('a')
    anchor.href = url
    anchor.download = 'Rewrite.lean'
    anchor.click()
    setTimeout(() => URL.revokeObjectURL(url), 1000)
  }

  function irPane() {
    const names = available(currentAnalysis)
    return <Pane label="LLVM IR" controls={<div className="pane-actions">
      {sides.map((side) => <label className="function" key={side}>{sideNames[side]}
        <select aria-label={`${sideNames[side]} function`} value={selection?.[side] ?? ''} disabled={!names.length}
          onChange={(event) => { setPair({ ...pair, [side]: event.target.value }); invalidate() }}>
          {!selection?.[side] && <option value="">{names.length ? 'Select' : 'Function'}</option>}
          {names.map((name) => <option key={name}>{name}</option>)}
        </select>
      </label>)}
    </div>}>
      <Editor label="LLVM IR" language="ir" value={ir} markers={parseMarkers(currentAnalysis)}
        onChange={(value) => { setIr(value); invalidate() }} />
    </Pane>
  }

  const layoutQuery = '(max-width: 800px)'
  const [narrow, setNarrow] = useState(() => matchMedia(layoutQuery).matches)
  useEffect(() => {
    const media = matchMedia(layoutQuery)
    const resize = () => setNarrow(media.matches)
    media.addEventListener('change', resize)
    return () => media.removeEventListener('change', resize)
  }, [])

  return <div className="app">
    <header className="toolbar">
      <h1>Lean Nano LLVM</h1>
      <select aria-label="Example" value="" onChange={(event) => loadExample(event.target.value)}>
        <option value="" disabled>Examples</option>
        {Object.entries(examples).map(([key, example]) => <option value={key} key={key}>{example.label}</option>)}
      </select>
      <select aria-label="Proof mode" value={mode} onChange={(event) => chooseMode(event.target.value as Mode | '')}>
        <option value="" disabled>Prove or disprove</option>
        <option value="prove">Prove</option>
        <option value="disprove">Disprove</option>
      </select>
      <select aria-label="Checker" value={checker}
        title="Native Lean runs through the helper started with: npm run lean-helper"
        onChange={(event) => { setChecker(event.target.value as Checker); invalidate() }}>
        <option value="browser">Browser Lean</option>
        <option value="native">Native Lean</option>
      </select>
      <button className="primary" disabled={!mode} onClick={run}>Run</button>
      <label className="live" title="Check again a moment after each edit">
        <input type="checkbox" checked={live} onChange={(event) => setLive(event.target.checked)} />Live
      </label>
      {progress && <button onClick={cancel}>Cancel</button>}
      <div className="toolbar-status" />
      <button onClick={() => void share()} disabled={!!shareState}
        title="Copy a link to this IR, mode and proof">{shareState || 'Share'}</button>
      <label className="theme">Theme
        <select value={theme} onChange={(event) => setTheme(event.target.value as Theme)}>
          <option value="system">System</option><option value="light">Light</option><option value="dark">Dark</option>
        </select>
      </label>
      <a className="icon-link" href={repository} target="_blank" rel="noreferrer"
        title="Lean Nano LLVM on GitHub" aria-label="Lean Nano LLVM on GitHub">
        {/* GitHub's mark (Octicons mark-github). */}
        <svg viewBox="0 0 16 16" width="20" height="20" aria-hidden="true">
          <path fill="currentColor" d="M8 0c4.42 0 8 3.58 8 8a8.013 8.013 0 0 1-5.45 7.59c-.4.08-.55-.17-.55-.38 0-.27.01-1.13.01-2.2 0-.75-.25-1.23-.54-1.48 1.78-.2 3.65-.88 3.65-3.95 0-.88-.31-1.59-.82-2.15.08-.2.36-1.02-.08-2.12 0 0-.67-.22-2.2.82-.64-.18-1.32-.27-2-.27-.68 0-1.36.09-2 .27-1.53-1.03-2.2-.82-2.2-.82-.44 1.1-.16 1.92-.08 2.12-.51.56-.82 1.28-.82 2.15 0 3.06 1.86 3.75 3.64 3.95-.23.2-.44.55-.51 1.07-.46.21-1.61.55-2.33-.66-.15-.24-.6-.83-1.23-.82-.67.01-.27.38.01.53.34.19.73.9.82 1.13.16.45.68 1.31 2.69.94 0 .67.01 1.3.01 1.49 0 .21-.15.45-.55.38A7.995 7.995 0 0 1 0 8c0-4.42 3.58-8 8-8Z" />
        </svg>
      </a>
      {checker === 'browser' && loading
        ? <ProgressBar label="Loading Lean" fraction={loading.fraction} />
        : progress && <ProgressBar label="Running Lean" />}
    </header>
    <main className={narrow ? 'workspace workspace-narrow' : 'workspace'}>
      <PanelGroup direction={narrow ? 'vertical' : 'horizontal'} key={narrow ? 'narrow' : 'wide'}>
        <Panel defaultSize={47} minSize={24}>{irPane()}</Panel>
        <PanelResizeHandle className="handle" />
        <Panel defaultSize={53} minSize={24}>
          <PanelGroup direction="vertical">
            <Panel defaultSize={50} minSize={15}>
              <Pane label="Lean Proof" controls={<div className="pane-actions">
                <button disabled={!mode || script === defaultTactic(mode)} onClick={() => {
                  if (mode) { setScript(defaultTactic(mode)); invalidate() }
                }}>Restore default</button>
                <button disabled={!header} onClick={download}>Download .lean</button>
              </div>}>
                {header && <details className="statement">
                  <summary>Generated theorem</summary>
                  <pre>{header}</pre>
                </details>}
                <Editor label="Lean tactic script" language="lean" value={script} markers={proofMarkers}
                  onChange={(value) => { setScript(value); invalidate() }}
                  onCursor={(line, column) => setCursor({ line, column })} server={server} handle={scriptEditor} />
              </Pane>
            </Panel>
            <PanelResizeHandle className="handle" />
            <Panel defaultSize={50} minSize={15}>
              <Pane label="Lean Infoview" controls={verdict()}>
                {notes.length > 0 && <div className={`notes ${tone}`} aria-live="polite">
                  {notes.map((note, index) => <p key={index}>{note}</p>)}
                </div>}
                <Infoview client={lean} position={position} dark={dark} onEdit={applyEdits} onReveal={reveal} />
              </Pane>
            </Panel>
          </PanelGroup>
        </Panel>
      </PanelGroup>
    </main>
  </div>
}

createRoot(document.getElementById('root')!).render(<App />)
