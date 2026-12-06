import { useEffect, useMemo, useRef, useState, type ReactNode } from 'react'
import { createRoot } from 'react-dom/client'
import { Panel, PanelGroup, PanelResizeHandle } from 'react-resizable-panels'
import { Editor, setEditorTheme, type EditorHover, type EditorMarker } from './editor'
import {
  defaultTactic, examples, inspectModule, leanMessages, proofFile, scriptIndent, scriptRange, scriptStart, selectPair,
  theoremHeader, warmup, type LeanMessage, type Mode, type Pair,
} from './proof'
import type { GoalsAnswer, HoverAnswer, Position } from './protocol'
import { NativeLean } from './native'
import { ProgressBar } from './ProgressBar'
import { LeanWorker, type Loading } from './runtime'
import { readShareHash, shareHash, type Shared } from './share/link'
import './style.css'

type Side = keyof Pair
type Theme = 'system' | 'light' | 'dark'
// Where Lean runs: in this page (WASM), or natively through scripts/lean-helper.ts.
type Checker = 'browser' | 'native'
type ModuleInfo = { functions: string[]; hasGlobals: boolean } | { error: string }
interface Result {
  status: 'Proved' | 'Disproved' | 'Unresolved' | 'Select functions' | 'Input error'
  messages: string[]
  revision: number
}
/** The last check of a proof file: its theorem, script, and Lean's messages about it. */
interface Checked {
  header: string
  script: string
  messages: LeanMessage[]
  /** Checked by the browser runtime, whose last file the goal view asks about. */
  browser: boolean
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

/** The proof file position of a script position (lines and columns from 1, as in the editor). */
function filePosition(header: string, script: string, line: number, column: number): Position {
  // proofFile indents the lines that are not empty.
  const indent = script.split('\n')[line - 1] ? scriptIndent : 0
  return { line: scriptStart(header) + line - 1, character: column - 1 + indent }
}

/** The script position (from 1) of a proof file position, clamped to the script's start. */
function editorPosition(header: string, position: Position) {
  return { line: position.line - scriptStart(header) + 1, column: Math.max(position.character - scriptIndent, 0) + 1 }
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
  const [checked, setChecked] = useState<Checked>()
  const [cursor, setCursor] = useState({ line: 1, column: 1 })
  const [goals, setGoals] = useState<{ checked: Checked; answer: GoalsAnswer }>()
  // Check a moment after each edit, as an editor does.
  const [live, setLive] = useState(() => localStorage.getItem('live') !== 'off')
  const [revision, setRevision] = useState(0)
  const revisionRef = useRef(0)
  const lean = useRef(new LeanWorker(warmup)).current
  const native = useRef(new NativeLean()).current
  const [checker, setChecker] = useState<Checker>(() => localStorage.getItem('checker') === 'native' ? 'native' : 'browser')
  const currentAnalysis = analysis.ir === ir ? analysis.value : undefined
  const selection = currentAnalysis ? selectPair(available(currentAnalysis), pair) : undefined
  const header = mode && selection?.source && selection.target ? theoremHeader(ir, selection, mode) : ''
  const currentResult = result?.revision === revision ? result : undefined
  const status = useElapsed(progress || loading?.label || '')

  useEffect(() => {
    lean.onProgress = setProgress
    lean.onLoading = setLoading
    return () => lean.stop()
  }, [lean])

  useEffect(() => localStorage.setItem('live', live ? 'on' : 'off'), [live])

  useEffect(() => {
    localStorage.setItem('checker', checker)
    // Native checks do not need the browser runtime, so only load it when it is chosen.
    if (checker === 'browser') lean.warm()
  }, [lean, checker])

  function compile(code: string) {
    if (checker === 'browser') return lean.compile(code)
    setProgress('Running native Lean…')
    return native.compile(code)
  }

  function cancel() {
    lean.stop()
    native.stop()
  }

  useEffect(() => {
    const media = matchMedia('(prefers-color-scheme: dark)')
    const apply = () => {
      const dark = theme === 'dark' || (theme === 'system' && media.matches)
      document.documentElement.dataset.theme = dark ? 'dark' : 'light'
      setEditorTheme(dark)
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
    if (!mode || progress) return
    const checkedRevision = revisionRef.current
    const respond = (status: Result['status'], messages: string[]) => {
      if (revisionRef.current === checkedRevision) setResult({ status, messages, revision: checkedRevision })
    }
    setProgress('Preparing check…')
    setResult(undefined)
    try {
      let inspected = currentAnalysis
      if (!inspected) {
        // The goal view asks about the runtime's last file, which this check replaces.
        setChecked(undefined)
        const { lines, exitCode } = await compile(inspectModule(ir))
        const output = leanMessages(lines)
        const prefix = 'LLVM_WEB_FUNCTIONS '
        const listed = output.find(({ text, error }) => !error && text.startsWith(prefix))
        if (exitCode !== 0 || !listed) {
          const diagnostics = output.map(({ text }) => text).filter((text) => !text.startsWith(prefix))
          throw new Error(diagnostics.join('\n') || 'Lean did not return the parsed functions.')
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
      setChecked(undefined)
      const { lines, exitCode } = await compile(proofFile(checkedHeader, checkedScript))
      const output = leanMessages(lines)
      setChecked({ header: checkedHeader, script: checkedScript, messages: output, browser: checker === 'browser' })
      const certificate = 'LLVM_WEB_CERTIFIED'
      const certificates = output.filter(({ text }) => text === certificate || text === `${certificate} compiler`)
      const certified = exitCode === 0 && certificates.length > 0 && !output.some(({ error }) => error)
      const messages = output.filter((message) => !certificates.includes(message)).map((message) => {
        const range = scriptRange(message, checkedHeader, checkedScript)
        return range ? `Line ${range.line}: ${message.text}` : message.text
      })
      if (certified) {
        if (certificates.some(({ text }) => text.endsWith(' compiler'))) messages.push(compilerNote)
        if (inspected.hasGlobals) {
          messages.push('This theorem compares both functions under the same well-formed caller memory.')
        }
        if (checker === 'native') messages.push('Checked with native Lean.')
        respond(mode === 'prove' ? 'Proved' : 'Disproved', messages)
      } else {
        respond('Unresolved', messages.length ? messages : ['Lean did not certify the theorem.'])
      }
    } catch (error) {
      respond('Unresolved', [error instanceof Error ? error.message : String(error)])
    } finally {
      setProgress('')
    }
  }

  // Live checks: run once the input has not changed for a moment and no check is running. A run
  // records the revision it checked, so this also re-runs after edits made during a check.
  const runLatest = useRef(run)
  runLatest.current = run
  useEffect(() => {
    if (!live || !mode || progress || result?.revision === revision) return
    const timer = setTimeout(() => void runLatest.current(), 700)
    return () => clearTimeout(timer)
  }, [live, mode, progress, result, revision])

  // The goal view: the goals at the cursor, asked of the runtime's last check while it matches the
  // editor. Lean's server answers from that check, as an editor's goal view does.
  const current = checked?.browser && checked.header === header && checked.script === script ? checked : undefined
  const latestChecked = useRef(checked)
  latestChecked.current = checked
  useEffect(() => {
    if (!current) return
    let stale = false
    const timer = setTimeout(async () => {
      const answer = await lean.query('goals', filePosition(current.header, current.script, cursor.line, cursor.column))
      if (!stale) setGoals({ checked: current, answer: answer as GoalsAnswer })
    }, 100)
    return () => { stale = true; clearTimeout(timer) }
  }, [lean, current, cursor])

  async function hover(line: number, column: number): Promise<EditorHover | null> {
    if (!current) return null
    const answer = await lean.query('hover', filePosition(current.header, current.script, line, column)) as HoverAnswer
    // The text may have changed while Lean answered.
    if (!answer || latestChecked.current !== current) return null
    const start = editorPosition(current.header, answer.range.start)
    const end = editorPosition(current.header, answer.range.end)
    const inScript = start.line >= 1 && end.line >= 1
    return {
      contents: answer.contents,
      range: inScript ? { line: start.line, column: start.column, endLine: end.line, endColumn: end.column } : undefined,
    }
  }

  // Lean's messages about the script, shown in the editor until the next check of this theorem.
  const proofMarkers = useMemo(() => checked && checked.header === header ? checked.messages.flatMap((message) => {
    const range = scriptRange(message, checked.header, checked.script)
    return range ? [{ ...range, message: message.text, severity: message.severity }] : []
  }) : [], [checked, header])

  // The goals at the cursor, shown in Results between the status and Lean's messages.
  function goalView() {
    if (progress || !current || goals?.checked !== current) return null
    if (!goals.answer) return <p className="hint">Place the cursor in the proof to see its goals.</p>
    if (!goals.answer.length) return <p>No goals</p>
    return <>
      <p>{goals.answer.length === 1 ? '1 goal' : `${goals.answer.length} goals`}</p>
      {goals.answer.map((goal, index) => <pre className="goal" key={index}>{goal}</pre>)}
    </>
  }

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
      <select aria-label="Checker" value={checker} disabled={!!progress}
        title="Native Lean runs through the helper started with: npm run lean-helper"
        onChange={(event) => { setChecker(event.target.value as Checker); invalidate() }}>
        <option value="browser">Browser Lean</option>
        <option value="native">Native Lean</option>
      </select>
      <button className="primary" disabled={!mode || !!progress} onClick={run}>Run</button>
      <label className="live" title="Check again a moment after each edit">
        <input type="checkbox" checked={live} onChange={(event) => setLive(event.target.checked)} />Live
      </label>
      {progress && <button onClick={cancel}>Cancel</button>}
      <div className="toolbar-status" role="status">
        {status || currentResult?.status || (result ? 'Result out of date' : '')}
      </div>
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
            <Panel defaultSize={65} minSize={20}>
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
                  onCursor={(line, column) => setCursor({ line, column })} hover={hover} />
              </Pane>
            </Panel>
            <PanelResizeHandle className="handle" />
            <Panel defaultSize={35} minSize={16}>
              <Pane label="Results">
                <div className="results" aria-live="polite">
                  {progress ? <p>{progress}</p> : currentResult ? <p
                    className={['Proved', 'Disproved'].includes(currentResult.status) ? 'certified' : undefined}>
                    {currentResult.status}
                  </p> : <p>{result ? 'Run again to check the current inputs and script.'
                    : 'Choose Prove or Disprove, then run Lean.'}</p>}
                  {goalView()}
                  {!progress && currentResult?.messages.map((message, index) => <pre key={index}>{message}</pre>)}
                </div>
              </Pane>
            </Panel>
          </PanelGroup>
        </Panel>
      </PanelGroup>
    </main>
  </div>
}

createRoot(document.getElementById('root')!).render(<App />)
