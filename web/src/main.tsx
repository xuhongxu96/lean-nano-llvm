import { useEffect, useMemo, useRef, useState, type ReactNode } from 'react'
import { createRoot } from 'react-dom/client'
import { Panel, PanelGroup, PanelResizeHandle, type ImperativePanelGroupHandle } from 'react-resizable-panels'
import { Editor, setEditorTheme, type EditorHandle, type EditorMarker, type EditorServer } from './editor'
import { Infoview, type FileEdit } from './infoview/Infoview'
import { LeanClient, Superseded, type Diagnostic, type Range } from './lsp/client'
import { connectBrowser, connectNative, type Loading } from './lsp/connection'
import {
  certificate, certifyLine, counterexample, definitionsFromIr, definitionsHeader, definitionsRegion, proofRegion, regionRange, toEditor, toFile, type Region, defaultProof, diagnosticMessage, goalStatement,  examples, filePosition, inspectModule, proofFile,
  selectPair, theoremHeader, warmup, type Mode, type Pair,
} from './proof'
import { ProgressBar } from './ProgressBar'
import { Examples } from './Examples'
import { readShareHash, shareHash, type Inputs } from './share/link'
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
  /** The definitions in the header, in the Definitions mode. */
  definitions?: string
}
/** The editors that show a part of the proof file. */
type Part = 'definitions' | 'proof'
const region = (file: Synced, part: Part): Region | undefined => part === 'proof' ? proofRegion(file.header, file.script)
  : file.definitions === undefined ? undefined : definitionsRegion(file.definitions)

const sideNames: Record<Side, string> = { source: 'Source', target: 'Target' }
const sides: Side[] = ['source', 'target']
const available = (result?: ModuleInfo) => result && 'functions' in result ? result.functions : []
const exampleModule: ModuleInfo = { functions: ['@src', '@tgt'], hasGlobals: false }

function parseMarkers(result?: ModuleInfo): EditorMarker[] {
  if (!result || !('error' in result)) return []
  const line = /\bline (\d+)/i.exec(result.error)
  return [{ line: line ? Number(line[1]) : 1, message: result.error }]
}

const repository = 'https://github.com/arco-compilers/lean-nano-llvm'

const preNote = 'The page found no values of the parameters that satisfy the precondition (pre). ' +
  'If there are none, the theorem says nothing: check the precondition.'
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

/** A titled panel. `title` stands in place of the label as the visible title, such as a menu. */
function Pane({ label, title, controls, children }: { label: string; title?: ReactNode; controls?: ReactNode; children: ReactNode }) {
  return <section className="pane" aria-label={label}>
    <header className="pane-header">{title ? <h2 className="pane-title">{title}</h2> : <h2>{label}</h2>}{controls}</header>
    {children}
  </section>
}

function App() {
  const [ir, setIr] = useState(examples.addZero.ir)
  const [mode, setMode] = useState<Mode | ''>('')
  // What the left panel holds: an LLVM module, or Lean definitions of `src` and `tgt`.
  const [input, setInput] = useState<Inputs['input']>('ir')
  const [definitions, setDefinitions] = useState('')
  // The editor the infoview follows: the one the cursor moved in last.
  const [part, setPart] = useState<Part>('proof')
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
  // Whether Lean shows the programs in its goals in LLVM syntax, or as the terms they are.
  const [llvmSyntax, setLlvmSyntax] = useState(() => localStorage.getItem('llvmSyntax') !== 'off')
  const syntaxChosen = useRef(llvmSyntax)
  useEffect(() => {
    localStorage.setItem('llvmSyntax', llvmSyntax ? 'on' : 'off')
    if (syntaxChosen.current === llvmSyntax) return
    syntaxChosen.current = llvmSyntax
    // The choice is the module the file imports. A running Lean does not take up a changed
    // import, so Lean starts again, and the page checks the file again.
    lean.stop(new Error('Lean was restarted.'))
    void runLatest.current()
  }, [llvmSyntax])
  const [revision, setRevision] = useState(0)
  const revisionRef = useRef(0)
  const runs = useRef(0)
  // The revision of the inputs that the last run checked, or checks now.
  const ran = useRef(-1)
  const clients = useRef({ browser: new LeanClient(connectBrowser), native: new LeanClient(connectNative) }).current
  const [checker, setChecker] = useState<Checker>(() => localStorage.getItem('checker') === 'native' ? 'native' : 'browser')
  const lean = clients[checker]
  const editors = { proof: useRef<EditorHandle | null>(null), definitions: useRef<EditorHandle | null>(null) }
  const currentAnalysis = analysis.ir === ir ? analysis.value : undefined
  const selection = currentAnalysis ? selectPair(available(currentAnalysis), pair) : undefined
  const header = !mode ? '' : input === 'definitions' ? definitionsHeader(definitions, mode)
    : selection?.source && selection.target ? theoremHeader(ir, selection, mode) : ''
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
    if (checker === 'browser') lean.check(warmup.proof(llvmSyntax)).catch(() => {})
  }, [lean, checker])

  /** Give Lean's server a file, and wait for its messages about it. */
  async function check(text: string, proof?: Synced) {
    setSynced(proof)
    setDiagnostics([])
    const checked = await lean.check(text, setProgress)
    // Lean sends its messages as it finds them. It sends none for a text it has already: a
    // second check of the same file. So the messages it has are taken here as well.
    setDiagnostics(checked.diagnostics)
    return checked.diagnostics.map(diagnosticMessage)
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
    const pristine = !mode || script === defaultProof(mode)
    setMode(next)
    if (pristine) setScript(next ? defaultProof(next) : '')
    invalidate()
  }

  /** Open the inputs of a share link. */
  function openShared(shared: Inputs) {
    setInput(shared.input)
    if (shared.input === 'definitions') setDefinitions(shared.text)
    else {
      setIr(shared.text)
      setPair({ source: shared.source, target: shared.target })
    }
    setMode(shared.mode)
    setScript(shared.proof)
    invalidate()
  }

  /** Change what the left panel holds. Each kind keeps its text. */
  function chooseInput(next: Inputs['input']) {
    // The definitions start as what the IR states, to be changed by hand.
    if (next === 'definitions' && !definitions.trim()) setDefinitions(definitionsFromIr(ir, selection ?? pair))
    setInput(next)
    setPart('proof')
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
      const hash = await shareHash({
        mode, input, text: input === 'definitions' ? definitions : ir, proof: script, source: pair.source, target: pair.target,
      })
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

  async function run() {
    if (!mode) return
    // A newer run replaces this one: Lean's server stops checking the older text.
    const id = ++runs.current
    const checkedRevision = ran.current = revisionRef.current
    const respond = (status: Result['status'], messages: string[]) => {
      if (revisionRef.current === checkedRevision) setResult({ status, messages, revision: checkedRevision })
    }
    setProgress('Preparing check…')
    setResult(undefined)
    try {
      let inspected: ModuleInfo | undefined
      let checkedHeader: string
      const checkedDefinitions = input === 'definitions' ? definitions : undefined
      if (checkedDefinitions !== undefined) {
        checkedHeader = definitionsHeader(checkedDefinitions, mode)
      } else {
        inspected = currentAnalysis
        if (!inspected) {
          const output = await check(inspectModule(ir, llvmSyntax))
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
        checkedHeader = theoremHeader(ir, selected, mode)
      }
      const checkedScript = script
      const output = await check(proofFile(checkedHeader, checkedScript, llvmSyntax), { header: checkedHeader, script: checkedScript, definitions: checkedDefinitions })
      // The certificate is Lean's message at the `#llvm_web_certify` command, after the script.
      const line = certifyLine(checkedHeader, checkedScript) + 1
      const certificates = output.flatMap(({ text, pos }) => pos?.line === line ? certificate(text) ?? [] : [])
      const certified = certificates.length > 0 && !output.some(({ error }) => error)
      // Lean's own messages are in the infoview and the editor; these are the page's.
      const messages: string[] = []
      if (certified) {
        if (certificates.some(({ compiler }) => compiler)) messages.push(compilerNote)
        if (certificates.some(({ pre }) => pre === null)) messages.push(preNote)
        if (inspected && 'hasGlobals' in inspected && inspected.hasGlobals) {
          messages.push('This theorem compares both functions under the same well-formed caller memory.')
        }
        if (checker === 'native') messages.push('Checked with native Lean.')
        respond(mode === 'prove' ? 'Proved' : 'Disproved', messages)
      } else {
        const errors = output.filter(({ error }) => error)
        const shown = [proofRegion(checkedHeader, checkedScript), ...(checkedDefinitions === undefined ? [] : [definitionsRegion(checkedDefinitions)])]
        const outside = errors.filter((message) => !shown.some((part) => regionRange(message, part))).map(({ text }) => text)
        // Lean's errors in the script are in the infoview below; only the others need saying here.
        respond('Unresolved', errors.length ? outside : ['Lean did not certify the theorem.'])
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
    // Not when a run of these inputs started meanwhile, by hand: it would run them again, even
    // after that run was cancelled.
    const timer = setTimeout(() => { if (ran.current !== revisionRef.current) void runLatest.current() }, 400)
    return () => clearTimeout(timer)
  }, [live, mode, revision])

  // The Lean editors show parts of the proof file. While the server has this very text, an
  // editor asks it for hovers, completions and so on, at the file's positions.
  const current = synced && synced.header === header && synced.script === script ? synced : undefined
  const latest = useRef({ current, synced, live, script, definitions })
  latest.current = { current, synced, live, script, definitions }
  const revealLatest = useRef<(range: Range) => void>(() => {})
  // An editor asks for Lean's colors when it opens, and gets none if Lean does not have its
  // text yet (a newly opened Definitions pane). So it is told to ask again once Lean has it.
  const recolor = useRef(new Set<() => void>())
  useEffect(() => { if (current) for (const changed of recolor.current) changed() }, [current])
  const servers = useMemo(() => {
    const server = (part: Part): EditorServer => {
      const shown = (file?: Synced) => file && region(file, part)
      return {
        uri: () => shown(latest.current.current) && lean.uri,
        request: (method, params) => lean.request(method, params),
        toFile: ({ line, column }) => {
          const place = shown(latest.current.current)
          return place ? toFile(place, line, column) : null
        },
        toEditor: (position) => {
          const place = shown(latest.current.current)
          return place ? toEditor(place, position) : null
        },
        toEditorText: (text) => text,
        // Completions are asked for while typing, before the live check has sent the new text.
        prepare: async (text) => {
          const pause = () => new Promise((resolve) => setTimeout(resolve, 20))
          const mine = () => part === 'proof' ? latest.current.script : latest.current.definitions
          // First the page's state catches up with the editor, then the server with the page.
          for (let waited = 0; waited < 500 && mine() !== text(); waited += 20) await pause()
          if (latest.current.current || !latest.current.live) return
          void runLatest.current()
          for (let waited = 0; waited < 2000 && !latest.current.current; waited += 20) await pause()
        },
        reveal: (range) => revealLatest.current(range),
        // Lean asks for other things to be read again too (inlay hints), far more often.
        onRefresh: (changed) => {
          recolor.current.add(changed)
          const stop = lean.listen({ refresh: (method) => { if (method.includes('semanticTokens')) changed() }, start: changed })
          return () => { recolor.current.delete(changed); stop() }
        },
      }
    }
    return { proof: server('proof'), definitions: server('definitions') }
  }, [lean])

  // Lean's messages about each part, shown in its editor until the next check of this theorem.
  const markers = useMemo(() => {
    const of = (part: Part) => {
      const place = synced && synced.header === header ? region(synced, part) : undefined
      return place ? diagnostics.flatMap((diagnostic) => {
        const message = diagnosticMessage(diagnostic)
        const range = regionRange(message, place)
        // Lean says this at the end of a finished proof. The infoview shows it; underlining
        // the proof for it would look like a remark about the proof.
        if (message.text.trim() === 'Goals accomplished!') return []
        return range ? [{ ...range, message: message.text, severity: message.severity }] : []
      }) : []
    }
    return { proof: of('proof'), definitions: of('definitions') }
  }, [diagnostics, synced, header])

  // The theorem, as Lean stated it for the file it has.
  const statement = useMemo(() => synced && synced.header === header
    ? diagnostics.flatMap(({ message }) => goalStatement(message) ?? [])[0] : undefined, [diagnostics, synced, header])

  // The counterexample of the disproof Lean has checked.
  const witness = useMemo(() => synced && synced.header === header && currentResult?.status === 'Disproved'
    ? diagnostics.flatMap(({ message }) => counterexample(message) ?? []) : [], [diagnostics, synced, header, currentResult])

  // The infoview follows the cursor, at its position in the file the server has.
  const followed = synced && (region(synced, part) ?? region(synced, 'proof'))
  const position = followed ? toFile(followed, cursor.line, cursor.column) : undefined

  /** A place of the proof file in the editor that shows it; `null` if none does. */
  function inEditor(range: Range) {
    const file = latest.current.synced
    for (const part of ['proof', 'definitions'] as const) {
      const place = file && region(file, part)
      const start = place && toEditor(place, range.start)
      const end = place && toEditor(place, range.end)
      if (start && end) return { editor: editors[part].current, start, end }
    }
    return null
  }

  // The infoview changes the text: it inserts a suggested tactic, for example.
  function applyEdits(edits: FileEdit[]) {
    for (const { range, newText } of edits) {
      const place = inEditor(range)
      place?.editor?.edit([{ start: place.start, end: place.end, text: newText }])
    }
  }

  function reveal(range: Range) {
    const place = inEditor(range)
    place?.editor?.reveal(place.start, place.end)
  }
  revealLatest.current = reveal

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
    const url = URL.createObjectURL(new Blob([proofFile(header, script, llvmSyntax)], { type: 'text/plain;charset=utf-8' }))
    const anchor = document.createElement('a')
    anchor.href = url
    anchor.download = 'Rewrite.lean'
    anchor.click()
    setTimeout(() => URL.revokeObjectURL(url), 1000)
  }

  function inputPane() {
    const names = available(currentAnalysis)
    const kind = <select aria-label="Input" value={input} title="What to compare: functions of an LLVM module, or Lean definitions with parameters such as a bit width"
      onChange={(event) => chooseInput(event.target.value as Inputs['input'])}>
      <option value="ir">LLVM IR</option>
      <option value="definitions">Definitions</option>
    </select>
    if (input === 'definitions') {
      return <Pane label="Definitions" title={kind}>
        <Editor label="Lean definitions" language="lean" value={definitions} markers={markers.definitions}
          onChange={(value) => { setDefinitions(value); invalidate() }}
          onCursor={(line, column) => { setPart('definitions'); setCursor({ line, column }) }}
          server={servers.definitions} handle={editors.definitions} firstLine={definitionsRegion(definitions).start + 1} />
      </Pane>
    }
    return <Pane label="LLVM IR" title={kind} controls={<div className="pane-actions">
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

  // Where the infoview is: below the proof, or beside it as a third column.
  const [layout, setLayout] = useState<'below' | 'beside'>(() => localStorage.getItem('layout') === 'beside' ? 'beside' : 'below')
  const beside = layout === 'beside' && !narrow
  const columns = useRef<ImperativePanelGroupHandle>(null)
  const proofAndInfoview = useRef<ImperativePanelGroupHandle>(null)
  const firstLayout = useRef(true)
  useEffect(() => {
    localStorage.setItem('layout', layout)
    // The panels stay (so do the editors and the infoview); only their directions and sizes
    // change. With three columns, each gets a third. A size the user chose is kept until then.
    if (firstLayout.current && !beside) { firstLayout.current = false; return }
    firstLayout.current = false
    columns.current?.setLayout(beside ? [34, 66] : [47, 53])
    proofAndInfoview.current?.setLayout([50, 50])
  }, [layout, beside])

  return <div className="app">
    <header className="toolbar">
      <h1>Lean Nano LLVM</h1>
      <Examples onOpen={openShared} />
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
      <PanelGroup direction={narrow ? 'vertical' : 'horizontal'} key={narrow ? 'narrow' : 'wide'} ref={columns}>
        <Panel defaultSize={47} minSize={24}>{inputPane()}</Panel>
        <PanelResizeHandle className="handle" />
        <Panel defaultSize={53} minSize={24}>
          <PanelGroup direction={beside ? 'horizontal' : 'vertical'} ref={proofAndInfoview}>
            <Panel defaultSize={50} minSize={15}>
              <Pane label="Lean Proof" controls={<div className="pane-actions">
                {/* A narrow window has one column, with the infoview below. */}
                {!narrow && <button className="icon-button" onClick={() => setLayout(beside ? 'below' : 'beside')}
                  aria-label={beside ? 'Infoview below' : 'Infoview beside'}
                  title={beside ? 'Move Lean\'s infoview below the proof' : 'Move Lean\'s infoview beside the proof, as a third column'}>
                  {/* The layout this gives: a window split in two, the infoview's half filled. */}
                  <svg viewBox="0 0 16 16" width="16" height="16" aria-hidden="true">
                    <rect x="1.5" y="2.5" width="13" height="11" rx="1.5" fill="none" stroke="currentColor" />
                    {beside ? <rect x="2" y="8" width="12" height="5" fill="currentColor" opacity=".55" />
                      : <rect x="8" y="3" width="6" height="10" fill="currentColor" opacity=".55" />}
                  </svg>
                </button>}
                <button disabled={!mode || script === defaultProof(mode)} onClick={() => {
                  if (mode) { setScript(defaultProof(mode)); invalidate() }
                }}>Restore default</button>
                <button disabled={!header} onClick={download}>Download .lean</button>
              </div>}>
                {/* Always there, so the editor below does not move when Lean states the theorem. */}
                <div className="statement" title={statement ? 'The theorem the page states. `llvm_theorem := …` proves it.'
                  : 'The theorem the page states is shown here once Lean has checked the inputs.'}>
                  <span>theorem</span> {statement ? <code>{statement}</code> : <span>…</span>}
                </div>
                <Editor label="Lean proof" language="lean" value={script} markers={markers.proof}
                  onChange={(value) => { setScript(value); invalidate() }}
                  onCursor={(line, column) => { setPart('proof'); setCursor({ line, column }) }}
                  server={servers.proof} handle={editors.proof}
                  firstLine={header ? proofRegion(header, script).start + 1 : 1} />
              </Pane>
            </Panel>
            <PanelResizeHandle className="handle" />
            <Panel defaultSize={50} minSize={15}>
              <Pane label="Lean Infoview" controls={<div className="pane-actions">
                <label className="live" title="Show the programs in Lean's goals in LLVM syntax ([llvm-definition| … ]). Without it, Lean shows them as the terms they are.">
                  <input type="checkbox" checked={llvmSyntax} onChange={(event) => setLlvmSyntax(event.target.checked)} />LLVM syntax
                </label>
                {verdict()}
              </div>}>
                {notes.length > 0 && <div className={`notes ${tone}`} aria-live="polite">
                  {notes.map((note, index) => <p key={index}>{note}</p>)}
                </div>}
                {witness.length > 0 && <div className="witness" aria-label="Counterexample">
                  <h3>Counterexample</h3>
                  <dl>{witness.map(([name, value], index) => <div key={index}><dt>{name} =</dt><dd>{value}</dd></div>)}</dl>
                </div>}
                <Infoview client={lean} position={position} dark={dark} onEdit={applyEdits} onReveal={reveal}
                  onRestart={() => {
                    // As in VS Code: a new Lean for the file. Then the page checks it again, as **Run** does.
                    lean.stop(new Error('Lean was restarted.'))
                    void runLatest.current()
                  }} />
              </Pane>
            </Panel>
          </PanelGroup>
        </Panel>
      </PanelGroup>
    </main>
  </div>
}

createRoot(document.getElementById('root')!).render(<App />)
