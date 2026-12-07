// The examples: the repository's own refinement tests, which Lean certifies in the page
// (scripts/build-examples.ts writes them, test/repo-cases.test.ts checks them).
import { useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react'
import { colorize } from './editor'
import type { Inputs } from './share/inputs.ts'

export interface Example extends Inputs {
  /** The test file, without `Tests/` and `.lean`: the examples are grouped by it. */
  file: string
  /** The theorem's name. */
  title: string
}

/** `text` without the indentation its lines share, and without empty lines around it. */
function dedent(text: string) {
  const lines = text.replace(/^\s*\n|\s+$/g, '').split('\n')
  const margin = Math.min(...lines.filter((line) => line.trim()).map((line) => /^ */.exec(line)![0].length))
  return lines.map((line) => line.slice(margin)).join('\n')
}

/** The two sides of an example, to show them side by side; `rest` is what else its text holds. */
export function pairOf(example: Example): { source: string; target: string; rest: string } | undefined {
  // The text in pieces that each start at the left margin with `start`.
  const pieces = (start: RegExp) => {
    const found: string[] = []
    for (const line of example.text.split('\n')) {
      if (start.test(line) || !found.length) found.push(line)
      else found[found.length - 1] += '\n' + line
    }
    return found
  }
  const take = (list: string[], is: (piece: string) => boolean) => {
    const index = list.findIndex(is)
    return index < 0 ? undefined : list.splice(index, 1)[0]
  }
  if (example.input === 'ir') {
    const list = pieces(/^(define|declare|@|%|target|attributes|;)/)
    const named = (name: string) => (piece: string) => piece.startsWith('define') && piece.includes(`${name}(`)
    const source = take(list, named(example.source || '@src'))
    const target = take(list, named(example.target || '@tgt'))
    return source && target ? { source: dedent(source), target: dedent(target), rest: dedent(list.join('\n')) } : undefined
  }
  const list = pieces(/^\S/)
  const source = take(list, (piece) => /^def src\b/.test(piece))
  const target = take(list, (piece) => /^def tgt\b/.test(piece))
  const rest = list.filter((piece) => !/^open\b/.test(piece)).join('\n')
  return source && target ? { source: dedent(source), target: dedent(target), rest: dedent(rest) } : undefined
}

function Code({ text, language }: { text: string; language: 'ir' | 'lean' }) {
  const [html, setHtml] = useState<string>()
  useEffect(() => {
    let current = true
    void colorize(text, language).then((colored) => { if (current) setHtml(colored) }, () => {})
    return () => { current = false }
  }, [text, language])
  // Plain text until the colors are there, so the tip has its size at once.
  return html === undefined ? <pre>{text}</pre> : <pre dangerouslySetInnerHTML={{ __html: html }} />
}

/** A tip beside the example under the pointer: its two sides and its proof. */
function Preview({ example, anchor }: { example: Example; anchor: HTMLElement }) {
  const tip = useRef<HTMLDivElement>(null)
  const pair = useMemo(() => pairOf(example), [example])
  // Below the example if it fits there, else on the side with more room, and inside the window.
  useLayoutEffect(() => {
    const element = tip.current
    if (!element) return
    const at = anchor.getBoundingClientRect()
    const gap = 6
    const edge = 8
    element.style.maxHeight = ''
    const below = innerHeight - at.bottom - gap - edge
    const above = at.top - gap - edge
    const under = element.offsetHeight <= below || below >= above
    element.style.maxHeight = `${under ? below : above}px`
    element.style.top = `${under ? at.bottom + gap : at.top - gap - element.offsetHeight}px`
    element.style.left = `${Math.max(edge, Math.min(at.left, innerWidth - element.offsetWidth - edge))}px`
  }, [example, anchor, pair])
  return <div className="example-preview" role="tooltip" ref={tip}>
    <div className="preview-head">
      <strong>{example.title}</strong>
      <span className="preview-file">{example.file}</span>
      <span className={`tag ${example.mode}`}>{example.mode === 'disprove' ? 'Disprove' : 'Prove'}</span>
    </div>
    {pair ? <div className="preview-pair">
      <figure><figcaption>Source{example.input === 'ir' && <code>{example.source || '@src'}</code>}</figcaption><Code text={pair.source} language="ir" /></figure>
      <span className="preview-relation" title={example.mode === 'disprove' ? 'is not refined by' : 'is refined by'}>{example.mode === 'disprove' ? '⋣' : '⊒'}</span>
      <figure><figcaption>Target{example.input === 'ir' && <code>{example.target || '@tgt'}</code>}</figcaption><Code text={pair.target} language="ir" /></figure>
    </div> : <div className="preview-pair"><figure><figcaption>{example.input === 'ir' ? 'LLVM IR' : 'Definitions'}</figcaption><Code text={example.text.trim()} language="ir" /></figure></div>}
    {pair?.rest && <figure className="preview-rest"><figcaption>{example.input === 'ir' ? 'Also in the module' : 'With'}</figcaption><Code text={pair.rest} language="ir" /></figure>}
    <figure className="preview-proof"><figcaption>Proof</figcaption><Code text={example.proof.trim()} language="lean" /></figure>
  </div>
}

/** A button that opens the list of examples, with a search box and a table of contents. */
export function Examples({ onOpen }: { onOpen: (example: Example) => void }) {
  const [open, setOpen] = useState(false)
  const [examples, setExamples] = useState<Example[]>()
  const [query, setQuery] = useState('')
  const dialog = useRef<HTMLDialogElement>(null)
  const list = useRef<HTMLDivElement>(null)
  const contents = useRef<HTMLElement>(null)
  /** The file whose examples are at the top of the list. */
  const [at, setAt] = useState('')
  /** The example whose preview is shown, and its button. */
  const [preview, setPreview] = useState<{ example: Example; anchor: HTMLElement }>()
  const previewTimer = useRef<ReturnType<typeof setTimeout>>()
  // The first tip waits a moment, so moving across the list does not flash tips; the next ones
  // follow the pointer at once.
  function show(example: Example, anchor: HTMLElement) {
    clearTimeout(previewTimer.current)
    if (preview) setPreview({ example, anchor })
    else previewTimer.current = setTimeout(() => setPreview({ example, anchor }), 350)
  }
  function hide() {
    clearTimeout(previewTimer.current)
    setPreview(undefined)
  }
  useEffect(() => { if (!open) hide() }, [open])

  useEffect(() => {
    if (!open) return
    dialog.current?.showModal()
    // The examples are a file of their own, loaded when first asked for.
    if (!examples) void import('./examples.generated.json').then((module) => setExamples(module.default as Example[]))
  }, [open])

  const groups = useMemo(() => {
    const words = query.toLowerCase().split(/\s+/).filter(Boolean)
    const found = (examples ?? []).filter((example) => {
      const text = `${example.file} ${example.title} ${example.mode} ${example.input} ${example.text}`.toLowerCase()
      return words.every((word) => text.includes(word))
    })
    const byFile = new Map<string, Example[]>()
    for (const example of found) byFile.set(example.file, [...(byFile.get(example.file) ?? []), example])
    return { count: found.length, files: [...byFile] }
  }, [examples, query])

  const sections = () => [...list.current?.querySelectorAll<HTMLElement>('section') ?? []]
  // The contents follow the list: the entry of the section at its top is the marked one.
  function follow() {
    const top = list.current?.getBoundingClientRect().top ?? 0
    const shown = sections().reverse().find((section) => section.getBoundingClientRect().top <= top + 8) ?? sections()[0]
    setAt(shown?.dataset.file ?? '')
  }
  useEffect(follow, [groups])
  useEffect(() => { contents.current?.querySelector('[aria-current]')?.scrollIntoView({ block: 'nearest' }) }, [at])
  function jump(file: string) {
    const section = sections().find((section) => section.dataset.file === file)
    if (section && list.current) list.current.scrollTop = section.offsetTop
    setAt(file)
  }

  return <>
    <button onClick={() => setOpen(true)} title="The repository's tests, as examples">Examples</button>
    {open && <dialog className="examples" ref={dialog} aria-label="Examples" onClose={() => setOpen(false)}
      onClick={(event) => { if (event.target === dialog.current) dialog.current?.close() }}>
      <header>
        <input type="search" aria-label="Search examples" autoFocus value={query}
          placeholder="Search: a name, an instruction, prove, disprove, definitions…"
          onChange={(event) => setQuery(event.target.value)} />
        <span className="count">{examples ? `${groups.count} of ${examples.length}` : 'Loading…'}</span>
        <button onClick={() => dialog.current?.close()}>Close</button>
      </header>
      <div className="examples-body">
      <nav className="examples-contents" aria-label="Test files" ref={contents}>
        {groups.files.map(([file, list]) => <button key={file} aria-current={file === at ? 'true' : undefined} onClick={() => jump(file)}>
          <span className="example-title">{file}</span><span className="count">{list.length}</span>
        </button>)}
      </nav>
      <div className="examples-list" ref={list} onScroll={() => { follow(); hide() }} onPointerLeave={hide}>
        {groups.files.map(([file, list]) => <section key={file} data-file={file}>
          <h3>{file}</h3>
          <ul>
            {list.map((example, index) => <li key={index}>
              <button onClick={() => { onOpen(example); dialog.current?.close() }}
                onPointerEnter={(event) => show(example, event.currentTarget)}
                onFocus={(event) => { if (event.currentTarget.matches(':focus-visible')) show(example, event.currentTarget) }}
                onBlur={hide}>
                <span className="example-title">{example.title}</span>
                <span className={`tag ${example.mode}`}>{example.mode === 'disprove' ? 'Disprove' : 'Prove'}</span>
                {example.input === 'definitions' && <span className="tag">Definitions</span>}
              </button>
            </li>)}
          </ul>
        </section>)}
      </div>
      </div>
      {preview && <Preview example={preview.example} anchor={preview.anchor} />}
    </dialog>}
  </>
}
