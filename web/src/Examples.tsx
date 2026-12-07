// The examples: the repository's own refinement tests, which Lean certifies in the page
// (scripts/build-examples.ts writes them, test/repo-cases.test.ts checks them).
import { useEffect, useMemo, useRef, useState } from 'react'
import type { Inputs } from './share/inputs.ts'

export interface Example extends Inputs {
  /** The test file, without `Tests/` and `.lean`: the examples are grouped by it. */
  file: string
  /** The theorem's name, or its line. */
  title: string
}

/** A button that opens the list of examples, with a search box. */
export function Examples({ onOpen }: { onOpen: (example: Example) => void }) {
  const [open, setOpen] = useState(false)
  const [examples, setExamples] = useState<Example[]>()
  const [query, setQuery] = useState('')
  const dialog = useRef<HTMLDialogElement>(null)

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
      <div className="examples-list">
        {groups.files.map(([file, list]) => <section key={file}>
          <h3>{file}</h3>
          <ul>
            {list.map((example, index) => <li key={index}>
              <button onClick={() => { onOpen(example); dialog.current?.close() }}>
                <span className="example-title">{example.title}</span>
                <span className={`tag ${example.mode}`}>{example.mode === 'disprove' ? 'Disprove' : 'Prove'}</span>
                {example.input === 'definitions' && <span className="tag">Definitions</span>}
              </button>
            </li>)}
          </ul>
        </section>)}
      </div>
    </dialog>}
  </>
}
