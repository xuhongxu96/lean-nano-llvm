import { useEffect, useRef } from 'react'
import * as monaco from 'monaco-editor/editor/editor.api.js'
import EditorWorker from 'monaco-editor/editor/editor.worker.js?worker'
// editor.api.js is only the core editor. Each feature it lacks is a separate import; the proof
// pane needs hover, to show Lean's hover text and the messages of underlined errors.
import 'monaco-editor/features/hover/register.js'
import { LLVM_IR, registerLlvmIr } from './llvmIr.js'

self.MonacoEnvironment = { getWorker: () => new EditorWorker() }
registerLlvmIr(monaco)
monaco.languages.register({ id: 'lean' })
monaco.languages.setMonarchTokensProvider('lean', {
  tokenizer: { root: [
    [/--.*/, 'comment'],
    [/".*?"/, 'string'],
    [/\b(theorem|by|simp|rfl|exact|apply|intro|have|show|rw|llvm_\w+)\b/, 'keyword'],
    [/\d+/, 'number'],
  ] },
})

export function setEditorTheme(dark: boolean) {
  monaco.editor.setTheme(dark ? 'vs-dark' : 'vs')
}

/** A message shown in the editor. Lines and columns start at 1; a marker without columns covers its line. */
export interface EditorMarker {
  line: number
  message: string
  severity?: 'error' | 'warning' | 'information'
  column?: number
  endLine?: number
  endColumn?: number
}

/** Hover text (Markdown) for a range of the editor, lines and columns from 1. */
export interface EditorHover {
  contents: string
  range?: { line: number; column: number; endLine: number; endColumn: number }
}

interface EditorProps {
  label: string
  language: 'ir' | 'lean'
  value: string
  onChange: (value: string) => void
  markers?: EditorMarker[]
  /** Called with the cursor position (from 1) when it moves. */
  onCursor?: (line: number, column: number) => void
  hover?: (line: number, column: number) => Promise<EditorHover | null>
}

const severities = {
  error: monaco.MarkerSeverity.Error,
  warning: monaco.MarkerSeverity.Warning,
  information: monaco.MarkerSeverity.Info,
}

// Monaco asks every hover provider of a language; each editor answers for its own model.
const hovers = new Map<monaco.editor.ITextModel, NonNullable<EditorProps['hover']>>()
monaco.languages.registerHoverProvider('lean', {
  async provideHover(model, position) {
    const hover = await hovers.get(model)?.(position.lineNumber, position.column)
    if (!hover) return null
    const range = hover.range && new monaco.Range(hover.range.line, hover.range.column, hover.range.endLine, hover.range.endColumn)
    return { contents: [{ value: hover.contents }], range }
  },
})

export function Editor({ label, language, value, onChange, markers, onCursor, hover }: EditorProps) {
  const element = useRef<HTMLDivElement>(null)
  const model = useRef<monaco.editor.ITextModel | null>(null)
  const current = useRef({ value, onChange, onCursor, hover })
  current.current = { value, onChange, onCursor, hover }

  useEffect(() => {
    const text = monaco.editor.createModel(current.current.value, language === 'ir' ? LLVM_IR : 'lean')
    model.current = text
    const editor = monaco.editor.create(element.current!, {
      model: text, ariaLabel: label, automaticLayout: true, minimap: { enabled: false },
      fontSize: 14, scrollBeyondLastLine: false, tabSize: 2, padding: { top: 8 },
    })
    const subscription = text.onDidChangeContent(() => {
      const updated = text.getValue()
      if (updated !== current.current.value) current.current.onChange(updated)
    })
    const cursor = editor.onDidChangeCursorPosition(({ position }) => {
      current.current.onCursor?.(position.lineNumber, position.column)
    })
    hovers.set(text, (line, column) => current.current.hover?.(line, column) ?? Promise.resolve(null))
    return () => {
      hovers.delete(text)
      cursor.dispose()
      subscription.dispose()
      editor.dispose()
      text.dispose()
      model.current = null
    }
  }, [label, language])

  useEffect(() => {
    const text = model.current
    if (text && text.getValue() !== value) text.setValue(value)
  }, [value])

  useEffect(() => {
    const text = model.current
    if (!text) return
    const lines = text.getLineCount()
    monaco.editor.setModelMarkers(text, 'lean', (markers ?? []).map((marker) => {
      const line = Math.min(Math.max(marker.line, 1), lines)
      const endLine = Math.min(Math.max(marker.endLine ?? line, line), lines)
      let startColumn = marker.column ?? 1
      let endColumn = marker.endColumn ?? text.getLineMaxColumn(endLine)
      // A point (Lean reports some errors at one position) gets the rest of its word, or its line.
      if (endLine === line && endColumn <= startColumn) {
        const word = text.getWordAtPosition({ lineNumber: line, column: startColumn })
        endColumn = word ? word.endColumn : text.getLineMaxColumn(line)
        if (endColumn <= startColumn) startColumn = 1
      }
      return {
        severity: severities[marker.severity ?? 'error'], message: marker.message,
        startLineNumber: line, endLineNumber: endLine, startColumn, endColumn,
      }
    }))
  }, [markers])

  return <div className="editor" ref={element} />
}
