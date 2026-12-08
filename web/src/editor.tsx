import { useEffect, useRef, type MutableRefObject } from 'react'
import * as monaco from 'monaco-editor/editor/editor.api.js'
import EditorWorker from 'monaco-editor/editor/editor.worker.js?worker'
// editor.api.js is only the core editor. These are Monaco's own features: the context menu, the
// command palette (F1), find, moving and deleting by word, multiple cursors, folding, and what
// shows the answers of Lean's language server (hovers, completions, go to definition, …).
import 'monaco-editor/features/register.all.js'
// The suggest feature's own import registers only inline completions, not the list of suggestions.
import 'monaco-editor/editor/contrib/suggest/browser/suggestController.js'
// Likewise, this is the part that asks for the tokens of a whole document.
import 'monaco-editor/editor/contrib/semanticTokens/browser/documentSemanticTokens.js'
import { replaceAbbreviations } from './abbreviations'
import { LLVM_IR, registerLlvmIr } from './llvmIr.js'
import type { Position, Range } from './lsp/client'
import { semanticTokens } from './lsp/connection'

self.MonacoEnvironment = { getWorker: () => new EditorWorker() }
registerLlvmIr(monaco)
monaco.languages.register({ id: 'lean' })
// Colors until Lean's server has checked the text; its semantic tokens then replace them.
monaco.languages.setMonarchTokensProvider('lean', {
  tokenizer: { root: [
    [/--.*/, 'comment'],
    [/".*?"/, 'string'],
    [/\b(theorem|by|simp|rfl|exact|apply|intro|have|show|rw|llvm_\w+)\b/, 'keyword'],
    [/\d+/, 'number'],
  ] },
})
// The default themes have no colors for some of the kinds of names Lean's server reports.
for (const [name, base, colors] of [
  ['lean-light', 'vs', { function: '795e26', property: '001080', sorry: 'cf222e' }],
  ['lean-dark', 'vs-dark', { function: 'dcdcaa', property: '9cdcfe', sorry: 'ff7b72' }],
] as const) {
  monaco.editor.defineTheme(name, {
    base, inherit: true, colors: {},
    rules: [
      { token: 'function', foreground: colors.function },
      { token: 'method', foreground: colors.function },
      { token: 'property', foreground: colors.property },
      { token: 'leanSorryLike', foreground: colors.sorry },
    ],
  })
}

/** Where the editors put their hovers and lists: an element of the page itself, above all else. */
let widgets: HTMLElement | undefined
function overflowWidgets() {
  if (!widgets) {
    widgets = document.createElement('div')
    // Monaco's styles and theme colors apply to what is inside a `.monaco-editor`.
    widgets.className = 'monaco-editor editor-widgets'
    document.body.append(widgets)
  }
  return widgets
}

/** `text` as HTML with the editors' colors, for showing code outside an editor. */
export const colorize = (text: string, language: 'ir' | 'lean') =>
  monaco.editor.colorize(text, language === 'ir' ? LLVM_IR : 'lean', { tabSize: 2 })

export function setEditorTheme(dark: boolean) {
  monaco.editor.setTheme(dark ? 'lean-dark' : 'lean-light')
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

/** A place in an editor's text, lines and columns from 1. */
export interface EditorPosition {
  line: number
  column: number
}

/**
 * Lean's language server, for an editor that shows a part of the file the server checks.
 * Positions are translated both ways; an answer outside the editor's part is left out.
 */
export interface EditorServer {
  /** The file's URI, or `undefined` while no server has the editor's text. */
  uri(): string | undefined
  request(method: string, params: unknown): Promise<unknown>
  /** The file position of an editor position, or `null` while the server has another text. */
  toFile(position: EditorPosition): Position | null
  /** The editor position of a file position, or `null` outside the editor's part. */
  toEditor(position: Position): EditorPosition | null
  /** Text for the editor from text for the file: the server indents what it writes for the file. */
  toEditorText(text: string): string
  /** Give the server the editor's text (what `text` returns) now, for a question asked while typing. */
  prepare(text: () => string): Promise<void>
  /** Show a place of the file that this editor does not show: another editor may. */
  reveal(range: Range): void
  /** Calls `changed` when the server's colors of names may have changed. */
  onRefresh(changed: () => void): () => void
}

/** What a parent can do with an editor (see `EditorProps.handle`). */
export interface EditorHandle {
  /** Replace ranges of the text, as one step that can be undone. */
  edit(edits: { start: EditorPosition; end: EditorPosition; text: string }[]): void
  reveal(start: EditorPosition, end: EditorPosition): void
}

interface EditorProps {
  label: string
  language: 'ir' | 'lean'
  value: string
  onChange: (value: string) => void
  markers?: EditorMarker[]
  /** Called with the cursor position (from 1) when it moves. */
  onCursor?: (line: number, column: number) => void
  server?: EditorServer
  /** The number shown for the first line: the text's line in the file Lean checks. Default 1. */
  firstLine?: number
  handle?: MutableRefObject<EditorHandle | null>
}

const severities = {
  error: monaco.MarkerSeverity.Error,
  warning: monaco.MarkerSeverity.Warning,
  information: monaco.MarkerSeverity.Info,
}

// Monaco asks every provider of a language; each editor answers for its own model.
const servers = new Map<monaco.editor.ITextModel, () => EditorServer | undefined>()

/** What a provider needs to ask the server about `position`, or `null` when it cannot be asked. */
function ask(model: monaco.editor.ITextModel, position?: monaco.IPosition) {
  const server = servers.get(model)?.()
  const uri = server?.uri()
  if (!server || !uri) return null
  const at = position ? server.toFile({ line: position.lineNumber, column: position.column }) : { line: 0, character: 0 }
  if (!at) return null
  const range = (value?: Range) => {
    const start = value && server.toEditor(value.start)
    const end = value && server.toEditor(value.end)
    return start && end ? new monaco.Range(start.line, start.column, end.line, end.column) : undefined
  }
  // A request fails while the server restarts or the text changes; the feature then shows nothing.
  const request = <T,>(method: string, params: object) => server.request(method, { textDocument: { uri }, ...params })
    .then((value) => value as T | null, () => null)
  return { server, uri, at, range, request }
}

type Markup = string | { value: string } | undefined
const markdown = (text: Markup) => ({ value: typeof text === 'string' ? text : text?.value ?? '' })

monaco.languages.registerHoverProvider('lean', {
  async provideHover(model, position) {
    const lean = ask(model, position)
    const hover = await lean?.request<{ contents: Markup; range?: Range }>('textDocument/hover', { position: lean.at })
    return lean && hover ? { contents: [markdown(hover.contents)], range: lean.range(hover.range) } : null
  },
})

// Go to definition (F12, or Ctrl+click), for what the checked file itself defines: a lemma, or
// `src` and `tgt`. The page has no sources of the library to show.
type Link = { uri: string; range: Range } | { targetUri: string; targetSelectionRange: Range }
monaco.languages.registerDefinitionProvider('lean', {
  async provideDefinition(model, position) {
    const lean = ask(model, position)
    const links = await lean?.request<Link[] | Link>('textDocument/definition', { position: lean.at })
    const [link] = [links ?? []].flat()
    if (!lean || !link) return null
    const place = 'targetUri' in link ? { uri: link.targetUri, range: link.targetSelectionRange } : link
    if (place.uri !== lean.uri) return null
    const here = lean.range(place.range)
    if (here) return { uri: model.uri, range: here }
    lean.server.reveal(place.range)
    return null
  },
})

// The Language Server Protocol's kinds of completion, as Monaco's.
const kinds = monaco.languages.CompletionItemKind
const completionKinds: Record<number, monaco.languages.CompletionItemKind> = {
  1: kinds.Text, 2: kinds.Method, 3: kinds.Function, 4: kinds.Constructor, 5: kinds.Field, 6: kinds.Variable,
  7: kinds.Class, 8: kinds.Interface, 9: kinds.Module, 10: kinds.Property, 11: kinds.Unit, 12: kinds.Value,
  13: kinds.Enum, 14: kinds.Keyword, 15: kinds.Snippet, 16: kinds.Color, 17: kinds.File, 18: kinds.Reference,
  19: kinds.Folder, 20: kinds.EnumMember, 21: kinds.Constant, 22: kinds.Struct, 23: kinds.Event,
  24: kinds.Operator, 25: kinds.TypeParameter,
}
interface LeanCompletion {
  label: string
  kind?: number
  detail?: string
  documentation?: Markup
  sortText?: string
  insertText?: string
  textEdit?: { newText: string; range?: Range; insert?: Range; replace?: Range }
}
// The server's item for each one shown, to ask for its details when it is selected.
const completions = new WeakMap<monaco.languages.CompletionItem, { model: monaco.editor.ITextModel; item: LeanCompletion }>()
monaco.languages.registerCompletionItemProvider('lean', {
  triggerCharacters: ['.'],
  async provideCompletionItems(model, position, context) {
    await servers.get(model)?.()?.prepare(() => model.getValue())
    const lean = ask(model, position)
    const list = await lean?.request<{ items: LeanCompletion[]; isIncomplete?: boolean }>('textDocument/completion', {
      position: lean.at,
      context: { triggerKind: context.triggerKind + 1, triggerCharacter: context.triggerCharacter },
    })
    if (!lean || !list) return null
    const word = model.getWordUntilPosition(position)
    const typed = new monaco.Range(position.lineNumber, word.startColumn, position.lineNumber, position.column)
    return {
      incomplete: list.isIncomplete,
      suggestions: list.items.map((item) => {
        const edit = item.textEdit
        const insert = lean.range(edit?.insert ?? edit?.range)
        const replace = lean.range(edit?.replace ?? edit?.range)
        const suggestion: monaco.languages.CompletionItem = {
          label: item.label, kind: completionKinds[item.kind ?? 1] ?? kinds.Text, detail: item.detail,
          documentation: item.documentation && markdown(item.documentation), sortText: item.sortText,
          insertText: edit?.newText ?? item.insertText ?? item.label,
          range: insert && replace ? { insert, replace } : typed,
        }
        completions.set(suggestion, { model, item })
        return suggestion
      }),
    }
  },
  async resolveCompletionItem(suggestion) {
    const known = completions.get(suggestion)
    const item = known && await ask(known.model)?.server.request('completionItem/resolve', known.item)
      .then((value) => value as LeanCompletion, () => null)
    if (item) {
      suggestion.detail = item.detail ?? suggestion.detail
      suggestion.documentation = item.documentation ? markdown(item.documentation) : suggestion.documentation
    }
    return suggestion
  },
})

interface LeanSignatures {
  signatures: { label: string; documentation?: Markup; parameters?: { label: string | [number, number]; documentation?: Markup }[]; activeParameter?: number }[]
  activeSignature?: number
  activeParameter?: number
}
monaco.languages.registerSignatureHelpProvider('lean', {
  signatureHelpTriggerCharacters: [' '],
  async provideSignatureHelp(model, position) {
    await servers.get(model)?.()?.prepare(() => model.getValue())
    const lean = ask(model, position)
    const help = await lean?.request<LeanSignatures>('textDocument/signatureHelp', { position: lean.at })
    if (!help?.signatures.length) return null
    const active = help.activeSignature ?? 0
    return {
      value: {
        signatures: help.signatures.map((signature) => ({
          label: signature.label,
          documentation: signature.documentation && markdown(signature.documentation),
          parameters: (signature.parameters ?? []).map((parameter) => ({
            label: parameter.label, documentation: parameter.documentation && markdown(parameter.documentation),
          })),
        })),
        activeSignature: active,
        activeParameter: help.signatures[active]?.activeParameter ?? help.activeParameter ?? 0,
      },
      dispose() {},
    }
  },
})

monaco.languages.registerDocumentHighlightProvider('lean', {
  async provideDocumentHighlights(model, position) {
    const lean = ask(model, position)
    const highlights = await lean?.request<{ range: Range; kind?: number }[]>('textDocument/documentHighlight', { position: lean.at })
    return (highlights ?? []).flatMap(({ range, kind }) => {
      const shown = lean!.range(range)
      // Both number the kinds text, read, write; Monaco from 0.
      return shown ? [{ range: shown, kind: (kind ?? 1) - 1 }] : []
    })
  },
})

interface LeanEdit {
  changes?: Record<string, { range: Range; newText: string }[]>
  documentChanges?: { edits?: { range: Range; newText: string }[] }[]
}
interface LeanAction {
  title: string
  kind?: string
  isPreferred?: boolean
  edit?: LeanEdit
}
/** A server's edit of the file as an edit of the editor's text; edits outside it are left out. */
function workspaceEdit(model: monaco.editor.ITextModel, lean: NonNullable<ReturnType<typeof ask>>, edit?: LeanEdit) {
  const edits = [...Object.values(edit?.changes ?? {}).flat(), ...(edit?.documentChanges ?? []).flatMap((change) => change.edits ?? [])]
  return {
    edits: edits.flatMap(({ range, newText }) => {
      const shown = lean.range(range)
      return shown ? [{ resource: model.uri, versionId: undefined, textEdit: { range: shown, text: lean.server.toEditorText(newText) } }] : []
    }),
  }
}
// The server's action for each one shown: it writes the edit when the action is chosen.
const actions = new WeakMap<monaco.languages.CodeAction, { model: monaco.editor.ITextModel; action: LeanAction }>()
monaco.languages.registerCodeActionProvider('lean', {
  async provideCodeActions(model, range) {
    const lean = ask(model, range.getStartPosition())
    const end = lean?.server.toFile({ line: range.endLineNumber, column: range.endColumn })
    const found = lean && end ? await lean.request<LeanAction[]>('textDocument/codeAction', {
      range: { start: lean.at, end }, context: { diagnostics: [] },
    }) : null
    return {
      actions: (found ?? []).map((action) => {
        const shown: monaco.languages.CodeAction = {
          title: action.title, kind: action.kind, isPreferred: action.isPreferred,
          edit: action.edit && workspaceEdit(model, lean!, action.edit),
        }
        actions.set(shown, { model, action })
        return shown
      }),
      dispose() {},
    }
  },
  async resolveCodeAction(shown) {
    const known = actions.get(shown)
    const lean = known && ask(known.model)
    const resolved = await lean?.server.request('codeAction/resolve', known!.action).then((value) => value as LeanAction, () => null)
    if (lean && resolved?.edit) shown.edit = workspaceEdit(known!.model, lean, resolved.edit)
    return shown
  },
})

const refreshTokens = new monaco.Emitter<void>()
monaco.languages.registerDocumentSemanticTokensProvider('lean', {
  getLegend: () => semanticTokens,
  onDidChange: refreshTokens.event,
  async provideDocumentSemanticTokens(model) {
    const lean = ask(model)
    // Only the editor's part of the file is asked for. Lean answers once it has checked up to
    // the end of what is asked, so the definitions get their colors before the proof is done.
    const start = lean?.server.toFile({ line: 1, column: 1 })
    const end = lean?.server.toFile({ line: model.getLineCount() + 1, column: 1 })
    const tokens = start && end && await lean?.request<{ data: number[] }>('textDocument/semanticTokens/range', { range: { start, end } })
    if (!lean || !tokens) return null
    // Tokens are five numbers each: line and start (relative to the token before), length, type
    // and modifiers. Move the ones inside the editor's part to its positions.
    const data: number[] = []
    let line = 0
    let character = 0
    let lastLine = 0
    let lastCharacter = 0
    for (let index = 0; index + 4 < tokens.data.length; index += 5) {
      const [lines, start, length, type, modifiers] = tokens.data.slice(index, index + 5)
      character = lines ? start : character + start
      line += lines
      const shown = lean.server.toEditor({ line, character })
      const end = lean.server.toEditor({ line, character: character + length })
      if (!shown || !end || end.line !== shown.line) continue
      const shownLine = shown.line - 1
      const shownCharacter = shown.column - 1
      data.push(shownLine - lastLine, shownLine === lastLine ? shownCharacter - lastCharacter : shownCharacter,
        end.column - shown.column, type, modifiers)
      lastLine = shownLine
      lastCharacter = shownCharacter
    }
    return { data: new Uint32Array(data) }
  },
  releaseDocumentSemanticTokens() {},
})

export function Editor({ label, language, value, onChange, markers, onCursor, server, firstLine, handle }: EditorProps) {
  const element = useRef<HTMLDivElement>(null)
  const model = useRef<monaco.editor.ITextModel | null>(null)
  // What the editor reported and the page has not yet given back as `value`.
  const emitted = useRef<string[]>([])
  const current = useRef({ value, onChange, onCursor, server, firstLine })
  current.current = { value, onChange, onCursor, server, firstLine }
  const shown = useRef<monaco.editor.IStandaloneCodeEditor | null>(null)
  const lineNumbers = (line: number) => String(line + (current.current.firstLine ?? 1) - 1)
  // The numbers are drawn again when the first one changes.
  useEffect(() => shown.current?.updateOptions({ lineNumbers }), [firstLine])

  useEffect(() => {
    const text = monaco.editor.createModel(current.current.value, language === 'ir' ? LLVM_IR : 'lean')
    model.current = text
    const editor = monaco.editor.create(element.current!, {
      model: text, ariaLabel: label, automaticLayout: true, minimap: { enabled: false },
      fontSize: 14, scrollBeyondLastLine: false, tabSize: 2, padding: { top: 8 },
      'semanticHighlighting.enabled': true, lightbulb: { enabled: monaco.editor.ShowLightbulbIconMode.On },
      // Hovers and lists may leave the editor, and are above the rest of the page: the pane
      // would cut them off, and the bars above it would cover them.
      fixedOverflowWidgets: true, overflowWidgetsDomNode: overflowWidgets(),
      // Lean is written with Unicode (`∨`, `→`, `⊒`): no warnings that such a character looks
      // like an ASCII one.
      unicodeHighlight: { ambiguousCharacters: false, invisibleCharacters: false, nonBasicASCII: false },
      // The context menu, in the page itself and not in a shadow tree: the theme's colors do
      // not reach into one, and the menu had no background.
      useShadowDOM: false,
      // Monaco's own word list would hide Lean's completions among the words of the text.
      wordBasedSuggestions: 'off',
      // The file's line numbers, which Lean's messages and the infoview name.
      lineNumbers,
    })
    shown.current = editor
    const subscription = text.onDidChangeContent(() => {
      const updated = text.getValue()
      if (updated !== current.current.value) {
        emitted.current.push(updated)
        current.current.onChange(updated)
      }
    })
    const cursor = editor.onDidChangeCursorPosition(({ position }) => {
      current.current.onCursor?.(position.lineNumber, position.column)
    })
    servers.set(text, () => current.current.server)
    const stopAbbreviations = language === 'lean' ? replaceAbbreviations(editor) : () => {}
    const position = ({ line, column }: EditorPosition) => text.validatePosition({ lineNumber: line, column })
    if (handle) handle.current = {
      edit(edits) {
        editor.pushUndoStop()
        editor.executeEdits('lean', edits.map(({ start, end, text: replacement }) => ({
          range: monaco.Range.fromPositions(position(start), position(end)), text: replacement,
        })))
        editor.pushUndoStop()
      },
      reveal(start, end) {
        const range = monaco.Range.fromPositions(position(start), position(end))
        editor.setSelection(range)
        editor.revealRangeInCenterIfOutsideViewport(range)
        editor.focus()
      },
    }
    return () => {
      if (handle) handle.current = null
      servers.delete(text)
      stopAbbreviations()
      cursor.dispose()
      subscription.dispose()
      editor.dispose()
      text.dispose()
      model.current = null
    }
  }, [label, language, handle])

  // Lean's colors of names change as it checks the text.
  useEffect(() => server?.onRefresh(() => refreshTokens.fire()), [server])

  useEffect(() => {
    const text = model.current
    if (!text) return
    if (text.getValue() === value) {
      emitted.current = []
    } else if (!emitted.current.includes(value)) {
      // A value from outside, such as an example. A value the editor itself reported is an
      // older state of a fast edit, which the page is still catching up with: writing it back
      // would undo what was typed since.
      emitted.current = []
      text.setValue(value)
    }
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
