// Lean's Unicode abbreviations, as in VS Code: type `\to` and get `→`, `\alpha` and get `α`.
// The list of abbreviations and the rules for replacing them are Lean's own
// (`@leanprover/unicode-input`); this file connects them to a Monaco editor.
import {
  AbbreviationProvider, AbbreviationRewriter, Range, type AbbreviationConfig, type AbbreviationTextSource,
} from '@leanprover/unicode-input'
import type * as monaco from 'monaco-editor/editor/editor.api.js'

const config: AbbreviationConfig = { abbreviationCharacter: '\\', customTranslations: {}, eagerReplacementEnabled: true }
const provider = new AbbreviationProvider(config)

/** Replace abbreviations typed in `editor`. Returns the function that stops it. */
export function replaceAbbreviations(editor: monaco.editor.IStandaloneCodeEditor) {
  const model = editor.getModel()!
  const offsets = () => (editor.getSelections() ?? []).map((selection) => {
    const start = model.getOffsetAt(selection.getStartPosition())
    return new Range(start, model.getOffsetAt(selection.getEndPosition()) - start)
  })
  // An abbreviation is underlined while it is typed.
  const underlined = editor.createDecorationsCollection()
  const source: AbbreviationTextSource = {
    async replaceAbbreviations(changes) {
      editor.pushUndoStop()
      const done = editor.executeEdits('lean-abbreviations', changes.map(({ range, newText }) => {
        const start = model.getPositionAt(range.offset)
        const end = model.getPositionAt(range.offsetEnd + 1)
        return {
          range: { startLineNumber: start.lineNumber, startColumn: start.column, endLineNumber: end.lineNumber, endColumn: end.column },
          text: newText, forceMoveMarkers: true,
        }
      }))
      editor.pushUndoStop()
      return done
    },
    selectionMoveMode: () => ({ kind: 'OnlyMoveCursorSelections', updateUnchangedSelections: false }),
    collectSelections: offsets,
    setSelections(selections) {
      editor.setSelections(selections.map(({ offset, offsetEnd }) => {
        const start = model.getPositionAt(offset)
        const end = model.getPositionAt(offsetEnd + 1)
        return { selectionStartLineNumber: start.lineNumber, selectionStartColumn: start.column, positionLineNumber: end.lineNumber, positionColumn: end.column }
      }))
    },
  }
  const rewriter = new AbbreviationRewriter(config, provider, source)
  const underline = () => void underlined.set([...rewriter.getTrackedAbbreviations()].map(({ range }) => {
    const start = model.getPositionAt(range.offset)
    const end = model.getPositionAt(range.offsetEnd + 1)
    return {
      range: { startLineNumber: start.lineNumber, startColumn: start.column, endLineNumber: end.lineNumber, endColumn: end.column },
      options: { inlineClassName: 'abbreviation' },
    }
  }))
  // One step at a time: a replacement changes the text, which is itself reported here.
  let queue = Promise.resolve()
  const then = (step: () => Promise<void>) => { queue = queue.then(step).then(underline, underline) }
  const subscriptions = [
    model.onDidChangeContent(({ changes }) => {
      rewriter.changeInput(changes.map((change) => ({ range: new Range(change.rangeOffset, change.rangeLength), newText: change.text })))
      then(() => rewriter.triggerAbbreviationReplacement())
    }),
    // Moving away from an abbreviation finishes it.
    editor.onDidChangeCursorSelection(() => then(() => rewriter.changeSelections(offsets()))),
    editor.onDidBlurEditorText(() => then(() => rewriter.replaceAllTrackedAbbreviations())),
  ]
  return () => {
    for (const subscription of subscriptions) subscription.dispose()
    underlined.clear()
  }
}
