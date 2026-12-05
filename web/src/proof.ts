import type { Warmup } from './protocol'

export type Mode = 'prove' | 'disprove'
export type Pair = Record<'source' | 'target', string>

interface Example {
  label: string
  mode: Mode
  /** One module with the source and target functions, as in Alive2's tests. */
  ir: string
}

const imports = 'import LeanNanoLlvm.Refinement.Web\n\nopen LeanNanoLlvm Semantics Refinement\n\nset_option Elab.async false\n'

export const defaultTactic = (mode: Mode) => mode === 'disprove' ? 'llvm_disprove' : 'llvm_refine'

/** A position in a Lean file: `line` from 1, `column` from 0, as `lean --json` reports them. */
export interface LeanPosition {
  line: number
  column: number
}

export interface LeanMessage {
  text: string
  error: boolean
  severity: 'error' | 'warning' | 'information'
  pos?: LeanPosition
  endPos?: LeanPosition
}

function leanPosition(value: unknown): LeanPosition | undefined {
  const pos = value as Partial<LeanPosition> | null | undefined
  return Number.isInteger(pos?.line) && Number.isInteger(pos?.column) ? { line: pos!.line!, column: pos!.column! } : undefined
}

export function leanMessages(lines: string[]): LeanMessage[] {
  return lines.flatMap((line): LeanMessage[] => {
    try {
      const diagnostic = JSON.parse(line)
      if (typeof diagnostic?.data === 'string') {
        const severity = diagnostic.severity === 'error' || diagnostic.severity === 'warning' ? diagnostic.severity : 'information'
        return [{
          text: diagnostic.data.trimEnd(), error: severity === 'error', severity,
          pos: leanPosition(diagnostic.pos), endPos: leanPosition(diagnostic.endPos),
        }]
      }
    } catch {
      // The CLI also emits plain text during startup failures.
    }
    return line ? [{ text: line, error: false, severity: 'information' }] : []
  })
}

/** Where a message of the proof file is in the script, both from 1 as in the editor, if it is there. */
export function scriptRange(message: LeanMessage, header: string, script: string) {
  if (!message.pos) return undefined
  const start = scriptStart(header)
  const lines = script.split('\n')
  const line = message.pos.line - 1 - start
  if (line < 0 || line >= lines.length) return undefined
  const column = (pos: LeanPosition) => Math.max(0, pos.column - scriptIndent) + 1
  const end = message.endPos && message.endPos.line - 1 - start < lines.length ? message.endPos : undefined
  return {
    line: line + 1, column: column(message.pos),
    endLine: end ? end.line - start : line + 1,
    endColumn: end ? column(end) : lines[line].length + 1,
  }
}

export function leanString(value: string) {
  return JSON.stringify(value).replace(/(?:\\\\)|\\[bf]/g, (escape) => {
    if (escape === '\\b') return '\\x08'
    if (escape === '\\f') return '\\x0c'
    return escape
  })
}

/** A file that lists the module's functions (see `#llvm_web_functions`). */
export function inspectModule(ir: string) {
  return `${imports}
#llvm_web_functions ${leanString(ir)}
`
}

/** The bare name of a function selector: `@src` and `@"src x"` give `src` and `src x`. */
const bareName = (selector: string) => selector.replace(/^@"?/, '').replace(/"$/, '')

/**
 * The functions to compare: the ones chosen before while they still exist, otherwise, as in
 * Alive2, the first function whose name starts with `src` and the first with `tgt`.
 */
export function selectPair(functions: string[], previous: Partial<Pair> = {}): Pair {
  const select = (prefix: string, current?: string) => current && functions.includes(current) ? current
    : functions.find((name) => bareName(name).startsWith(prefix)) ?? ''
  return { source: select('src', previous.source), target: select('tgt', previous.target) }
}

export function theoremHeader(ir: string, pair: Pair, mode: Mode) {
  const refinement = `ll_refines% ${leanString(ir)}
    ${leanString(pair.source)} ${leanString(pair.target)}`
  return `theorem rewrite :\n  ${mode === 'disprove' ? `¬ (${refinement})` : refinement} := by`
}

/** Columns the script is indented by in the checked file, inside the theorem's `by` block. */
export const scriptIndent = 2

/**
 * The checked file. The script is written into the proof as it is, indented, so that Lean's
 * positions in the script are positions in the editor (see `scriptStart`).
 */
export function proofFile(header: string, script: string) {
  const indented = script.split('\n').map((line) => line && ' '.repeat(scriptIndent) + line).join('\n')
  return `${imports}
${header}
${indented}

#llvm_web_certify rewrite
`
}

/** The line (from 0) of the proof file where the script starts. */
export function scriptStart(header: string) {
  return `${imports}\n${header}\n`.split('\n').length - 1
}

export const examples: Record<string, Example> = {
  addZero: {
    label: 'Eliminate add zero',
    mode: 'prove',
    ir: 'define i32 @src(i32 %x) {\n  %r = add i32 %x, 0\n  ret i32 %r\n}\n\n' +
      'define i32 @tgt(i32 %x) {\n  ret i32 %x\n}\n',
  },
  addNsw: {
    label: 'Add an unsound nsw flag',
    mode: 'disprove',
    ir: 'define i8 @src(i8 %x, i8 %y) {\n  %r = add i8 %x, %y\n  ret i8 %r\n}\n\n' +
      'define i8 @tgt(i8 %x, i8 %y) {\n  %r = add nsw i8 %x, %y\n  ret i8 %r\n}\n',
  },
}

export const warmup: Warmup = {
  imports,
  proof: proofFile(
    theoremHeader(examples.addZero.ir, { source: '@src', target: '@tgt' }, 'prove'),
    defaultTactic('prove'),
  ),
}
