import type { Diagnostic, Position } from './lsp/client'

export type Mode = 'prove' | 'disprove'
export type Pair = Record<'source' | 'target', string>

interface Example {
  label: string
  mode: Mode
  /** One module with the source and target functions, as in Alive2's tests. */
  ir: string
}

const imports = 'import LeanNanoLlvm.Refinement.Web\n\nopen LeanNanoLlvm Semantics Refinement\n\nset_option Elab.async false\n'
/**
 * The same lines, with the module that also has the unexpanders: Lean then shows the programs
 * in its goals in LLVM syntax (`[llvm-definition| … ]`), and not as the terms they are.
 */
const importsWithSyntax = imports.replace('LeanNanoLlvm.Refinement.Web', 'LeanNanoLlvm.Refinement.WebSyntax')

/** The tactic that proves, or disproves, most rewrites. */
export const defaultTactic = (mode: Mode) => mode === 'disprove' ? 'llvm_disprove' : 'llvm_refine'

/** `llvm_theorem := by` and a tactic script: the proof of the page's theorem. */
export function tacticProof(script: string) {
  return `llvm_theorem := by\n${script.split('\n').map((line) => line && '  ' + line).join('\n')}`
}

/** The tactic script of a proof that is `tacticProof(script)`, as share links of version 1 hold. */
export function tacticScript(proof: string) {
  const [first, ...lines] = proof.split('\n')
  if (first !== 'llvm_theorem := by' || !lines.every((line) => !line || line.startsWith('  '))) return undefined
  return lines.map((line) => line.slice(2)).join('\n')
}

/** The proof the page starts with. Lemmas go above it. */
export const defaultProof = (mode: Mode) => tacticProof(defaultTactic(mode))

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

/** The messages `lean --json` prints, one JSON object on each line. */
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

/** A message of Lean's language server. */
export function diagnosticMessage(diagnostic: Diagnostic): LeanMessage {
  const severity = diagnostic.severity === 1 ? 'error' : diagnostic.severity === 2 ? 'warning' : 'information'
  const { start, end } = diagnostic.fullRange ?? diagnostic.range
  return {
    text: diagnostic.message.trimEnd(), error: severity === 'error', severity,
    pos: { line: start.line + 1, column: start.character }, endPos: { line: end.line + 1, column: end.character },
  }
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
export function inspectModule(ir: string, llvmSyntax = true) {
  return `${llvmSyntax ? importsWithSyntax : imports}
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

/**
 * The page's theorem, as the command that makes Lean state it: the module's `pair.source` is
 * refined by its `pair.target`, or is not. The user never writes the statement.
 */
export function theoremHeader(ir: string, pair: Pair, mode: Mode) {
  return `llvm_web_goal ${mode} ${leanString(ir)}\n  ${leanString(pair.source)} ${leanString(pair.target)}`
}

/** As `theoremHeader`, about the definitions `src` and `tgt` (and `pre`, `env`) of `definitions`. */
export function definitionsHeader(definitions: string, mode: Mode) {
  return `${definitions}\n\nllvm_web_goal ${mode}`
}

/** The line (from 0) of the proof file where the definitions of `definitionsHeader` start. */
export const definitionsStart = imports.split('\n').length

/** The script is not indented in the checked file: its columns are the editor's. */
export const scriptIndent = 0

/**
 * The checked file. The user's Lean text (lemmas, and `llvm_theorem := …`) is written into it
 * as it is, so that Lean's positions in it are positions in the editor (see `scriptStart`).
 */
export function proofFile(header: string, script: string, llvmSyntax = true) {
  return `${llvmSyntax ? importsWithSyntax : imports}
${header}
${script}

#llvm_web_certify
`
}

/** The line (from 0) of the proof file where the script starts. */
export function scriptStart(header: string) {
  return `${imports}\n${header}\n`.split('\n').length - 1
}

/** The line (from 0) of the proof file with `#llvm_web_certify`. */
export function certifyLine(header: string, script: string) {
  return scriptStart(header) + script.split('\n').length + 1
}

/** The proof file position of a script position (lines and columns from 1, as in the editor). */
export function filePosition(header: string, script: string, line: number, column: number): Position {
  return { line: scriptStart(header) + line - 1, character: column - 1 }
}

/** The script position (from 1) of a proof file position, or `null` outside the script. */
export function editorPosition(header: string, script: string, position: Position) {
  const line = position.line - scriptStart(header) + 1
  if (line < 1 || line > script.split('\n').length) return null
  return { line, column: Math.max(position.character - scriptIndent, 0) + 1 }
}

/** Text for the script from text Lean wrote for the proof file, where the script is indented. */
export function scriptText(text: string) {
  return text.split('\n').map((line, index) => index && line.startsWith(' '.repeat(scriptIndent)) ? line.slice(scriptIndent) : line).join('\n')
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

/**
 * A representative proof, checked while the page is idle. It makes Lean generate the equation
 * lemmas the LLVM tactics unfold, which the server keeps, so the user's first check is as fast
 * as later ones.
 */
export const warmup = {
  /** Only the imports, which every checked file starts with. */
  imports,
  /** With the imports the page's files will have, so that Lean loads them once. */
  proof: (llvmSyntax = true) => proofFile(
    theoremHeader(examples.addZero.ir, { source: '@src', target: '@tgt' }, 'prove'),
    defaultProof('prove'), llvmSyntax,
  ),
}

/** What `#llvm_web_certify` reported, if `text` is its certificate. */
export function certificate(text: string): { compiler: boolean; pre: boolean | null } | undefined {
  const match = /^LLVM_WEB_CERTIFIED( compiler)? (\{.*\})$/.exec(text)
  if (!match) return undefined
  return { compiler: !!match[1], pre: (JSON.parse(match[2]) as { pre: boolean | null }).pre }
}

/** The statement `llvm_web_goal` reported, if `text` is its report. */
export function goalStatement(text: string) {
  const prefix = 'LLVM_WEB_GOAL '
  return text.startsWith(prefix) ? (JSON.parse(text.slice(prefix.length)) as { statement: string }).statement : undefined
}

/** A part of the checked file that an editor shows: where it starts (line from 0), and its text. */
export interface Region {
  start: number
  text: string
}

/** The user's Lean text after the theorem: lemmas and the proof. */
export const proofRegion = (header: string, script: string): Region => ({ start: scriptStart(header), text: script })

/** The user's definitions, in the Definitions mode (see `definitionsHeader`). */
export const definitionsRegion = (definitions: string): Region => ({ start: definitionsStart, text: definitions })

/** The file position of a region's position (lines and columns from 1, as in the editor). */
export function toFile(region: Region, line: number, column: number): Position {
  return { line: region.start + line - 1, character: column - 1 }
}

/** The region's position (from 1) of a file position, or `null` outside the region. */
export function toEditor(region: Region, position: Position) {
  const line = position.line - region.start + 1
  if (line < 1 || line > region.text.split('\n').length) return null
  return { line, column: position.character + 1 }
}

/** Where a message of the file is in the region, from 1 as in the editor, if it is there. */
export function regionRange(message: LeanMessage, region: Region) {
  if (!message.pos) return undefined
  const lines = region.text.split('\n')
  const line = message.pos.line - 1 - region.start
  if (line < 0 || line >= lines.length) return undefined
  const end = message.endPos && message.endPos.line - 1 - region.start < lines.length ? message.endPos : undefined
  return {
    line: line + 1, column: message.pos.column + 1,
    endLine: end ? end.line - region.start : line + 1,
    endColumn: end ? end.column + 1 : lines[line].length + 1,
  }
}

/** The text of the function `selector` names in a module: from its `define` to its `}`. */
function functionText(ir: string, selector: string) {
  const lines = ir.split('\n')
  const start = lines.findIndex((line) => line.startsWith('define ') && line.includes(`${selector}(`))
  const end = lines.findIndex((line, index) => index >= start && line.trimEnd() === '}')
  return start < 0 || end < 0 ? undefined : lines.slice(start, end + 1)
}

/** The definitions the Definitions mode starts with, when the IR does not give them. */
const definitionsTemplate = `-- The functions to compare. \`i$(w)\` is an integer type of any width \`w\`.
open scoped LeanNanoLlvm.AST.Syntax in
def src (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f(i$(w) %x) {
  entry:
    %r = add i$(w) %x, 0
    ret i$(w) %r
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def tgt (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f(i$(w) %x) {
  entry:
    ret i$(w) %x
  }
]

-- What the rewrite assumes (optional).
def pre (w : Nat) : Prop := 1 ≤ w
`

/**
 * Definitions (`src`, `tgt`, and `env` for what else the module has) that state what the IR
 * mode states about `pair`. They are a start: add parameters, such as a width, by hand.
 */
export function definitionsFromIr(ir: string, pair: Pair) {
  const source = functionText(ir, pair.source)
  const target = functionText(ir, pair.target)
  if (!pair.source || !pair.target || !source || !target) return definitionsTemplate
  // Both are compared under one name, as functions are. The embedded syntax wants a label on
  // the first block, which LLVM's text may leave out.
  const labelled = (lines: string[]) => /^\s*[\w.$-]+:\s*(;.*)?$/.test(lines.slice(1).find((line) => line.trim()) ?? '')
    ? lines : [lines[0], 'entry:', ...lines.slice(1)]
  const definition = (name: string, selector: string, lines: string[]) => `open scoped LeanNanoLlvm.AST.Syntax in
def ${name} : AST.Definition := [llvm-definition|
${labelled(lines).map((line, index) => '  ' + (index ? line : line.replace(`${selector}(`, '@f('))).join('\n')}
]
`
  const others = ir.split('\n').filter((line) => !source.includes(line) && !target.includes(line) && line.trim() && !line.trim().startsWith(';'))
  const env = others.length
    ? `\n-- What else the module has: its globals, declarations and other functions.\ndef env : RefinementEnv := ll_env% ${leanString(ir)} ${leanString(bareName(pair.source))}\n`
    : ''
  return `${definition('src', pair.source, source)}\n${definition('tgt', pair.target, target)}${env}`
}

/** The arguments of the counterexample `llvm_disprove` reported, if `text` is its report. */
export function counterexample(text: string) {
  const prefix = 'LLVM_WEB_COUNTEREXAMPLE '
  return text.startsWith(prefix) ? (JSON.parse(text.slice(prefix.length)) as { args: [name: string, value: string][] }).args : undefined
}
