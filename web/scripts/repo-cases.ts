// The repository's own refinement tests (Tests/**/*.lean), as inputs of the playground. A test
// is a theorem or an example whose statement is a refinement, or the negation of one:
// - `ll_refines% "<module>"`, with or without chosen functions, is the page's LLVM IR input;
// - `[llvm-definition| … ] ⊒ [llvm-definition| … ]` between two fixed functions is that too;
// - any other `A ⊒ B` or `A ⊒⟨env⟩ B`, with parameters such as a bit width and with
//   hypotheses, is the page's Definitions input: `src`, `tgt`, `env` and `pre`.
// What a test uses of the test files (definitions and lemmas) comes with it: the definitions go
// with the input, the lemmas before the proof.
// The cases are candidates: test/repo-cases.test.ts checks with Lean that each one is certified.
import { readdirSync, readFileSync } from 'node:fs'
import { join, relative } from 'node:path'
import { fileURLToPath } from 'node:url'
import { tacticProof, type Mode, type Pair } from '../src/proof.ts'

export interface RepoCase {
  /** `Tests/Rewrites/Disprove.lean:12 disprove_wrong_add_i32`. */
  name: string
  mode: Mode
  /** What the left panel holds: an LLVM module (`text`, `pair`), or Lean definitions (`text`). */
  input: 'ir' | 'definitions'
  text: string
  pair: Pair
  /** The right panel: lemmas, and `llvm_theorem := …`. */
  proof: string
}

export interface Skipped {
  name: string
  reason: string
}

const repo = fileURLToPath(new URL('../..', import.meta.url))

function leanFiles(dir: string): string[] {
  return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const path = join(dir, entry.name)
    return entry.isDirectory() ? leanFiles(path) : entry.name.endsWith('.lean') ? [path] : []
  }).sort()
}

/** The value of a Lean string literal, quotes included. */
function leanStringValue(literal: string) {
  return literal.slice(1, -1).replace(/\\(\r?\n\s*|x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)/g, (_, escape: string) => {
    if (escape === 'n') return '\n'
    if (escape === 't') return '\t'
    if (escape === 'r') return '\r'
    if (escape[0] === 'x') return String.fromCharCode(parseInt(escape.slice(1), 16))
    if (escape[0] === 'u') return String.fromCodePoint(parseInt(escape.slice(2, -1), 16))
    // A backslash before a line break skips the break and the next line's indentation.
    if (/^\r?\n/.test(escape)) return ''
    return escape
  })
}

const string = String.raw`"(?:[^"\\]|\\[\s\S])*"`

/** A definition of the Lean syntax as IR text, named `name`. */
function definitionText(definition: string, name: string) {
  const own = /define[^@]*@([\w.$-]+|"[^"]*")/.exec(definition)?.[1]
  if (!own) return null
  const lines = definition.replace(/^\s*\n/, '').trimEnd().split('\n')
  const indent = Math.min(...lines.filter((line) => line.trim()).map((line) => /^ */.exec(line)![0].length))
  return lines.map((line) => line.slice(indent)).join('\n').split('@' + own).join('@' + name) + '\n'
}

function dedent(script: string) {
  const lines = script.replace(/^[ \t]*\n/, '').trimEnd().split('\n')
  const rest = lines.filter((line, index) => line.trim() && (index > 0 || /^\s/.test(line)))
  const indent = rest.length ? Math.min(...rest.map((line) => /^ */.exec(line)![0].length)) : 0
  return lines.map((line) => line.startsWith(' '.repeat(indent)) ? line.slice(indent) : line.trimStart()).join('\n')
}

/** A declaration of a test file, with the lines that belong to it. */
interface Item {
  file: string
  /** The line (from 0) of its keyword. */
  line: number
  kind: string
  name: string
  /** Its text, with what is written before it for it: attributes, `open … in`, `set_option … in`. */
  text: string
  /** Only the declaration, from its keyword. */
  block: string
}

const keyword = /^((?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe)\s+)*)(theorem|lemma|def|abbrev|instance|structure|inductive|example)\b[ \t]*([^\s:(\[{]*)/
// A line at the left margin that goes on with the declaration before it.
const goesOn = /^(?:[\])}|]|where\b|termination_by\b|decreasing_by\b|deriving\b)/

function items(file: string, lines: string[]): Item[] {
  const found: Item[] = []
  for (let line = 0; line < lines.length; line++) {
    const match = keyword.exec(lines[line])
    if (!match) continue
    let end = line + 1
    while (end < lines.length && (!/^\S/.test(lines[end]) || goesOn.test(lines[end]))) end++
    let start = line
    while (start > 0 && /^(?:@\[.*\]|open .* in|set_option .* in|omit .* in)\s*$/.test(lines[start - 1])) start--
    const text = (from: number) => lines.slice(from, end).join('\n').trimEnd()
    // What `private` hides is the file's own; the page's file is one file.
    found.push({ file, line, kind: match[2], name: match[3], text: text(start).replace(/^private /m, ''), block: text(line) })
  }
  return found
}

/** The index of `symbol` in `text` outside brackets and strings, or -1. */
function topLevel(text: string, symbol: string) {
  let depth = 0
  for (let i = 0; i < text.length; i++) {
    const c = text[i]
    if (c === '"') { for (i++; i < text.length && text[i] !== '"'; i++) if (text[i] === '\\') i++ } else if ('([{⟨'.includes(c)) depth++
    else if (')]}⟩'.includes(c)) depth--
    else if (depth === 0 && text.startsWith(symbol, i)) return i
  }
  return -1
}

/** The index of the bracket that closes the one `text` starts with, or -1. */
function closing(text: string) {
  let depth = 0
  for (let i = 0; i < text.length; i++) {
    const c = text[i]
    if (c === '"') { for (i++; i < text.length && text[i] !== '"'; i++) if (text[i] === '\\') i++ } else if ('([{⟨'.includes(c)) depth++
    else if (')]}⟩'.includes(c) && --depth === 0) return i
  }
  return -1
}

/** The binders of a theorem: `(w : Nat) {x y : BitVec w} (h : 8 ≤ w)`, one for each name. */
function binders(text: string) {
  const found: { name: string; type: string }[] = []
  let rest = text.trim()
  while (rest) {
    const close = { '(': ')', '{': '}' }[rest[0]]
    if (!close) return null
    let depth = 0
    let end = 0
    for (; end < rest.length; end++) {
      if ('([{⟨'.includes(rest[end])) depth++
      else if (')]}⟩'.includes(rest[end]) && --depth === 0) break
    }
    const colon = topLevel(rest.slice(1, end), ':')
    if (end >= rest.length || colon < 0) return null
    const type = rest.slice(colon + 2, end).trim()
    for (const name of rest.slice(1, colon + 1).trim().split(/\s+/)) found.push({ name, type })
    rest = rest.slice(end + 1).trim()
  }
  return found
}

const isHypothesis = ({ name, type }: { name: string; type: string }) =>
  /^h/i.test(name) || topLevel(type, '=') >= 0 || /[≤<≥>≠∧∨¬⊒]/.test(type)

export function repoCases() {
  const cases: RepoCase[] = []
  const skipped: Skipped[] = []
  const files = leanFiles(join(repo, 'Tests')).map((path) => ({ path, lines: readFileSync(path, 'utf8').split('\n') }))
  const all = files.flatMap(({ path, lines }) => items(path, lines))
  const byName = new Map<string, Item[]>()
  for (const item of all) {
    if (!item.name) continue
    // Also by its last part: a test in the namespace writes that.
    for (const name of new Set([item.name, item.name.split('.').at(-1)!])) byName.set(name, [...(byName.get(name) ?? []), item])
  }
  /** What `text` uses of the test files, and what those use, in the files' order. */
  const uses = (text: string, from: Item) => {
    const used = new Set<Item>()
    // One declaration for a name: the one the test itself sees.
    const chosen = new Map<string, Item | undefined>()
    const visit = (text: string, at: Item) => {
      for (const word of text.match(/[\w.'!?]+/g) ?? []) {
        const named = byName.get(word)
        if (!named) continue
        const key = word.split('.').at(-1)!
        // The one of its own file before it, otherwise any.
        if (!chosen.has(key)) chosen.set(key, named.findLast((item) => item.file === at.file && item.line < at.line) ?? named.find((item) => item.file !== at.file))
        const item = chosen.get(key)
        if (!item || item === from || used.has(item)) continue
        used.add(item)
        visit(item.block, item)
      }
    }
    visit(text, from)
    return [...used].sort((a, b) => all.indexOf(a) - all.indexOf(b))
  }

  for (const { path, lines } of files) {
    for (const item of items(path, lines)) {
      if (item.kind !== 'theorem' && item.kind !== 'example' && item.kind !== 'lemma') continue
      const head = /^(?:private )?(?:theorem|example|lemma)[ \t]*([^\s:(\[{]*)([\s\S]*)$/.exec(item.block)!
      const colon = topLevel(head[2], ':')
      if (colon < 0 || !/⊒|ll_refines%/.test(item.block)) continue
      const name = `${relative(repo, path)}:${item.line + 1}${head[1] ? ' ' + head[1] : ''}`
      const skip = (reason: string) => { skipped.push({ name, reason }) }
      const body = head[2].slice(colon + 1)
      const assign = topLevel(body, ':=')
      if (assign < 0) { skip('not a proof by `:=`'); continue }
      let statement = body.slice(0, assign).trim()
      // Only a refinement, or the negation of one, is what the page states.
      const mode: Mode = statement.startsWith('¬') ? 'disprove' : 'prove'
      if (mode === 'disprove') statement = statement.slice(1).trim()
      while (statement.startsWith('(') && closing(statement) === statement.length - 1) statement = statement.slice(1, -1).trim()
      const term = body.slice(assign + 2)
      const tactic = /^\s*by\b([\s\S]*)$/.exec(term)
      let proof = tactic ? tacticProof(dedent(tactic[1])) : `llvm_theorem :=\n  ${dedent(term).split('\n').join('\n  ')}`
      const option = /^set_option (\S+ \S+) in\s*$/m.exec(item.text.slice(0, item.text.length - item.block.length))
      if (option) proof = `set_option ${option[1]} in\n${proof}`
      const parameters = binders(head[2].slice(0, colon))
      if (!parameters) { skip('parameters the page does not read'); continue }
      const used = uses(item.block, item)
      const declared = (kinds: (kind: string) => boolean) => used.filter(({ kind }) => kinds(kind)).map(({ text }) => text + '\n\n').join('')
      const isLemma = (kind: string) => kind === 'theorem' || kind === 'lemma'
      // The namespaces of the library that the file is in, or opens.
      const context = [...new Set(lines.slice(0, item.line).flatMap((line) => {
        const opened = /^(?:namespace|open)\s+([^\n]*?)\s*$/.exec(line)
        if (!opened || / in$/.test(line)) return []
        const names = opened[1].split(/\s+/).map((name) => name.split('.').slice(0, name.split('.').indexOf('Tests') >>> 0).join('.'))
        return names.filter((name) => name && !/^(Tests|scoped|hiding|renaming)$/.test(name)).map((name) => `open ${name}`)
      }))].join('\n')
      const lemmas = declared(isLemma)

      const text = new RegExp(`^ll_refines%\\s*(${string})(?:\\s*(${string})\\s*(${string}))?$`).exec(statement)
      const quoted = /^\[llvm-definition\|([\s\S]*?)\]\s*⊒\s*\[llvm-definition\|([\s\S]*?)\]$/.exec(statement)
      const source = quoted && definitionText(quoted[1], 'src')
      const target = quoted && definitionText(quoted[2], 'tgt')
      if (!parameters.length && (text || (source && target))) {
        // The IR input has no place for definitions: they go before the lemmas.
        const before = used.length ? `${context}\n\n${used.map(({ text }) => text + '\n\n').join('')}` : ''
        cases.push({
          name, mode, input: 'ir', proof: before + proof,
          text: text ? leanStringValue(text[1]) : `${source}\n${target}`,
          pair: text?.[2] ? { source: leanStringValue(text[2]), target: leanStringValue(text[3]) } : { source: '@src', target: '@tgt' },
        })
        continue
      }
      const refines = topLevel(statement, '⊒')
      if (refines < 0) { skip('not a refinement of two functions'); continue }
      const after = statement.slice(refines + 1)
      if (after.startsWith('[')) { skip('a refinement under a configuration (⊒[cfg])'); continue }
      const env = after.startsWith('⟨') ? after.slice(1, closing(after)) : ''
      const sides = [statement.slice(0, refines).trim(), after.slice(env ? env.length + 2 : 0).trim()]
      const hypotheses = parameters.filter(isHypothesis)
      if (hypotheses.length > 1) { skip('more than one hypothesis'); continue }
      const data = parameters.filter((parameter) => !isHypothesis(parameter)).map(({ name, type }) => ` (${name} : ${type})`).join('')
      const define = (name: string, type: string, value: string) =>
        `${value.includes('[llvm-') ? 'open scoped LeanNanoLlvm.AST.Syntax in\n' : ''}def ${name}${data} : ${type} :=\n  ${value.split('\n').join('\n  ')}\n`
      // The proof names its hypothesis as the test does; the page calls it `h`.
      const [hypothesis] = hypotheses
      if (hypothesis && hypothesis.name !== 'h' && tactic) proof = proof.replace('llvm_theorem := by\n', `llvm_theorem := by\n  have ${hypothesis.name} := h\n`)
      cases.push({
        name, mode, input: 'definitions', pair: { source: '', target: '' }, proof: lemmas + proof,
        text: [
          context, declared((kind) => !isLemma(kind)).trimEnd(),
          define('src', 'AST.Definition', sides[0]) + '\n' + define('tgt', 'AST.Definition', sides[1]) +
          (env ? '\n' + define('env', 'RefinementEnv', env) : '') + (hypothesis ? '\n' + define('pre', 'Prop', hypothesis.type) : ''),
        ].filter(Boolean).join('\n\n'),
      })
    }
  }
  return { cases, skipped }
}
