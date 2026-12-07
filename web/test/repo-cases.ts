// The repository's own refinement tests (Tests/**/*.lean), as inputs of the playground: an IR
// module, the mode, and the tactic script. Only the tests that the page can state are taken:
// - `ll_refines% "<module>"`, with or without chosen functions, which is the page's own form;
// - `[llvm-definition| … ] ⊒ [llvm-definition| … ]` between two fixed functions.
// A test about every bit width (`i$(w)`), or about definitions built in Lean, has no IR text.
// A proof that uses a lemma or a definition of the test files cannot be written in the page.
import { readdirSync, readFileSync } from 'node:fs'
import { join, relative } from 'node:path'
import { fileURLToPath } from 'node:url'
import type { Mode, Pair } from '../src/proof.ts'

export interface RepoCase {
  /** `Tests/Rewrites/Disprove.lean:12 disprove_wrong_add_i32`. */
  name: string
  mode: Mode
  ir: string
  pair: Pair
  script: string
}

export interface Skipped {
  name: string
  reason: 'every bit width' | 'not IR text' | 'not a tactic proof' | 'uses a helper of the tests'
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

export function repoCases() {
  const cases: RepoCase[] = []
  const skipped: Skipped[] = []
  const files = leanFiles(join(repo, 'Tests')).map((path) => ({ path, lines: readFileSync(path, 'utf8').split('\n') }))
  // What the test files declare: the page's library does not have these.
  const helpers = new Set(files.flatMap(({ lines }) => lines.flatMap((line) =>
    /^(?:private )?(?:theorem|lemma|def|abbrev)\s+([\w.']+)/.exec(line)?.[1] ?? [])))
  const usesHelper = (script: string) => (script.match(/[\w.']+/g) ?? []).some((word) => helpers.has(word))
  for (const { path, lines } of files) {
    for (let start = 0; start < lines.length; start++) {
      if (!/^(private )?(theorem|example)\b/.test(lines[start])) continue
      // The declaration ends where the next line starts at the left margin.
      let end = start + 1
      while (end < lines.length && !/^\S/.test(lines[end])) end++
      const block = lines.slice(start, end).join('\n')
      const head = /^(?:private )?(?:theorem|example)[ \t]*([^\s:(\[{]*)([^:]*?):([\s\S]*)$/.exec(block)
      if (!head || !/⊒|ll_refines%/.test(block)) continue
      const name = `${relative(repo, path)}:${start + 1}${head[1] ? ' ' + head[1] : ''}`
      const proof = /^([\s\S]*?):=\s*by\b([\s\S]*)$/.exec(head[3])
      if (!proof) { skipped.push({ name, reason: 'not a tactic proof' }); continue }
      if (head[2].trim() || proof[1].includes('$(')) { skipped.push({ name, reason: 'every bit width' }); continue }
      let statement = proof[1].trim()
      const mode: Mode = statement.startsWith('¬') ? 'disprove' : 'prove'
      if (mode === 'disprove') statement = statement.slice(1).trim()
      if (statement.startsWith('(') && statement.endsWith(')')) statement = statement.slice(1, -1).trim()
      let script = dedent(proof[2])
      // The page has no place for an option before the theorem; a script can set it for itself.
      const option = /^set_option (\S+ \S+) in\s*$/.exec(lines[start - 1] ?? '')
      if (option) script = `set_option ${option[1]} in\n· ${script.split('\n').join('\n  ')}`
      if (usesHelper(script)) { skipped.push({ name, reason: 'uses a helper of the tests' }); continue }
      const text = new RegExp(`^ll_refines%\\s*(${string})(?:\\s*(${string})\\s*(${string}))?$`).exec(statement)
      const quoted = /^\[llvm-definition\|([\s\S]*?)\]\s*⊒\s*\[llvm-definition\|([\s\S]*?)\]$/.exec(statement)
      if (text) {
        cases.push({
          name, mode, script, ir: leanStringValue(text[1]),
          pair: { source: text[2] ? leanStringValue(text[2]) : '@src', target: text[3] ? leanStringValue(text[3]) : '@tgt' },
        })
      } else if (quoted) {
        const source = definitionText(quoted[1], 'src')
        const target = definitionText(quoted[2], 'tgt')
        if (!source || !target) { skipped.push({ name, reason: 'not IR text' }); continue }
        cases.push({ name, mode, script, ir: `${source}\n${target}`, pair: { source: '@src', target: '@tgt' } })
      } else {
        skipped.push({ name, reason: 'not IR text' })
      }
    }
  }
  return { cases, skipped }
}
