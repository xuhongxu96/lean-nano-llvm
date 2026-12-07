import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { availableParallelism, tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import test from 'node:test'
import { definitionsHeader, leanMessages, proofFile, theoremHeader } from '../src/proof.ts'
import { repoCases } from '../scripts/repo-cases.ts'

const repo = fileURLToPath(new URL('../..', import.meta.url))

/** Check a file with native Lean; resolves to what it printed. */
function lean(file: string) {
  return new Promise<string>((resolve, reject) => {
    const child = spawn('lake', ['env', 'lean', '--json', file], { cwd: repo })
    let output = ''
    child.stdout.on('data', (data: Buffer) => { output += data })
    child.stderr.on('data', (data: Buffer) => { output += data })
    const timer = setTimeout(() => child.kill('SIGKILL'), 300_000)
    child.on('error', reject)
    child.on('close', () => { clearTimeout(timer); resolve(output) })
  })
}

// The repository's refinement tests, as the page states them: the file the page generates for
// each one must be certified. This keeps the page's form of a theorem as strong as the tests'.
// (test/repo-cases.spec.ts runs the same cases in the browser.)
test('the page\'s proof file certifies the repository\'s refinement tests', async () => {
  const { cases, skipped } = repoCases()
  // The count guards the reader of the test files: a change there must not quietly drop cases.
  assert.ok(cases.length >= 170, `only ${cases.length} cases, and ${skipped.length} skipped`)
  const dir = mkdtempSync(join(tmpdir(), 'nano-llvm-web-cases-'))
  const failed: string[] = []
  let next = 0
  try {
    await Promise.all(Array.from({ length: Math.min(availableParallelism(), 32) }, async () => {
      for (let index = next++; index < cases.length; index = next++) {
        const { name, mode, input, text: left, pair, proof } = cases[index]
        const file = join(dir, `case${index}.lean`)
        writeFileSync(file, proofFile(input === 'ir' ? theoremHeader(left, pair, mode) : definitionsHeader(left, mode), proof))
        const messages = leanMessages((await lean(file)).split('\n'))
        const certified = messages.some(({ text }) => /^LLVM_WEB_CERTIFIED( compiler)? \{/.test(text)) && !messages.some(({ error }) => error)
        if (!certified) failed.push(`${name}: ${(messages.find(({ error }) => error)?.text ?? 'not certified').slice(0, 300)}`)
      }
    }))
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
  assert.deepEqual(failed, [])
})
