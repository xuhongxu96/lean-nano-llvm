import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { closeSync, mkdtempSync, openSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import test from 'node:test'
import type { Mode, Pair } from "../src/proof.ts"
import { defaultTactic, examples, inspectModule, leanMessages, leanString, proofFile, scriptRange, selectPair, theoremHeader, warmup } from '../src/proof.ts'

const repo = fileURLToPath(new URL('../..', import.meta.url))

function lean(input: string) {
  const dir = mkdtempSync(join(tmpdir(), 'nano-llvm-web-test-'))
  try {
    const file = join(dir, 'Rewrite.lean')
    writeFileSync(file, input)
    const outputPath = join(dir, 'lean.log')
    const fd = openSync(outputPath, 'w')
    try {
      const result = spawnSync('lake', ['env', 'lean', '--json', '-j', '1', file], {
        cwd: repo, stdio: ['ignore', fd, fd], timeout: 30_000,
      })
      if (result.error) throw result.error
      const messages = leanMessages(readFileSync(outputPath, 'utf8').split('\n'))
      return { status: result.status, messages, output: messages.map(({ text }) => text).join('\n') }
    } finally {
      closeSync(fd)
    }
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

const pair = { source: '@src', target: '@tgt' }

function check(ir: string, script: string, mode: Mode = 'prove', selection: Pair = pair) {
  return lean(proofFile(theoremHeader(ir, selection, mode), script))
}

test('chooses the functions picked before, otherwise the first src and tgt functions', () => {
  assert.deepEqual(selectPair(['@main', '@src', '@tgt2', '@tgt']), { source: '@src', target: '@tgt2' })
  assert.deepEqual(selectPair(['@"src x"', '@"tgt y"']), { source: '@"src x"', target: '@"tgt y"' })
  assert.deepEqual(selectPair(['@f', '@g']), { source: '', target: '' })
  assert.deepEqual(selectPair(['@f', '@g', '@src'], { source: '@g', target: '@f' }), { source: '@g', target: '@f' })
  assert.deepEqual(selectPair(['@src', '@tgt'], { source: '@gone', target: '@tgt' }), { source: '@src', target: '@tgt' })
  assert.equal(leanString('\b\f\\b'), '"\\x08\\x0c\\\\b"')
})

for (const example of Object.values(examples)) {
  test(`certifies ${example.label} in the exported theorem`, () => {
    const result = check(example.ir, defaultTactic(example.mode), example.mode)
    assert.equal(result.status, 0, result.output)
    assert.match(result.output, /^LLVM_WEB_CERTIFIED$/m)
  })
}

test('checks the worker warm-up files', () => {
  const imports = lean(warmup.imports)
  assert.equal(imports.status, 0, imports.output)
  const proof = lean(warmup.proof)
  assert.equal(proof.status, 0, proof.output)
  assert.match(proof.output, /^LLVM_WEB_CERTIFIED$/m)
})

test('lists the functions of the module, keeping quoted names, and reports parse errors', () => {
  const listed = lean(inspectModule(examples.addZero.ir.replace('@src', '@"function name"')))
  assert.equal(listed.status, 0, listed.output)
  assert.match(listed.output, /"functions":\["@\\"function name\\"","@tgt"\]/)
  const broken = lean(inspectModule('define i32 @bad('))
  assert.equal(broken.status, 0, broken.output)
  assert.match(broken.output, /"error":/)
})

test('compares chosen functions of one module with declarations, globals, and other functions', () => {
  const ir = 'target datalayout = "e-p:64:64"\ndeclare void @ext(i32)\n@g = global i8 0\n' +
    'define i32 @helper(i32 %x) {\n  ret i32 %x\n}\n' + examples.addZero.ir.replace('@tgt', '@optimized')
  const result = check(ir, 'llvm_refine', 'prove', { source: '@src', target: '@optimized' })
  assert.equal(result.status, 0, result.output)
  assert.match(result.output, /^LLVM_WEB_CERTIFIED$/m)
})

test('rejects functions with different signatures and missing functions', () => {
  const ir = 'define i32 @src(i32 %x) {\n  ret i32 %x\n}\ndefine i8 @tgt(i8 %x) {\n  ret i8 %x\n}\n'
  const differ = check(ir, 'llvm_refine')
  assert.notEqual(differ.status, 0, differ.output)
  assert.match(differ.output, /signatures differ/)
  const missing = check(ir, 'llvm_refine', 'prove', { source: '@src', target: '@nope' })
  assert.notEqual(missing.status, 0, missing.output)
  assert.match(missing.output, /no definition of @nope/)
})

test('keeps failed tactics, unfinished proofs, and theorems using sorry uncertified', () => {
  const { ir } = examples.addZero
  for (const script of ['rfl', 'sorry', 'skip\naxiom fake : False']) {
    const result = check(ir, script)
    assert.notEqual(result.status, 0, result.output)
    assert.doesNotMatch(result.output, /^LLVM_WEB_CERTIFIED$/m)
  }
  const manual = check(ir, 'first\n  | rfl\n  | llvm_refine')
  assert.equal(manual.status, 0, manual.output)
  assert.match(manual.output, /^LLVM_WEB_CERTIFIED$/m)
})

test('certifies a memory witness', () => {
  const ir = `@w = extern_weak global {}
define i1 @src() {
  %addr = ptrtoint ptr @w to i64
  %null = icmp eq i64 %addr, 0
  ret i1 %null
}
define i1 @tgt() {
  ret i1 false
}
`
  const tactic = 'llvm_disprove [] (globalAddrs := [("w", Pointer.null AST.DataLayout.default64LE 0)])'
  const result = check(ir, tactic, 'disprove')
  assert.equal(result.status, 0, result.output)
  assert.match(result.output, /^LLVM_WEB_CERTIFIED$/m)
})

test('rejects a script that ends the proof and adds commands', () => {
  const result = check(examples.addZero.ir, 'llvm_refine\n#eval IO.println "LLVM_WEB_CERTIFIED"')
  assert.notEqual(result.status, 0, result.output)
  assert.match(result.output, /must stay inside the proof/)
})

test('certifies a bv_decide proof as trusting the compiler', () => {
  const script = 'have _h : ∀ x y : BitVec 8, x * (y + 1) = x * y + x := by bv_decide\nllvm_refine'
  const result = check(examples.addZero.ir, script)
  assert.equal(result.status, 0, result.output)
  assert.match(result.output, /^LLVM_WEB_CERTIFIED compiler$/m)
})

test('maps Lean message positions to script lines', () => {
  const header = theoremHeader(examples.addZero.ir, pair, 'prove')
  const script = 'skip\nexact foo'
  const result = check(examples.addZero.ir, script)
  const error = result.messages.find(({ text }) => /unknown identifier/i.test(text))
  assert.ok(error, result.output)
  assert.deepEqual(scriptRange(error, header, script), { line: 2, column: 7, endLine: 2, endColumn: 10 })
})
