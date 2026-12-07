import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { closeSync, mkdtempSync, openSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import test from 'node:test'
import type { Mode, Pair } from "../src/proof.ts"
import { definitionsFromIr, certificate, certifyLine, defaultProof, definitionsHeader, defaultTactic, examples, goalStatement, tacticProof, tacticScript, inspectModule, leanMessages, leanString, proofFile, scriptRange, selectPair, theoremHeader, warmup } from '../src/proof.ts'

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

/** Check a proof (lemmas and `llvm_theorem := …`) of the module's theorem. */
function checkProof(ir: string, proof: string, mode: Mode = 'prove', selection: Pair = pair) {
  return lean(proofFile(theoremHeader(ir, selection, mode), proof))
}

/** Check a tactic script as the proof of the module's theorem. */
function check(ir: string, script: string, mode: Mode = 'prove', selection: Pair = pair) {
  return checkProof(ir, tacticProof(script), mode, selection)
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
    assert.match(result.output, /^LLVM_WEB_CERTIFIED \{/m)
  })
}

test('checks the worker warm-up files', () => {
  const imports = lean(warmup.imports)
  assert.equal(imports.status, 0, imports.output)
  const proof = lean(warmup.proof())
  assert.equal(proof.status, 0, proof.output)
  assert.match(proof.output, /^LLVM_WEB_CERTIFIED \{/m)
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
  assert.match(result.output, /^LLVM_WEB_CERTIFIED \{/m)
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
  const proofs = ['rfl', 'sorry'].map(tacticProof).concat([
    // an axiom of the user's
    'axiom fake : False\nllvm_theorem := fake.elim',
    // a theorem of the user's with the page's name, and another statement
    'theorem rewrite : True := trivial',
    // no proof at all
    'theorem helper : True := trivial',
  ])
  for (const proof of proofs) {
    const result = checkProof(ir, proof)
    assert.notEqual(result.status, 0, result.output)
    assert.doesNotMatch(result.output, /^LLVM_WEB_CERTIFIED/m)
  }
  // A second goal is an error, and the page certifies nothing with errors.
  const second = checkProof(ir, 'llvm_web_goal prove\n' + defaultProof('prove'))
  assert.notEqual(second.status, 0, second.output)
  assert.match(second.output, /The page states the theorem, once/)
  const manual = check(ir, 'first\n  | rfl\n  | llvm_refine')
  assert.equal(manual.status, 0, manual.output)
  assert.match(manual.output, /^LLVM_WEB_CERTIFIED \{/m)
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
  assert.match(result.output, /^LLVM_WEB_CERTIFIED \{/m)
})

test('certifies proofs with lemmas, term proofs, and commands after the proof', () => {
  const { ir } = examples.addZero
  const header = theoremHeader(ir, pair, 'prove')
  for (const proof of [
    'theorem helper : 1 + 1 = 2 := rfl\n\n' + defaultProof('prove'),
    'theorem all : llvm_web_statement% := by llvm_refine\n\nllvm_theorem := all',
    defaultProof('prove') + '\n\n#check rewrite',
  ]) {
    const result = lean(proofFile(header, proof))
    assert.equal(result.status, 0, result.output)
    // The page reads the certificate at the line of `#llvm_web_certify`, not anywhere.
    const line = certifyLine(header, proof) + 1
    assert.deepEqual(result.messages.flatMap(({ text, pos }) => pos?.line === line ? certificate(text) ?? [] : []), [{ compiler: false, pre: true }])
  }
  assert.equal(tacticScript(tacticProof('a\n\n  b')), 'a\n\n  b')
  assert.equal(tacticScript('theorem x : True := trivial\n' + defaultProof('prove')), undefined)
})

test('states the theorem about definitions with parameters and a precondition', () => {
  const definition = (name: string, body: string) => `open scoped LeanNanoLlvm.AST.Syntax in
def ${name} (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f(i$(w) %x) {
  entry:
${body}
  }
]`
  const src = definition('src', '    %r = add i$(w) %x, 0\n    ret i$(w) %r')
  const tgt = definition('tgt', '    ret i$(w) %x')
  const proof = 'llvm_theorem := by\n  unfold src tgt\n  llvm_refine'
  const check = (definitions: string, mode: Mode = 'prove') => lean(proofFile(definitionsHeader(definitions, mode), proof))
  const statement = (output: { messages: { text: string }[] }) => output.messages.flatMap(({ text }) => goalStatement(text) ?? [])[0]
  const certificates = (output: { messages: { text: string }[] }) => output.messages.flatMap(({ text }) => certificate(text) ?? [])

  const plain = check(`${src}\n${tgt}`)
  assert.equal(plain.status, 0, plain.output)
  assert.equal(statement(plain), '∀ (w : Nat), src w ⊒ tgt w')
  assert.deepEqual(certificates(plain), [{ compiler: false, pre: true }])

  const assumed = check(`${src}\n${tgt}\ndef pre (w : Nat) : Prop := 8 ≤ w`)
  assert.equal(assumed.status, 0, assumed.output)
  assert.equal(statement(assumed), '∀ (w : Nat), 8 ≤ w → src w ⊒ tgt w')
  assert.deepEqual(certificates(assumed), [{ compiler: false, pre: true }])

  // A precondition that no width tried satisfies: proved, and reported as maybe never holding.
  const impossible = check(`${src}\n${tgt}\ndef pre (w : Nat) : Prop := w < 0`)
  assert.equal(impossible.status, 0, impossible.output)
  assert.deepEqual(certificates(impossible), [{ compiler: false, pre: null }])

  // An assumption cannot hide in the parameters, and the parameters must agree.
  const hidden = check(`${src.replace('(w : Nat)', '(w : Nat) (h : False)')}\n${tgt}`)
  assert.match(hidden.output, /Write what the rewrite assumes as `def pre/)
  assert.deepEqual(certificates(hidden), [])
  const differ = check(`${src}\n${tgt.replace('(w : Nat)', '(w v : Nat)')}`)
  assert.match(differ.output, /`tgt` must take the parameters of `src`/)
  // Notation of the user's does not change the statement.
  const notation = check(`${src}\n${tgt}\nlocal notation:50 a " ⊒ " b => a = a ∨ b = b`)
  assert.equal(notation.status, 0, notation.output)
  assert.deepEqual(certificates(notation), [{ compiler: false, pre: true }])
})

test('certifies a bv_decide proof as trusting the compiler', () => {
  const result = checkProof(examples.addZero.ir,
    'theorem lemma1 (x y : BitVec 8) : x * (y + 1) = x * y + x := by bv_decide\n\nllvm_theorem := by\n  have _h := lemma1\n  llvm_refine')
  assert.equal(result.status, 0, result.output)
  assert.match(result.output, /^LLVM_WEB_CERTIFIED compiler \{/m)
})

test('shows the programs in a goal as terms, or in LLVM syntax when asked', () => {
  const proof = tacticProof('trace_state\nllvm_refine')
  const shown = (llvmSyntax: boolean) => {
    const result = lean(proofFile(theoremHeader(examples.addZero.ir, pair, 'prove'), proof, llvmSyntax))
    assert.ok(result.messages.some(({ text }) => certificate(text)), result.output)
    return result.output
  }
  assert.match(shown(false), /AST\.Instruction\.intBinaryOp/)
  assert.doesNotMatch(shown(false), /\[llvm-definition\|/)
  assert.match(shown(true), /\[llvm-definition\|/)
  assert.doesNotMatch(shown(true), /AST\.Instruction\.intBinaryOp/)
})

test('maps Lean message positions to script lines', () => {
  const header = theoremHeader(examples.addZero.ir, pair, 'prove')
  const script = tacticProof('skip\nexact foo')
  const result = checkProof(examples.addZero.ir, script)
  const error = result.messages.find(({ text }) => /unknown identifier/i.test(text))
  assert.ok(error, result.output)
  assert.deepEqual(scriptRange(error, header, script), { line: 3, column: 9, endLine: 3, endColumn: 12 })
})

test('makes definitions of the IR that state the same theorem', () => {
  for (const { ir, mode } of Object.values(examples)) {
    const result = lean(proofFile(definitionsHeader(definitionsFromIr(ir, pair), mode), defaultProof(mode)))
    assert.equal(result.status, 0, result.output)
    assert.match(result.output, /^LLVM_WEB_CERTIFIED \{/m)
  }
  // With a declaration, the definitions get the module's environment.
  const ir = 'declare void @ext(i32)\n' + examples.addZero.ir
  const withEnv = definitionsFromIr(ir, pair)
  assert.match(withEnv, /def env : RefinementEnv := ll_env% /)
  const result = lean(proofFile(definitionsHeader(withEnv, 'prove'), defaultProof('prove')))
  assert.equal(result.status, 0, result.output)
  // Without functions to take, a template that Lean certifies.
  const template = lean(proofFile(definitionsHeader(definitionsFromIr('', { source: '', target: '' }), 'prove'), defaultProof('prove')))
  assert.equal(template.status, 0, template.output)
  assert.match(template.output, /"statement":"∀ \(w : Nat\), 1 ≤ w → src w ⊒ tgt w"/)
})
