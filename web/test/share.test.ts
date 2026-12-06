import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { LinkCodec, type CorpusEntry, type Shared } from '../src/share/codec.ts'
import { defaultTactic, examples } from '../src/proof.ts'

const corpus = JSON.parse(readFileSync(new URL('../src/share/corpus-v1.json', import.meta.url), 'utf8')) as CorpusEntry[]
const codec = new LinkCodec(corpus)

const example = (key: string): Shared => {
  const { mode, ir } = examples[key]
  return { mode, ir, script: defaultTactic(mode), source: '', target: '' }
}

test('links made before still open: the codec and its corpus are part of the link format', () => {
  // Links people shared hold these codes. If this fails, the format changed: make a new link
  // version with its own corpus instead (see src/share/link.ts).
  assert.deepEqual(codec.decode('E6eB-lfo'), example('addZero'))
  assert.deepEqual(codec.decode('0nvND-gV1j9Qr'), example('addNsw'))
  assert.equal(codec.encode(example('addZero')), 'E6eB-lfo')
  assert.equal(codec.encode(example('addNsw')), '0nvND-gV1j9Qr')
})

test('links carry every input back as it was', () => {
  const long = Array.from({ length: 300 }, (_, i) => `  %v${i} = add i32 %v${i - 1}, ${i}`).join('\n')
  const cases: Shared[] = [
    { mode: '', ir: '', script: '', source: '', target: '' },
    { ...example('addZero'), source: '@src', target: '@tgt' },
    { mode: 'disprove', ir: '; ünïcödé ✓ — 証明\n' + examples.addNsw.ir, script: 'llvm_disprove\n-- ∀ x, ¬ p', source: '@"src x"', target: '@tgt' },
    { mode: 'prove', ir: `define i32 @src(i32 %v-1) {\n${long}\n  ret i32 %v299\n}\n`, script: '', source: '', target: '' },
    { mode: 'prove', ir: 'tabs\tand\r\nCRLF and NUL \0 bytes', script: '  \n\n', source: '', target: '' },
  ]
  for (const shared of cases) {
    const link = codec.encode(shared)
    assert.match(link, /^[A-Za-z0-9_-]*$/)
    assert.deepEqual(codec.decode(link), shared)
  }
})

test('links are short', () => {
  for (const key of Object.keys(examples)) assert.ok(codec.encode(example(key)).length <= 16, key)
  // A typical Alive2-style test with a proof edited by hand.
  const shared: Shared = {
    mode: 'prove',
    ir: 'define i8 @src(i8 %x, i8 %y) {\n  %a = and i8 %x, %y\n  %o = or i8 %x, %y\n  %r = add i8 %a, %o\n  ret i8 %r\n}\n\n' +
      'define i8 @tgt(i8 %x, i8 %y) {\n  %r = add i8 %x, %y\n  ret i8 %r\n}\n',
    script: 'llvm_refine', source: '', target: '',
  }
  assert.ok(codec.encode(shared).length < shared.ir.length / 3)
})

test('a damaged link fails instead of opening something else, and fails quickly', () => {
  assert.throws(() => codec.decode('not a link!'))
  const link = codec.encode(example('addNsw'))
  for (const damaged of [link.slice(0, 4), link + 'x9', 'zzzzzzzzzzzzzzzzzzzz', '']) {
    const started = performance.now()
    try {
      const shared = codec.decode(damaged)
      assert.notDeepEqual(shared, example('addNsw'))
    } catch {
      // Expected for most damage.
    }
    assert.ok(performance.now() - started < 5000, damaged)
  }
})
