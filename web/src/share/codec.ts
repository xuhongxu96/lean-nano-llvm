// Share links, as short as we could make them.
//
// A link carries the playground's inputs: the mode, the IR, the proof script and the chosen
// functions. Compressors such as DEFLATE learn only from the text they compress, and a link's
// text is short. So this coder learns first from a corpus of typical inputs (corpus-v1.json:
// Alive2's tests and this repository's proofs), then codes the link's text with what it learned:
//
//   fields → bytes → a context model predicts each bit → an arithmetic coder → base64url
//
// The model predicts each bit of a byte from the bytes before it:
//
//  1. Contexts: the last 0, 1, ... 8 bytes. Each counts how often each bit followed it, and the
//     longer contexts weigh more once they have been seen (interpolated Witten-Bell). The counts
//     live in fixed tables indexed by a hash of the context, so the model takes a fixed 28 MB
//     however long the corpus. A check byte per slot keeps one context's counts from another's.
//  2. Matches: the target function mostly repeats the source's lines. The match model finds
//     where the last bytes occurred before in the text, and expects the byte that followed.
//     The prediction of (1) is refined by how often such a prediction was right, in the same
//     match state (see Model.refine).
//
// The model keeps learning while it codes a link. Its arithmetic is +, -, *, / and rounding,
// which IEEE 754 defines exactly, so every browser predicts every bit alike.
//
// On half of Alive2's tests, with the model trained on the other half, the median link has 40
// characters. DEFLATE has 218; DEFLATE after one byte per LLVM keyword, as llvm-observatory and
// MetaphIR do, has 175; DEFLATE with a preset 32 KB dictionary has 110.
//
// The model and the corpus are part of the link format: the encoder and the decoder must
// predict every bit alike. Never change either for a version that links use. A new version
// adds a corpus and options and keeps the old ones (see link.ts).

/** The playground's inputs that a link carries. */
export interface Shared {
  mode: 'prove' | 'disprove' | ''
  ir: string
  script: string
  /** The chosen functions, or '' where the playground chooses them. */
  source: string
  target: string
}

/** A corpus entry: [mode letter, IR, script], as build-share-corpus.py writes it. */
export type CorpusEntry = [mode: string, ir: string, script: string]

export interface ModelOptions {
  /** The longest context, in bytes. */
  order: number
  /** Each order's table has 2 ** tableBits slots. */
  tableBits: number
  /** Counts are halved past this, so that recent text weighs more. */
  limit: number
  /** Refine predictions with the match model (see Model.refine). */
  match?: boolean
}

export const MODEL_V1: ModelOptions = { order: 8, tableBits: 20, limit: 255, match: true }

// UTF-8 has no 0xFE or 0xFF bytes, so these cannot occur in a field.
const SEPARATOR = 0xfe
const END = 0xff
const MODES = { prove: 0x70, disprove: 0x64, '': 0x2d } as const // 'p', 'd', '-'
const MAX_BYTES = 1 << 20

function payload(mode: number, fields: string[]): Uint8Array {
  const encoder = new TextEncoder()
  const parts = fields.map((field) => encoder.encode(field))
  const bytes = new Uint8Array(1 + parts.reduce((total, part) => total + part.length + 1, 0))
  bytes[0] = mode
  let at = 1
  parts.forEach((part, index) => {
    bytes.set(part, at)
    at += part.length
    bytes[at++] = index === parts.length - 1 ? END : SEPARATOR
  })
  return bytes
}

/**
 * The counts of the context model. `learn` and `predict` take the bit's context: the bytes
 * before it (`history`, newest last, padded with zeros before the text) and the bits of its
 * byte so far (`node`: 1, then 1 followed by those bits).
 */
/** Probability buckets for refining (see Model.refine): finer near 0 and 1, where it matters. */
const BUCKETS = [
  0.0002, 0.0005, 0.001, 0.002, 0.005, 0.01, 0.02, 0.04, 0.07, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5,
  0.6, 0.7, 0.8, 0.85, 0.9, 0.93, 0.96, 0.98, 0.99, 0.995, 0.998, 0.999, 0.9995, 0.9998,
]
const MATCH_MIN = 5
const MATCH_STATES = 1 + 2 * 8

class Model {
  readonly options: ModelOptions
  readonly counts: Uint8Array
  /** Counts of refined bits, by match state and bucket; after the context counts in `counts`. */
  private readonly refined: number
  private readonly slots: number[]
  private readonly hashes: Int32Array
  // The match model: where the bytes before the next one last occurred in this text.
  private readonly lastSeen = new Int32Array(1 << 16)
  private matchAt = 0
  private matchLength = 0
  private expected = -1
  private refineSlot = -1

  constructor(options: ModelOptions, counts?: Uint8Array) {
    this.options = options
    // Each slot: a check byte, from the context's hash, then the counts of 0s and 1s.
    this.refined = 3 * (options.order + 1) << options.tableBits
    const size = this.refined + 2 * MATCH_STATES * (BUCKETS.length + 1)
    this.counts = counts ?? new Uint8Array(size)
    this.slots = new Array(options.order + 1).fill(0)
    this.hashes = new Int32Array(options.order + 1)
  }

  /** Hash the contexts of the next byte: the last 0 to `order` bytes of `history`. */
  setContext(history: Uint8Array, end: number) {
    let hash = 0x811c9dc5 | 0
    this.hashes[0] = hash
    for (let k = 1; k <= this.options.order; k++) {
      hash = Math.imul(hash ^ (end - k >= 0 ? history[end - k] : 0), 0x01000193)
      this.hashes[k] = Math.imul(hash ^ k, 0x9e3779b1)
    }
    if (!this.options.match) return
    // Extend the match, or look for one: the last place the last MATCH_MIN bytes occurred.
    if (end === 0) {
      this.lastSeen.fill(0)
      this.matchLength = 0
    } else if (this.matchLength && history[this.matchAt] === history[end - 1]) {
      this.matchLength++
      this.matchAt++
    } else {
      this.matchLength = 0
    }
    if (end >= MATCH_MIN) {
      let key = 0
      for (let k = 1; k <= MATCH_MIN; k++) key = Math.imul(key ^ history[end - k], 0x01000193)
      key = (key ^ (key >>> 16)) & 0xffff
      if (!this.matchLength && this.lastSeen[key]) {
        this.matchAt = this.lastSeen[key]
        let length = 0
        while (length < 32 && this.matchAt - length > 0 && history[this.matchAt - length - 1] === history[end - length - 1]) length++
        this.matchLength = length >= MATCH_MIN ? length : 0
      }
      this.lastSeen[key] = end
    }
    this.expected = this.matchLength ? history[this.matchAt] : -1
  }

  /**
   * Refine `p` by how often bits turned out 1 when the model said about `p` in the same match
   * state: no match, or a match of about some length that expects a 0 or a 1. The refined
   * probability is the average of `p` and that frequency.
   */
  private refine(p: number, node: number, depth: number): number {
    let state = 0
    if (this.expected >= 0 && ((this.expected | 0x100) >> (8 - depth)) === node) {
      const length = this.matchLength
      const band = length < 8 ? 0 : length < 12 ? 1 : length < 16 ? 2 : length < 24 ? 3
        : length < 32 ? 4 : length < 48 ? 5 : length < 64 ? 6 : 7
      state = 1 + 2 * band + ((this.expected >> (7 - depth)) & 1)
    }
    let bucket = 0
    while (bucket < BUCKETS.length && p > BUCKETS[bucket]) bucket++
    const slot = this.refined + 2 * (state * (BUCKETS.length + 1) + bucket)
    this.refineSlot = slot
    const n0 = this.counts[slot], n1 = this.counts[slot + 1]
    return (p + (n1 + 2 * p) / (n0 + n1 + 2)) / 2
  }

  /** The probability, from 1 to 65535 in 65536ths, that the next bit is 1. */
  predict(node: number, depth = 0): number {
    const { order, tableBits } = this.options
    let p = 0.5
    for (let k = 0; k <= order; k++) {
      let x = (this.hashes[k] + Math.imul(node, 0x2c1b3c6d)) | 0
      x = Math.imul(x ^ (x >>> 15), 0x297a2d39)
      x ^= x >>> 13
      const slot = (3 * k << tableBits) + 3 * (x >>> (32 - tableBits))
      // Another context's counts would mislead; a slot that has them is taken over by learn.
      const check = (x & 0xff) | 1
      if (this.counts[slot] !== check) {
        this.counts[slot] = check
        this.counts[slot + 1] = this.counts[slot + 2] = 0
      }
      this.slots[k] = slot + 1
      const n0 = this.counts[slot + 1], n1 = this.counts[slot + 2]
      const n = n0 + n1
      if (n) {
        const seen = (n0 ? 1 : 0) + (n1 ? 1 : 0)
        p = (n1 + seen * p) / (n + seen)
      }
    }
    if (this.options.match) p = this.refine(p, node, depth)
    return Math.min(65535, Math.max(1, Math.round(p * 65536)))
  }

  /** Count the bit in the contexts `predict` last looked up. */
  learn(bit: number) {
    for (const slot of this.slots) this.count(slot, bit)
    if (this.options.match) this.count(this.refineSlot, bit)
  }

  /** Count `bit` in the pair of counts at `slot`, halving both at the limit. */
  private count(slot: number, bit: number) {
    if (this.counts[slot + bit] >= this.options.limit) {
      this.counts[slot] = (this.counts[slot] + 1) >> 1
      this.counts[slot + 1] = (this.counts[slot + 1] + 1) >> 1
    }
    this.counts[slot + bit]++
  }
}

/** Where the arithmetic coder splits [low, high] for a bit with probability `p` of 1. */
function split(low: number, high: number, p: number) {
  const range = high - low
  return low + (range >>> 16) * p + (((range & 0xffff) * p) >>> 16)
}

function encodeBytes(model: Model, bytes: Uint8Array): Uint8Array {
  const out: number[] = []
  let low = 0, high = 0xffffffff
  for (let i = 0; i < bytes.length; i++) {
    model.setContext(bytes, i)
    const byte = bytes[i]
    for (let bit = 7, node = 1; bit >= 0; bit--) {
      const value = (byte >> bit) & 1
      const middle = split(low, high, model.predict(node, 7 - bit))
      if (value) high = middle
      else low = middle + 1
      model.learn(value)
      node = node * 2 + value
      while (((low ^ high) & 0xff000000) === 0) {
        out.push(high >>> 24)
        low = (low << 8) >>> 0
        high = ((high << 8) | 0xff) >>> 0
      }
    }
  }
  // End with the number in [low, high] that has the most trailing zero bits: the decoder reads
  // zeros past the link's end, so they need not be written.
  let end = low
  for (let zeros = 32; zeros > 0; zeros--) {
    const unit = 2 ** zeros
    const candidate = Math.ceil(low / unit) * unit
    if (candidate <= high) { end = candidate; break }
  }
  out.push(end >>> 24 & 0xff, end >>> 16 & 0xff, end >>> 8 & 0xff, end & 0xff)
  return new Uint8Array(out)
}

function decodeBytes(model: Model, code: Uint8Array): Uint8Array {
  const out = new Uint8Array(MAX_BYTES)
  let read = 0
  const next = () => read < code.length ? code[read++] : (read++, 0)
  let low = 0, high = 0xffffffff, value = 0
  for (let i = 0; i < 4; i++) value = ((value << 8) | next()) >>> 0
  for (let i = 0; i < MAX_BYTES; i++) {
    model.setContext(out, i)
    let node = 1
    for (let bit = 7; bit >= 0; bit--) {
      const middle = split(low, high, model.predict(node, 7 - bit))
      const one = value <= middle ? 1 : 0
      if (one) high = middle
      else low = middle + 1
      model.learn(one)
      node = node * 2 + one
      while (((low ^ high) & 0xff000000) === 0) {
        low = (low << 8) >>> 0
        high = ((high << 8) | 0xff) >>> 0
        value = ((value << 8) | next()) >>> 0
      }
      // Past the code and its zero padding, the text has ended without an END byte.
      if (read > code.length + 64) throw new Error('The link is cut short.')
    }
    out[i] = node & 0xff
    if (out[i] === END) return out.subarray(0, i + 1)
  }
  throw new Error('The link is too long.')
}

const ALPHABET = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'

/** base64url, without its trailing zero bits ('A's): the decoder reads zeros past the end. */
function toBase64Url(bytes: Uint8Array): string {
  let text = '', bits = 0, buffer = 0
  for (const byte of bytes) {
    buffer = (buffer << 8) | byte
    bits += 8
    while (bits >= 6) {
      bits -= 6
      text += ALPHABET[(buffer >> bits) & 63]
    }
    buffer &= (1 << bits) - 1
  }
  if (bits) text += ALPHABET[(buffer << (6 - bits)) & 63]
  return text.replace(/A+$/, '')
}

function fromBase64Url(text: string): Uint8Array {
  const out: number[] = []
  let bits = 0, buffer = 0
  for (const char of text) {
    const digit = ALPHABET.indexOf(char)
    if (digit < 0) throw new Error('A link has only letters, digits, - and _.')
    buffer = ((buffer << 6) | digit) & 0xffff
    bits += 6
    if (bits >= 8) {
      bits -= 8
      out.push((buffer >> bits) & 0xff)
    }
  }
  if (bits) out.push((buffer << (8 - bits)) & 0xff)
  return new Uint8Array(out)
}

/** Codes links with a model trained on `corpus`. Training takes a moment; reuse the codec. */
export class LinkCodec {
  readonly options: ModelOptions
  private readonly trained: Uint8Array

  constructor(corpus: CorpusEntry[], options: ModelOptions = MODEL_V1) {
    this.options = options
    const model = new Model(options)
    for (const [mode, ir, script] of corpus) {
      const bytes = payload(mode.charCodeAt(0), [ir, script, '', ''])
      for (let i = 0; i < bytes.length; i++) {
        model.setContext(bytes, i)
        for (let bit = 7, node = 1; bit >= 0; bit--) {
          const value = (bytes[i] >> bit) & 1
          model.predict(node, 7 - bit)
          model.learn(value)
          node = node * 2 + value
        }
      }
    }
    this.trained = model.counts
  }

  /** A fresh copy of the trained model: coding a link teaches it that link. */
  private model() {
    return new Model(this.options, this.trained.slice())
  }

  encode(shared: Shared): string {
    const bytes = payload(MODES[shared.mode], [shared.ir, shared.script, shared.source, shared.target])
    return toBase64Url(encodeBytes(this.model(), bytes))
  }

  decode(link: string): Shared {
    const bytes = decodeBytes(this.model(), fromBase64Url(link))
    const mode = (Object.keys(MODES) as Shared['mode'][]).find((key) => MODES[key] === bytes[0])
    if (mode === undefined) throw new Error('The link has no mode.')
    const fields: string[] = []
    const decoder = new TextDecoder('utf-8', { fatal: true })
    let start = 1
    for (let i = 1; i < bytes.length; i++) {
      if (bytes[i] === SEPARATOR || bytes[i] === END) {
        fields.push(decoder.decode(bytes.subarray(start, i)))
        start = i + 1
      }
    }
    if (fields.length !== 4) throw new Error('The link has the wrong number of fields.')
    const [ir, script, source, target] = fields
    return { mode, ir, script, source, target }
  }
}
