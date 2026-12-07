// What a share link carries, and how it is laid out in the codec's fields (see link.ts).
import { tacticProof, tacticScript } from '../proof.ts'
import type { Shared } from './codec.ts'

/** The playground's inputs that a link carries. */
export interface Inputs {
  mode: Shared['mode']
  /** What the left panel holds: an LLVM module, or Lean definitions of `src` and `tgt`. */
  input: 'ir' | 'definitions'
  /** The left panel's text. */
  text: string
  /** The right panel's text: lemmas and `llvm_theorem := …`. */
  proof: string
  /** The chosen functions of the module, or '' where the playground chooses them. */
  source: string
  target: string
}

// The inputs are coded in the codec's fields (codec.ts) so that a usual link is short:
//  - A proof that is `llvm_theorem := by` and a tactic script is coded as the script alone.
//    Any other proof is the whole text after PROOF, which no script starts with.
//  - Definitions have no functions to choose: DEFINITIONS in the source field marks them. A
//    function's name starts with `@`.
const PROOF = '\0'
const DEFINITIONS = 'd'

export function toShared({ mode, input, text, proof, source, target }: Inputs): Shared {
  const script = tacticScript(proof)
  return {
    mode, ir: text, script: script === undefined || script.startsWith(PROOF) ? PROOF + proof : script,
    source: input === 'definitions' ? DEFINITIONS : source, target: input === 'definitions' ? '' : target,
  }
}

export function fromShared({ mode, ir, script, source, target }: Shared): Inputs {
  const definitions = source === DEFINITIONS
  return {
    mode, input: definitions ? 'definitions' : 'ir', text: ir,
    proof: script.startsWith(PROOF) ? script.slice(1) : tacticProof(script),
    source: definitions ? '' : source, target,
  }
}

