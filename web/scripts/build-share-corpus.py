#!/usr/bin/env python3
"""Write the text that share links' model learns from (see web/src/share/model.ts).

Usage: build-share-corpus.py ALIVE2_TESTS OUTPUT [--holdout]

A link's encoder and decoder both train the same model on this text, so a link
can be read only with the corpus it was made with. Never change a corpus that
links use: write a new version and keep the old one (see web/src/share/link.ts).

The corpus is a JSON list of [mode, IR, script] entries, the fields of a link:
  * Alive2's `*.srctgt.ll` tests, the format the playground reads. A test with
    an `; ERROR:` line expects a counterexample, so its mode is disprove.
  * This repository's own `.ll` tests, for the IR features they use.
  * The proofs of this repository's `ll_refines%` theorems, for tactic scripts.

--holdout keeps only half of Alive2's tests, to measure links on the other half.
"""

import hashlib
import json
import re
import sys
from pathlib import Path

repo = Path(__file__).resolve().parents[2]


def held_out(path: Path) -> bool:
    return hashlib.sha1(path.name.encode()).digest()[0] % 2 == 1


def alive2_entries(tests: Path, holdout: bool):
    for path in sorted(tests.rglob("*.srctgt.ll")):
        if holdout and held_out(path):
            continue
        text = path.read_text(errors="replace")
        disprove = re.search(r"^; ERROR:", text, re.MULTILINE)
        yield ["d", text, "llvm_disprove"] if disprove else ["p", text, "llvm_refine"]


def repo_ir_entries():
    for path in sorted((repo / "Tests" / "ll").glob("*.ll")):
        yield ["p", path.read_text(errors="replace"), "llvm_refine"]


def proof_scripts():
    """The tactic blocks of `ll_refines%` theorems in Tests/, dedented."""
    scripts = []
    for path in sorted((repo / "Tests").rglob("*.lean")):
        lines = path.read_text(errors="replace").split("\n")
        for i, line in enumerate(lines):
            if not re.search(r":=\s*by\s*$", line):
                continue
            statement = "\n".join(lines[max(0, i - 12):i + 1])
            if "ll_refines%" not in statement:
                continue
            block = []
            for body in lines[i + 1:]:
                if body.strip() and not body.startswith("  "):
                    break
                block.append(body)
            while block and not block[-1].strip():
                block.pop()
            indent = min((len(b) - len(b.lstrip()) for b in block if b.strip()), default=0)
            script = "\n".join(b[indent:] for b in block)
            if script and len(script) < 2000:
                scripts.append(script)
    return sorted(set(scripts))


def main():
    args = [a for a in sys.argv[1:] if a != "--holdout"]
    if len(args) != 2:
        sys.exit(__doc__)
    tests, output = Path(args[0]), Path(args[1])
    entries = list(alive2_entries(tests, "--holdout" in sys.argv)) + list(repo_ir_entries())
    # Scripts get the playground's first example as their IR, so each entry has the usual shape.
    example = "define i32 @src(i32 %x) {\n  %r = add i32 %x, 0\n  ret i32 %r\n}\n\n" \
              "define i32 @tgt(i32 %x) {\n  ret i32 %x\n}\n"
    entries += [["d" if "llvm_disprove" in s else "p", example, s] for s in proof_scripts()]
    output.write_text(json.dumps(entries, ensure_ascii=False, separators=(",", ":")) + "\n")
    size = sum(len(e[1]) + len(e[2]) for e in entries)
    print(f"Wrote {len(entries)} entries, {size // 1000} KB of text, to {output}")


if __name__ == "__main__":
    main()
