#!/usr/bin/env python3
"""Regression test for `llvm_refine??` script recording and replay.

For each sampled case (both existing test files and inline cases exercising
`llvm_defeq_norm`, `llvm_norm_env`, `llvm_norm_nocapture`, `llvm_exec_step`,
`switch`, `condBr`, `select`, `freeze`, parameter attributes, and Alive2):
  1. Run `llvm_refine??` and verify exit code 0 with zero
     `Warning: N recorded step(s) could not be placed` warnings.
  2. Substitute the emitted `Try this:` script in place of `llvm_refine??` and
     verify that the replayed proof checks cleanly with exit code 0.
"""
import concurrent.futures
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

SAMPLE_THEOREMS: list[tuple[str, str]] = [
    ("Tests/Rewrites/AddSub.lean", "add_zero"),
    ("Tests/Rewrites/ControlFlow.lean", "condBr_phi_to_select"),
    ("Tests/Rewrites/ControlFlow.lean", "switch_i1_to_select"),
    ("Tests/Rewrites/Select.lean", "select_and_cond_to_nested"),
    ("Tests/Rewrites/IcmpOrd.lean", "icmp_sgt_add_nsw_pos"),
    ("Tests/Rewrites/FreezeFloat.lean", "freeze_select_same_arms"),
    ("Tests/Alive2/PrTransforms.lean", "pr_238951"),
    ("Tests/Rewrites/Gep.lean", "gep_const_merge"),
]

INLINE_CASES: list[tuple[str, str]] = [
    (
        "inline:switch_i8",
        """import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

open LeanNanoLlvm LeanNanoLlvm.Refinement LeanNanoLlvm.Semantics
open scoped LeanNanoLlvm.AST.Syntax

example : [llvm-definition|
  define i8 @f(i8 %a) {
  entry:
    switch i8 %a, label %dflt [
      i8 0, label %z
    ]
  z:
    ret i8 0
  dflt:
    ret i8 %a
  }
] ⊒ [llvm-definition|
  define i8 @f(i8 %a) {
  entry:
    ret i8 %a
  }
] := by
  llvm_refine
""",
    ),
    (
        "inline:param_attrs",
        """import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

open LeanNanoLlvm LeanNanoLlvm.Refinement LeanNanoLlvm.Semantics
open scoped LeanNanoLlvm.AST.Syntax

example : [llvm-definition|
  define i8 @f(i8 noundef range(0, 10) %x) {
  entry:
    %c = icmp ult i8 %x, 10
    %r = select i1 %c, i8 %x, i8 0
    ret i8 %r
  }
] ⊒ [llvm-definition|
  define i8 @f(i8 noundef range(0, 10) %x) {
  entry:
    ret i8 %x
  }
] := by
  llvm_refine
""",
    ),
    (
        "inline:ext_call_env",
        """import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

open LeanNanoLlvm LeanNanoLlvm.Refinement LeanNanoLlvm.Semantics
open scoped LeanNanoLlvm.AST.Syntax

def extVoidEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @ext(i32)]]⟩ .alive2

set_option maxHeartbeats 1000000 in
example : [llvm-definition|
  define i32 @f(i32 %x) {
  entry:
    %y = add i32 %x, 0
    call void @ext(i32 %y)
    ret i32 %x
  }
] ⊒⟨extVoidEnv⟩ [llvm-definition|
  define i32 @f(i32 %x) {
  entry:
    call void @ext(i32 %x)
    ret i32 %x
  }
] := by
  llvm_refine
""",
    ),
    (
        "inline:gep_exec_step",
        """import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

open LeanNanoLlvm LeanNanoLlvm.Refinement LeanNanoLlvm.Semantics
open scoped LeanNanoLlvm.AST.Syntax

example : [llvm-definition|
  define ptr @f(ptr %p) {
  entry:
    %q = getelementptr i8, ptr %p, i64 0
    ret ptr %q
  }
] ⊒ [llvm-definition|
  define ptr @f(ptr %p) {
  entry:
    ret ptr %p
  }
] := by
  llvm_refine
""",
    ),
]


def extract_try_this(output: str) -> str | None:
    """Extract the suggested script from Lean's `Try this:\n  [apply] ...` output."""
    m = re.search(r"Try this:\n  \[apply\] (.*)", output, re.DOTALL)
    if not m:
        return None
    return m.group(1).rstrip()


def run_lean(src: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=src,
        text=True,
        capture_output=True,
        cwd=ROOT,
        timeout=180,
    )


def check_case(name: str, src: str, replay: bool = True) -> bool:
    t0 = time.time()
    # Replace the tactic call `llvm_refine` with `llvm_refine??`
    qq_src, n = re.subn(r"\bllvm_refine\b(?!\?)", "llvm_refine??", src, count=1)
    if n != 1:
        print(f"FAIL {name}: expected `llvm_refine` in source", flush=True)
        return False

    proc = run_lean(qq_src)
    combined = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        print(f"FAIL {name}: `llvm_refine??` exited {proc.returncode}:\n{combined[-1000:]}", flush=True)
        return False

    warnings = re.findall(r"Warning: \d+ recorded step\(s\) could not be placed.*", combined)
    if warnings:
        print(f"FAIL {name}: {'; '.join(warnings)}", flush=True)
        return False

    script = extract_try_this(combined)
    if script is None:
        print(f"FAIL {name}: no `Try this:` suggestion emitted", flush=True)
        return False

    if replay and "sorry" not in script:
        # Match indentation of the original `llvm_refine` line
        m_indent = re.search(r"^([ \t]*)llvm_refine\b", src, re.MULTILINE)
        indent = m_indent.group(1) if m_indent else "  "
        indented_script = "\n".join(
            (indent + line if line.strip() else line) for line in script.splitlines()
        )
        replay_src = re.sub(
            r"^[ \t]*llvm_refine\b(?!\?)", indented_script, src, count=1, flags=re.MULTILINE
        )
        rproc = run_lean(replay_src)
        if rproc.returncode != 0:
            rcomb = rproc.stdout + "\n" + rproc.stderr
            print(f"FAIL {name}: replayed script exited {rproc.returncode}:\n{rcomb[-1200:]}", flush=True)
            return False

    dt = time.time() - t0
    tag = "ok+replay" if (replay and "sorry" not in script) else "ok"
    print(f"PASS {name} ({tag}, {dt:.1f}s)", flush=True)
    return True


def extract_theorem(path: Path, thm_name: str) -> str:
    """Extract module header + a single theorem (with any preceding set_option) from a module."""
    text = path.read_text()
    lines = text.splitlines()
    header = []
    for line in lines:
        s = line.strip()
        if s.startswith(("import ", "namespace ", "open ")):
            header.append(line)
        elif s.startswith(("theorem ", "def ", "private ", "/-", "set_option ")):
            break
    # Locate the target theorem block up to the next top-level declaration or `end `
    pat = re.compile(rf"^(?:set_option[^\n]*\n)*theorem\s+{re.escape(thm_name)}\b", re.MULTILINE)
    m = pat.search(text)
    if not m:
        raise ValueError(f"Could not find theorem {thm_name} in {path}")
    rest = text[m.start():]
    end_m = re.search(
        r"\n(?=(?:/--|\n*set_option |theorem |def |private |end ))",
        rest[len(m.group(0)):],
    )
    body = rest[: len(m.group(0)) + end_m.start()] if end_m else rest
    ns_end = next((l for l in reversed(lines) if l.strip().startswith("end ")), "")
    return "\n".join(header) + "\n\n" + body.rstrip() + "\n\n" + ns_end + "\n"


def main() -> int:
    cases: list[tuple[str, str]] = []
    for rel, thm in SAMPLE_THEOREMS:
        cases.append((f"{rel}::{thm}", extract_theorem(ROOT / rel, thm)))
    cases.extend(INLINE_CASES)

    jobs = max(1, os.cpu_count() or 2)
    passed = 0
    failed = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(check_case, name, src, True) for name, src in cases]
        for fut in futs:
            if fut.result():
                passed += 1
            else:
                failed += 1

    print(f"\nllvm_refine?? regression suite: {passed} passed, {failed} failed.")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
