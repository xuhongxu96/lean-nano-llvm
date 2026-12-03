#!/usr/bin/env python3
"""Objective branch-coverage measurement for Lean 4 tactic modules.

Instruments `LeanNanoLlvm/Tactic/*.lean` into a temporary `.olean` overlay using
`scripts/instrument_tactics.lean` (zero-axiom `dbg_trace` / `dbgTrace` probes),
runs the test suite against the overlay without touching git-tracked files or
`.lake/build`, and emits terminal, Markdown (for CI `$GITHUB_STEP_SUMMARY`), and
LCOV coverage reports.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

DEFAULT_TACTIC_FILES = [
    "LeanNanoLlvm/Tactic/Simp.lean",
    "LeanNanoLlvm/Tactic/Symexec/Core.lean",
    "LeanNanoLlvm/Tactic/Symexec/Step.lean",
    "LeanNanoLlvm/Tactic/Symexec/Exec.lean",
    "LeanNanoLlvm/Tactic/Symexec/Loop.lean",
    "LeanNanoLlvm/Tactic/Symexec.lean",
    "LeanNanoLlvm/Tactic/PoisonElim.lean",
    "LeanNanoLlvm/Tactic/Disprove/Search.lean",
    "LeanNanoLlvm/Tactic/Disprove/Stepper.lean",
    "LeanNanoLlvm/Tactic/Disprove.lean",
    "LeanNanoLlvm/Tactic/Refine.lean",
]

COV_RE = re.compile(r"__COV__:(\d+)")


def run_checked(cmd: list[str], env: dict[str, str] | None = None, cwd: Path = ROOT) -> str:
    res = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if res.returncode != 0:
        sys.stderr.write(f"Command failed ({res.returncode}): {' '.join(cmd)}\n")
        if res.stdout:
            sys.stderr.write(res.stdout)
        if res.stderr:
            sys.stderr.write(res.stderr)
        sys.exit(res.returncode)
    return res.stdout


def get_lean_env() -> tuple[str, str]:
    lean_bin = run_checked(["lake", "env", "which", "lean"]).strip()
    base_lp = run_checked(["lake", "env", "printenv", "LEAN_PATH"]).strip()
    return lean_bin, base_lp


def symlink_tree(src: Path, dst: Path) -> None:
    for dirpath, dirnames, filenames in os.walk(src):
        rel = Path(dirpath).relative_to(src)
        target_dir = dst / rel
        target_dir.mkdir(parents=True, exist_ok=True)
        for fn in filenames:
            src_file = Path(dirpath) / fn
            dst_file = target_dir / fn
            if not dst_file.exists():
                os.symlink(src_file, dst_file)


def run_test_file(
    lean_bin: str, env: dict[str, str], test_file: Path
) -> tuple[Path, set[int], int, str]:
    res = subprocess.run(
        [lean_bin, str(test_file)],
        cwd=ROOT,
        env=env,
        text=True,
        capture_output=True,
    )
    hits: set[int] = set()
    for stream in (res.stdout, res.stderr):
        for m in COV_RE.finditer(stream):
            hits.add(int(m.group(1)))
    err_out = ""
    if res.returncode != 0:
        err_out = (res.stdout + "\n" + res.stderr).strip()
    return test_file, hits, res.returncode, err_out


def write_lcov(path: Path, probes: list[dict], hits: set[int]) -> None:
    by_file: dict[str, dict[int, int]] = defaultdict(dict)
    for p in probes:
        f = p["file"]
        ln = p["line"]
        hit = 1 if p["id"] in hits else 0
        # If multiple probes share a line, line is hit if any probe on that line was hit.
        by_file[f][ln] = max(by_file[f].get(ln, 0), hit)

    lines_out: list[str] = ["TN:LeanNanoLlvm.Tactic"]
    for f in sorted(by_file):
        lines_out.append(f"SF:{f}")
        lf = 0
        lh = 0
        for ln in sorted(by_file[f]):
            cnt = by_file[f][ln]
            lines_out.append(f"DA:{ln},{cnt}")
            lf += 1
            if cnt > 0:
                lh += 1
        lines_out.append(f"LF:{lf}")
        lines_out.append(f"LH:{lh}")
        lines_out.append("end_of_record")
    path.write_text("\n".join(lines_out) + "\n", encoding="utf-8")


def main() -> None:
    ap = argparse.ArgumentParser(description="Measure Lean 4 tactic branch coverage.")
    ap.add_argument(
        "--suite",
        choices=["tactic", "refinement", "all"],
        default="tactic",
        help="Test suite: 'tactic' (Tests/Tactic/*.lean), 'refinement' (+ Tests/Refinement/*.lean), or 'all'.",
    )
    ap.add_argument(
        "--include-disprove-internals",
        action="store_true",
        help="Also instrument Disprove/Search.lean and Disprove/Stepper.lean.",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=max(1, (os.cpu_count() or 2)),
        help="Parallel workers for running test files.",
    )
    ap.add_argument("--lcov", type=Path, default=None, help="Write LCOV report to this path.")
    ap.add_argument(
        "--markdown", type=Path, default=None, help="Write Markdown summary to this path."
    )
    ap.add_argument(
        "--show-uncovered",
        type=int,
        default=0,
        help="Show up to N uncovered probes per file (0 = hide, -1 = all).",
    )
    ap.add_argument(
        "--min-coverage",
        type=float,
        default=0.0,
        help="Fail with exit code 1 if overall branch coverage is below this percentage.",
    )
    args = ap.parse_args()

    t0 = time.monotonic()
    tactic_files = list(DEFAULT_TACTIC_FILES)

    if args.suite == "tactic":
        test_files = sorted(ROOT.glob("Tests/Tactic/*.lean"))
    elif args.suite == "refinement":
        test_files = sorted(
            list(ROOT.glob("Tests/Tactic/*.lean")) + list(ROOT.glob("Tests/Refinement/*.lean"))
        )
    else:
        test_files = sorted(
            p for p in ROOT.glob("Tests/**/*.lean") if p.name != "Tactic.lean"
        )

    lean_bin, base_lp = get_lean_env()
    build_lib = ROOT / ".lake" / "build" / "lib" / "lean"
    if not build_lib.is_dir():
        sys.stderr.write("Error: .lake/build/lib/lean not found. Run `lake build` first.\n")
        sys.exit(1)

    with tempfile.TemporaryDirectory(prefix="lnl-tactic-cov-") as tmp:
        overlay = Path(tmp)
        manifest_path = overlay / "probes.json"

        # 1. Instrument tactic source files into overlay.
        inst_out = run_checked(
            [
                "lake",
                "env",
                "lean",
                "--run",
                "scripts/instrument_tactics.lean",
                str(overlay),
                str(manifest_path),
                *tactic_files,
            ]
        )
        print(inst_out.strip())
        probes: list[dict] = json.loads(manifest_path.read_text(encoding="utf-8"))

        # 2. Symlink existing `.olean`s and recompile ONLY instrumented tactic modules.
        symlink_tree(build_lib, overlay)
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{overlay}:{base_lp}"

        t_compile = time.monotonic()
        def compile_one(rel: str) -> None:
            olean = overlay / Path(rel).with_suffix(".olean")
            if olean.exists() or olean.is_symlink():
                olean.unlink()
            ilean = overlay / Path(rel).with_suffix(".ilean")
            if ilean.exists() or ilean.is_symlink():
                ilean.unlink()
            run_checked(
                [lean_bin, "-R", str(overlay), str(overlay / rel), "-o", str(olean)],
                env=env,
            )

        waves = [
            ["LeanNanoLlvm/Tactic/Simp.lean"],
            ["LeanNanoLlvm/Tactic/Symexec/Core.lean", "LeanNanoLlvm/Tactic/Disprove/Search.lean"],
            ["LeanNanoLlvm/Tactic/Symexec/Step.lean"],
            ["LeanNanoLlvm/Tactic/Symexec/Exec.lean"],
            ["LeanNanoLlvm/Tactic/Symexec/Loop.lean"],
            ["LeanNanoLlvm/Tactic/Symexec.lean"],
            ["LeanNanoLlvm/Tactic/PoisonElim.lean", "LeanNanoLlvm/Tactic/Disprove/Stepper.lean"],
            ["LeanNanoLlvm/Tactic/Disprove.lean"],
            ["LeanNanoLlvm/Tactic/Refine.lean"],
        ]
        for wave in waves:
            with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.jobs, len(wave))) as ex:
                for fut in [ex.submit(compile_one, rel) for rel in wave]:
                    fut.result()
        print(f"Compiled {len(tactic_files)} instrumented tactic module(s) in {time.monotonic() - t_compile:.1f}s.")

        # 3. Run test suite in parallel against overlay (+ debug-env verification passes).
        t_run = time.monotonic()
        hits: set[int] = set()
        failures: list[tuple[Path, str]] = []
        debug_env = env.copy()
        debug_env["LNL_SYMEXEC_DEBUG"] = "1"
        debug_env["LNL_SYMEXEC_LOG"] = str(overlay / "symexec.log")
        debug_env["LNL_SYMEXEC_STUCK"] = "1"
        debug_env["LNL_SYMEXEC_LOST"] = "1"
        disprove_debug_env = env.copy()
        disprove_debug_env["LNL_DISPROVE_STATS"] = "1"
        disprove_debug_env["LNL_DISPROVE_DEBUG"] = "1"
        disprove_debug_env["LNL_DISPROVE_TRACE"] = str(overlay / "disprove.trace")
        disprove_debug_env["LNL_RELOC_PROFILE"] = "1"
        no_fb_env = env.copy()
        no_fb_env["LNL_SYMEXEC_NO_EXEC"] = "1"
        no_fb_env["LNL_SYMEXEC_NO_REVEAL"] = "1"
        no_fb_env["LNL_SYMEXEC_NO_BIT1"] = "1"
        debug_test = ROOT / "Tests" / "Tactic" / "Symexec.lean"
        internals_tests = [
            ROOT / "Tests" / "Tactic" / "SymexecInternals.lean",
            ROOT / "Tests" / "Tactic" / "SymexecDispatch.lean",
        ]
        disprove_debug_tests = [
            ROOT / "Tests" / "Tactic" / "DisproveSearch.lean",
            ROOT / "Tests" / "Tactic" / "DisproveReloc.lean",
            ROOT / "Tests" / "Tactic" / "DisproveStepper.lean",
        ]
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
            futs = [
                ex.submit(
                    run_test_file,
                    lean_bin,
                    disprove_debug_env if tf in disprove_debug_tests else env,
                    tf,
                )
                for tf in test_files
            ]
            if debug_test.exists():
                futs.append(ex.submit(run_test_file, lean_bin, debug_env, debug_test))
                futs.append(ex.submit(run_test_file, lean_bin, no_fb_env, debug_test))
            for itf in internals_tests:
                if itf.exists():
                    futs.append(ex.submit(run_test_file, lean_bin, debug_env, itf))
            for fut in concurrent.futures.as_completed(futs):
                tf, file_hits, rc, err_out = fut.result()
                hits |= file_hits
                if rc != 0:
                    failures.append((tf, err_out))

        print(f"Executed {len(test_files)} test file(s) in {time.monotonic() - t_run:.1f}s.")
        if failures:
            for tf, err_out in failures:
                sys.stderr.write(f"\nFAILURE in {tf.relative_to(ROOT)}:\n{err_out}\n")
            sys.exit(1)

    # 4. Aggregate & report.
    by_file: dict[str, list[dict]] = defaultdict(list)
    for p in probes:
        by_file[p["file"]].append(p)

    md_lines = [
        "### Tactic Branch Coverage",
        "",
        "| Module | Covered | Total | Coverage |",
        "| :--- | ---: | ---: | ---: |",
    ]
    print("\nTactic Branch Coverage:")
    print(f"{'Module':<45} {'Covered':>8} {'Total':>8} {'Pct':>8}")
    print("-" * 73)

    total_cov = 0
    total_all = 0
    for f in tactic_files:
        ps = by_file.get(f, [])
        cov = sum(1 for p in ps if p["id"] in hits)
        tot = len(ps)
        pct = (100.0 * cov / tot) if tot else 100.0
        total_cov += cov
        total_all += tot
        print(f"{f:<45} {cov:>8} {tot:>8} {pct:>7.1f}%")
        md_lines.append(f"| `{f}` | {cov} | {tot} | {pct:.1f}% |")

    overall_pct = (100.0 * total_cov / total_all) if total_all else 100.0
    print("-" * 73)
    print(f"{'TOTAL':<45} {total_cov:>8} {total_all:>8} {overall_pct:>7.1f}%")
    print(f"Elapsed: {time.monotonic() - t0:.1f}s")
    md_lines.append(f"| **TOTAL** | **{total_cov}** | **{total_all}** | **{overall_pct:.1f}%** |")

    if args.show_uncovered != 0:
        print("\nUncovered probes:")
        for f in tactic_files:
            uncov = [p for p in by_file.get(f, []) if p["id"] not in hits]
            if not uncov:
                continue
            shown = uncov if args.show_uncovered < 0 else uncov[: args.show_uncovered]
            print(f"\n  {f} ({len(uncov)} uncovered):")
            for p in shown:
                print(f"    L{p['line']:<4} [{p['kind']:<8}] {p['code'][:90]}")
            if len(uncov) > len(shown):
                print(f"    ... and {len(uncov) - len(shown)} more")

    if args.lcov:
        write_lcov(args.lcov, probes, hits)
        print(f"\nWrote LCOV report to {args.lcov}")

    if args.markdown:
        args.markdown.write_text("\n".join(md_lines) + "\n", encoding="utf-8")
        print(f"Wrote Markdown summary to {args.markdown}")

    if overall_pct < args.min_coverage:
        sys.stderr.write(
            f"\nERROR: Tactic branch coverage {overall_pct:.1f}% is below threshold {args.min_coverage:.1f}%\n"
        )
        sys.exit(1)


if __name__ == "__main__":
    main()
