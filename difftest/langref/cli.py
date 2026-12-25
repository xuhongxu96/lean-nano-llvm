"""`difftest/bin/langref`: run the rules and print every violation with its program."""

from __future__ import annotations

import argparse
import collections
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

from . import floats, instructions, ints, memory, vectors  # noqa: F401  (register the rules)
from .core import POISON, RULES, UB, Case

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
OK_RE = re.compile(r"^OK: i\d+ (\d+)$", re.M)


def observe(binary: str, path: str, args) -> object:
    """The outcome of one run, in the vocabulary of `core`; anything else is an `error: ...`."""
    try:
        p = subprocess.run([binary, "run", path, *args], capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return "error: timeout"
    if m := OK_RE.search(p.stdout):
        return int(m[1])
    if p.returncode == 1 and "UB:" in p.stderr:
        return UB
    if "resulted in poison return value" in p.stderr:
        return POISON
    return "error: " + (p.stderr.strip() or p.stdout.strip())[:300]


def check(binary: str, tmp: str, name: str, c: Case) -> str | None:
    """`None`, or why the case fails."""
    path = os.path.join(tmp, f"{name}.ll")
    with open(path, "w") as f:
        f.write(c.ir)
    seen = set()
    for seed in range(c.seeds):
        o = observe(binary, path, [*c.args, "--seed", str(seed)])
        if o not in c.allowed:
            allowed = ", ".join(map(str, sorted(c.allowed, key=str)[:8]))
            return f"seed {seed} gives {o}; allowed: {allowed}"
        seen.add(o)
    os.unlink(path)
    if len(seen) < min(c.reach, len(c.allowed)):
        return f"only {sorted(map(str, seen))} over {c.seeds} seeds; LangRef leaves {len(c.allowed)} outcomes open"
    return None


def gaps() -> dict[str, str]:
    """`uncovered.txt`: intrinsics without a rule, with the reason."""
    out = {}
    with open(os.path.join(os.path.dirname(__file__), "uncovered.txt")) as f:
        for line in f:
            if line.strip() and not line.startswith("#"):
                name, _, why = line.strip().partition(":")
                out[name] = why.strip()
    return out


def modelled() -> set[str]:
    """The intrinsic names the semantics dispatches on, read from its sources."""
    out = set()
    sem = os.path.join(ROOT, "LeanNanoLlvm", "Semantics")
    for d, _, fs in os.walk(sem):
        for fn in fs:
            if fn.endswith(".lean"):
                with open(os.path.join(d, fn), encoding="utf8") as f:
                    out |= set(re.findall(r'"(llvm\.[a-z][\w.]*)"', f.read()))
    return {n.rstrip(".") for n in out}


def coverage() -> int:
    """Every modelled intrinsic has a rule or an entry in `uncovered.txt`, and never both."""
    names, why = modelled(), gaps()
    covered = {c for r in RULES for c in r.covers}
    # a dispatch prefix (`llvm.sadd`) is covered with any of the intrinsics it stands for
    has = {n for n in names if any(c == n or c.startswith(n + ".") for c in covered)}
    bad = [f"{n}: modelled, but no rule covers it and uncovered.txt gives no reason" for n in sorted(names - has - why.keys())]
    bad += [f"{n}: has a rule; remove it from uncovered.txt" for n in sorted(why.keys() & has)]
    bad += [f"{n}: listed in uncovered.txt but not modelled" for n in sorted(why.keys() - names)]
    bad += [f"{n}: empty reason in uncovered.txt" for n, w in why.items() if not w]
    print("\n".join(bad))
    print(f"{len(names)} modelled intrinsic names: {len(has)} with a rule, {len(why)} listed as uncovered.")
    return bool(bad)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(prog="langref", description=__doc__)
    ap.add_argument("--bin", default=os.path.join(ROOT, ".lake/build/bin/lean-nano-llvm"))
    ap.add_argument("--cases", type=int, default=40, help="cases per rule, times the rule's weight (default 40)")
    ap.add_argument("--seed", type=int, default=0, help="seed of the generator (default 0)")
    ap.add_argument("--rule", action="append", help="only this rule (repeatable)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--out", help="directory to keep the failing programs in")
    ap.add_argument("--show", type=int, default=2, help="failures printed in full per rule")
    ap.add_argument("--json", help="write the per-rule counts to this file")
    ap.add_argument("--coverage", action="store_true", help="only check that every intrinsic has a rule or a reason")
    a = ap.parse_args(argv)
    if a.coverage:
        return coverage()
    rules = [r for r in RULES if not a.rule or r.name in a.rule]
    if not rules:
        ap.error("no such rule; known: " + ", ".join(r.name for r in RULES))
    counts = {r.name: a.cases * r.weight for r in rules}
    t0 = time.time()
    fails = collections.defaultdict(list)
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(a.jobs) as pool:
        jobs = []
        for rl in rules:
            for i in range(a.cases * rl.weight):
                # one generator per case, so that a case does not depend on which others are run
                c = rl.gen(random.Random(f"{a.seed}/{rl.name}/{i}"))
                jobs.append((rl, i, c, pool.submit(check, a.bin, tmp, f"{rl.name}-{i}", c)))
        for rl, i, c, fut in jobs:
            if why := fut.result():
                fails[rl.name].append((i, c, why))
    for name, fs in fails.items():
        print(f"FAIL {name}: {len(fs)} of {counts[name]}")
        for i, c, why in fs[: a.show]:
            print(f"--- case {i} (args {' '.join(c.args) or 'none'}): {why}\n{c.ir}")
        if a.out:
            os.makedirs(a.out, exist_ok=True)
            for i, c, why in fs:
                with open(os.path.join(a.out, f"{name}-{i}.ll"), "w") as f:
                    f.write(f"; {why}\n; ARGS: {' '.join(c.args)}\n{c.ir}")
    if a.json:
        with open(a.json, "w") as f:
            json.dump({r.name: {"cases": counts[r.name], "failures": len(fails.get(r.name, ()))} for r in rules}, f, indent=1)
    bad = sum(map(len, fails.values()))
    print(f"LangRef rules: {len(rules)} rules, {sum(counts.values())} cases, {bad} failures in "
          f"{len(fails)} rules ({time.time() - t0:.0f} s).")
    return bool(bad)
