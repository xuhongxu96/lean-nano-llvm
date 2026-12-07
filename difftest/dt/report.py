"""Aggregate tables for the paper, computed only from the per-row JSONL records.

Every table is written three ways from the same rows: CSV (for plotting), a LaTeX ``tabular``
using ``booktabs`` (for the paper), and Markdown (``summary.md``, for reading). No number in a
table is computed from anything but the JSONL files under the work directory, so the tables
can be regenerated, audited, and recomputed by reviewers from the released records.

Our per-pair verdict (``our_verdict``) combines the three obligations of a pair:

* ``proved``: the ``prove`` obligation checked and no disproof did;
* ``disproved``: a ``disprove-*`` obligation checked and the proof did not;
* ``inconsistent``: both checked (impossible unless our semantics or kernel setup is unsound;
  reported as an alarm);
* ``translation-error``: our parser rejected one side;
* ``unknown``: none checked (tactic failures or timeouts).

The comparison classes (``COMPARISON``) against Alive2 are the paper's headline numbers.
"""

from __future__ import annotations

import csv
import re
import statistics
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from .common import read_jsonl, read_results, write_jsonl

COMPARISON = {
    ("correct", "proved"): "agree: proved",
    ("incorrect", "disproved"): "agree: disproved",
    ("correct", "disproved"): "DISAGREE: we refute an Alive2-verified pair",
    ("incorrect", "proved"): "DISAGREE: we prove an Alive2-refuted pair",
    ("correct", "unknown"): "gap: proof not found",
    ("incorrect", "unknown"): "gap: disproof not found",
}


def our_verdict(obls: list[dict[str, Any]]) -> str:
    st = {o["obligation"]: o.get("status") for o in obls}
    if any(s == "translation-error" for s in st.values()):
        return "translation-error"
    proved = st.get("prove") == "checked"
    disproved = any(st.get(k) == "checked" for k in ("disprove-witness", "disprove-search"))
    if proved and disproved:
        return "inconsistent"
    if proved:
        return "proved"
    if disproved:
        return "disproved"
    return "unknown"


class Table:
    def __init__(self, name: str, caption: str, header: list[str]):
        self.name, self.caption, self.header, self.rows = name, caption, header, []

    def add(self, *row: Any) -> None:
        self.rows.append(list(row))

    def write(self, d: Path) -> list[Path]:
        d.mkdir(parents=True, exist_ok=True)
        csv_p = d / f"{self.name}.csv"
        with csv_p.open("w", newline="") as f:
            wr = csv.writer(f)
            wr.writerow(self.header)
            wr.writerows(self.rows)
        tex_p = d / f"{self.name}.tex"
        esc = lambda x: str(x).replace("_", r"\_").replace("%", r"\%").replace("&", r"\&").replace("#", r"\#")
        lines = [r"\begin{table}[t]", r"\centering", rf"\caption{{{esc(self.caption)}}}",
                 rf"\label{{tab:{self.name}}}", r"\begin{tabular}{l" + "r" * (len(self.header) - 1) + "}",
                 r"\toprule", " & ".join(esc(h) for h in self.header) + r" \\", r"\midrule"]
        lines += [" & ".join(esc(c) for c in r) + r" \\" for r in self.rows]
        lines += [r"\bottomrule", r"\end{tabular}", r"\end{table}"]
        tex_p.write_text("\n".join(lines) + "\n")
        return [csv_p, tex_p]

    def markdown(self) -> str:
        out = [f"### {self.caption}", "", "| " + " | ".join(self.header) + " |",
               "|" + "|".join("---" for _ in self.header) + "|"]
        out += ["| " + " | ".join(str(c) for c in r) + " |" for r in self.rows]
        return "\n".join(out) + "\n"


def _pct(a: int, b: int) -> str:
    return f"{100.0 * a / b:.1f}%" if b else "-"


def _pct2(a: int, b: int) -> str:
    return f"{100.0 * a / b:.2f}%" if b else "-"


def _expected_from_error(msg: str) -> str:
    """Map an Alive2 ``; ERROR:`` expectation string to our oracle verdict taxonomy."""
    m = msg.strip()
    if (
        "Couldn't prove the correctness of the transformation" in m
        or m.startswith(("Timeout", "Out of memory", "SMT Error"))
        or "Timeout" in m
        or "program doesn't reach a return instruction" in m
    ):
        return "inconclusive"
    if (
        "Unsupported" in m
        or "unsupported" in m
        or "Signature mismatch" in m
        or m.startswith("program doesn't type check")
    ):
        return "unsupported"
    if m.startswith((
        "Vector type is too large",
        "integer type too large",
        "Function is too large",
        "Too many constants",
        "Could not translate",
    )):
        return "error"
    return "incorrect"


def _src_tgt_section(text: str) -> str:
    """For multi-pair Alive2 tests (defining ``@src``/``@tgt`` alongside ``@src2``/``@tgt2``, ...),
    return the file header plus only the ``@src``/``@tgt`` pair's slice (matching
    ``oracle_alive2.select_section(out, 'src')``). Single-pair files are returned unchanged."""
    matches = list(re.finditer(r"^define\s+[^\n]*@((?:src|tgt)[-\w.$]*)\(", text, re.M))
    others = [m for m in matches if m.group(1) not in ("src", "tgt")]
    own = [m for m in matches if m.group(1) in ("src", "tgt")]
    if not others or not own:
        return text
    header = text[:matches[0].start()]
    next_other = next((m.start() for m in others if m.start() > own[-1].end()), len(text))
    return header + text[own[0].start():next_other]


def alive2_expectation(unit: dict[str, Any], recorded: str, alive2_src: Path | None) -> str:
    """The verdict an Alive2 test asserts, from the test file at the pinned Alive2 checkout:
    ``xfail`` (a known Alive2 failure), ``inconclusive`` / ``unsupported`` / ``error`` / ``incorrect``
    (from an ``; ERROR:`` directive classified by Alive2's output taxonomy, or a CHECK / comment
    for "Transformation doesn't verify!"), ``correct`` (a CHECK / comment for "seems to be correct",
    or no CHECK lines at all, which is lit's convention for these tests), or ``unasserted`` (CHECK
    lines that test something other than the verdict). Phase 1 recorded only whether ``; ERROR:``
    was present (``recorded``), which misreads CHECK-based, unasserted, multi-pair, and
    non-refutation ``; ERROR:`` tests."""
    f = (unit.get("origin") or {}).get("file")
    if unit.get("xfail"):
        return "xfail"
    if not f or alive2_src is None or not (alive2_src / f).exists():
        err_msg = (unit.get("expected") or {}).get("error")
        if err_msg:
            return _expected_from_error(err_msg)
        return recorded
    text = (alive2_src / f).read_text(errors="replace")
    sec = _src_tgt_section(text)
    if re.search(r"^;\s*XFAIL:", sec, re.M):
        return "xfail"
    err = re.search(r"^;\s*ERROR:\s*(.*)$", sec, re.M)
    if err:
        return _expected_from_error(err.group(1))
    if re.search(r"^;\s*(?:CHECK:\s*)?Transformation doesn't verify", sec, re.M):
        return "incorrect"
    if re.search(r"^;\s*(?:CHECK:\s*)?Transformation seems to be correct", sec, re.M):
        return "correct"
    if re.search(r"^;\s*CHECK(-NOT)?:", sec, re.M):
        return "unasserted"
    return "correct"


def build(work: Path, out: Path, alive_config: str = "no-undef-input", alive2_src: Path | None = None) -> list[Path]:
    if alive2_src is None:
        from .common import ORACLES
        alive2_src = ORACLES / "src" / "alive2"
    tables: list[Table] = []

    # T1: corpus funnel ------------------------------------------------------------------
    acc = list(read_jsonl(work / "corpus" / "units.jsonl"))
    rej = list(read_jsonl(work / "corpus" / "rejected.jsonl"))
    dup = list(read_jsonl(work / "corpus" / "duplicates.jsonl"))
    if acc or rej:
        reasons = sorted({r["reason"] for r in rej})
        t = Table("corpus_funnel", "Corpus construction: candidates per source and why they were excluded",
                  ["source", "candidates", *[f"rejected: {r}" for r in reasons], "duplicates", "accepted"])
        for src in sorted({r["source"] for r in acc + rej + dup}):
            a = sum(1 for r in acc if r["source"] == src)
            d = sum(1 for r in dup if r["source"] == src)
            rr = [sum(1 for r in rej if r["source"] == src and r["reason"] == x) for x in reasons]
            t.add(src, a + d + sum(rr), *rr, d, a)
        tables.append(t)
        t = Table("corpus_features", "Accepted units by feature class (classes overlap)",
                  ["source", "units", "integer", "float", "vector", "memory", "control-flow", "intrinsic", "undef", "poison"])
        for src in sorted({r["source"] for r in acc}):
            rows = [r for r in acc if r["source"] == src]
            cnt = Counter(c for r in rows for c in r["features"]["categories"])
            t.add(src, len(rows), *[cnt.get(c, 0) for c in t.header[2:]])
        tables.append(t)

    # T2: mutation operators ----------------------------------------------------------------
    muts = list(read_jsonl(work / "mutants" / "mutants.jsonl"))
    if muts:
        t = Table("mutation_operators", "Mutants per operator (first-order) and their validity",
                  ["operator", "drawn", "invalid", "no-op", "duplicate", "valid", "valid rate"])
        by: dict[str, Counter] = defaultdict(Counter)
        for m in muts:
            if m["order"] == 1 and m["sites"]:
                by[m["sites"][0]["operator"]][m["status"]] += 1
        for op in sorted(by):
            c = by[op]
            n = sum(c.values())
            t.add(op, n, c["invalid"], c["noop"], c["duplicate"], c["ok"], _pct(c["ok"], n))
        tables.append(t)

    # T3: llubi differential ----------------------------------------------------------------
    ll = list(read_results(work / "results" / "llubi.jsonl", "run_id"))
    if ll:
        from .oracle_llubi import VERDICTS
        t = Table("llubi_verdicts", "Differential execution against llubi: verdict per case source",
                  ["source", "runs", *VERDICTS, "agreement"])
        for src in sorted({r.get("source") or "?" for r in ll}):
            rows = [r for r in ll if (r.get("source") or "?") == src]
            c = Counter(r["verdict"] for r in rows)
            comparable = c["match"] + c["mismatch"]
            t.add(src, len(rows), *[c.get(v, 0) for v in VERDICTS], _pct(c["match"], comparable))
        tables.append(t)
        t = Table("llubi_mismatch_channels", "llubi mismatches by first differing channel",
                  ["channel", "runs"])
        for ch, n in sorted(Counter(r["detail"].get("channel") for r in ll if r["verdict"] == "mismatch").items(), key=lambda x: str(x[0])):
            t.add(ch, n)
        tables.append(t)
        write_jsonl(out / "llubi-mismatches.jsonl", [r for r in ll if r["verdict"] in ("mismatch", "ours-crash")])

    # T4: Alive2 verdicts ---------------------------------------------------------------------
    al = list(read_results(work / "results" / f"alive2-{alive_config}.jsonl", "pair"))
    pairs = {p["id"]: p for p in read_jsonl(work / "pairs" / "pairs.jsonl")}
    if al:
        from .oracle_alive2 import VERDICTS as AV
        t = Table("alive2_verdicts", f"Alive2 verdicts per pair origin (configuration {alive_config})",
                  ["origin", "pairs", *AV])
        for o in sorted({r["origin"] for r in al}):
            c = Counter(r["verdict"] for r in al if r["origin"] == o)
            t.add(o, sum(c.values()), *[c.get(v, 0) for v in AV])
        tables.append(t)
    ta = list(read_results(work / "results" / "alive2-test-args.jsonl", "pair"))
    if ta:
        units_by_id = {u["id"]: u for u in read_jsonl(work / "corpus" / "units.jsonl") if u["kind"] == "pair"}
        exp = []
        for r in ta:
            p = pairs.get(r["pair"])
            if not p or not p.get("expected"):
                continue
            u = units_by_id.get((p.get("parent") or {}).get("unit"), {})
            exp.append((alive2_expectation(u, p["expected"]["verdict"], alive2_src), r["verdict"]))
        if exp:
            t = Table("alive2_sanity", "Oracle sanity check: Alive2 verdicts (each test's TEST-ARGS) against the tests' own expectations",
                      ["expected", "tests", "correct", "incorrect", "inconclusive", "unsupported", "error"])
            for e in ("correct", "incorrect", "inconclusive", "unsupported", "error", "unasserted", "xfail"):
                c = Counter(v for x, v in exp if x == e)
                if c:
                    t.add(e, sum(c.values()), *[c.get(v, 0) for v in t.header[2:]])
            tables.append(t)

    # T5: ours vs Alive2 ----------------------------------------------------------------------
    le = list(read_results(work / "results" / "lean.jsonl", "run_id"))
    if le:
        from .lean_emit import OBLIGATIONS
        sts = ["checked", "failed", "timeout", "translation-error", "nonstandard-axioms", "error", "not-applicable"]
        t = Table("lean_obligations", "Our obligations by pair origin and outcome",
                  ["origin", "obligation", *sts])
        for o in sorted({r["origin"] for r in le}):
            for k in OBLIGATIONS:
                c = Counter(r["status"] for r in le if r["origin"] == o and r["obligation"] == k)
                if c:
                    t.add(o, k, *[c.get(x, 0) for x in sts])
        tables.append(t)
    if le and al:
        obls: dict[str, list] = defaultdict(list)
        for r in le:
            obls[r["pair"]].append(r)
        alive = {r["pair"]: r for r in al}
        ours_cols = ["proved", "disproved", "unknown", "translation-error", "inconsistent"]
        t_all = Table("refinement_confusion", "Our verdicts (columns) against Alive2's (rows), all origins (cells: count (row % / global %))",
                      ["Alive2 \\ ours", "total", *ours_cols])
        cells: Counter = Counter()
        cells_by_origin: dict[str, Counter] = defaultdict(Counter)
        triage = []
        for pid, os_ in obls.items():
            a = alive.get(pid)
            if not a:
                continue
            ov = our_verdict(os_)
            cells[(a["verdict"], ov)] += 1
            cells_by_origin[a["origin"]][(a["verdict"], ov)] += 1
            cls = COMPARISON.get((a["verdict"], ov))
            if ov == "inconsistent" or (cls and cls.startswith("DISAGREE")):
                triage.append({"pair": pid, "origin": a["origin"], "alive2": a["verdict"], "ours": ov,
                               "class": cls or "inconsistent", "alive2_error": a.get("error"),
                               "obligations": os_})
        alive2_rows = ("correct", "incorrect", "inconclusive", "unsupported", "error")
        known_origins = ("alive2-test", "opt", "mutation", "mutation-opt")
        origin_order = (
            [o for o in known_origins if o in cells_by_origin]
            + sorted(o for o in cells_by_origin if o not in known_origins)
            + ["all"]
        )
        origin_cells = {**cells_by_origin, "all": cells}

        def _add_confusion_rows(tbl: Table, oc: Counter, prefix: tuple[str, ...] = ()) -> None:
            oc_total = sum(oc.values())
            for av in alive2_rows:
                row_total = sum(oc.get((av, ov), 0) for ov in ours_cols)
                row_cells = [
                    f"{oc.get((av, ov), 0)} ({_pct2(oc.get((av, ov), 0), row_total)} / {_pct2(oc.get((av, ov), 0), oc_total)})"
                    for ov in ours_cols
                ]
                tbl.add(*prefix, av, f"{row_total} ({_pct2(row_total, oc_total)})", *row_cells)
            col_totals = [sum(oc.get((av, ov), 0) for av in alive2_rows) for ov in ours_cols]
            tbl.add(*prefix, "total", f"{oc_total} ({_pct2(oc_total, oc_total)})",
                    *[f"{c} ({_pct2(c, oc_total)})" for c in col_totals])

        _add_confusion_rows(t_all, cells)
        tables.append(t_all)

        cls_by_origin: dict[str, Counter] = {}
        orig_totals: dict[str, int] = {}
        a2_correct: dict[str, int] = {}
        a2_incorrect: dict[str, int] = {}
        for orig in origin_order:
            oc = origin_cells[orig]
            cls_by_origin[orig] = Counter(COMPARISON.get(k, "other") for k, n in oc.items() for _ in range(n))
            orig_totals[orig] = sum(oc.values())
            a2_correct[orig] = sum(oc.get(("correct", ov), 0) for ov in ours_cols)
            a2_incorrect[orig] = sum(oc.get(("incorrect", ov), 0) for ov in ours_cols)
        class_meta = {
            "agree: proved": ("agree: proved (A2 correct)", "correct"),
            "agree: disproved": ("agree: disproved (A2 incorrect)", "incorrect"),
            "DISAGREE: we prove an Alive2-refuted pair": ("DISAGREE: we prove an Alive2-refuted pair (A2 incorrect)", "incorrect"),
            "DISAGREE: we refute an Alive2-verified pair": ("DISAGREE: we refute an Alive2-verified pair (A2 correct)", "correct"),
            "gap: proof not found": ("gap: proof not found (A2 correct)", "correct"),
            "gap: disproof not found": ("gap: disproof not found (A2 incorrect)", "incorrect"),
            "other": ("other (A2 undecided + parse error)", None),
        }
        ordered_cls = list(class_meta.keys()) + [k for k in sorted(cls_by_origin["all"]) if k not in class_meta]
        t = Table("refinement_summary",
                  "Agreement classes between our verdicts and Alive2's, by pair origin and all (cells: count (local % vs Alive2 / origin %))",
                  ["class (local basis)", *origin_order])
        for k in ordered_cls:
            if cls_by_origin["all"].get(k, 0) == 0:
                continue
            label, basis_key = class_meta.get(k, (k, None))
            row_cells = []
            for orig in origin_order:
                n = cls_by_origin[orig].get(k, 0)
                denom = a2_correct[orig] if basis_key == "correct" else a2_incorrect[orig] if basis_key == "incorrect" else 0
                local_s = _pct2(n, denom) if denom else "-"
                row_cells.append(f"{n} ({local_s} / {_pct2(n, orig_totals[orig])})")
            t.add(label, *row_cells)
        t.add("total", *[f"{orig_totals[orig]} ({_pct2(orig_totals[orig], orig_totals[orig])})" for orig in origin_order])
        tables.append(t)

        t_orig = Table("refinement_confusion_by_origin",
                       "Our verdicts (columns) against Alive2's (rows), by pair origin (cells: count (row % / origin %))",
                       ["origin", "Alive2 \\ ours", "total", *ours_cols])
        for orig in [o for o in origin_order if o != "all"]:
            _add_confusion_rows(t_orig, origin_cells[orig], prefix=(orig,))
        tables.append(t_orig)
        write_jsonl(out / "refinement-triage.jsonl", triage)

    # T7: triage (dt triage) ----------------------------------------------------------------------
    tl = list(read_jsonl(out / "triage-llubi.jsonl"))
    if tl and ll:
        from .triage import CLASSES
        from . import triage_rules as TR
        n_match = Counter(r.get("source") or "?" for r in ll if r["verdict"] == "match")
        srcs = sorted({r.get("source") or "?" for r in ll})
        t = Table("triage_llubi_classes", "Every llubi run by triage class and case source (runs)",
                  ["class", *srcs, "total"])
        c2 = Counter(((r.get("source") or "?"), r["class"]) for r in tl)
        t.add("match", *[n_match[s_] for s_ in srcs], sum(n_match.values()))
        for cl in CLASSES:
            row = [c2[(s_, cl)] for s_ in srcs]
            if sum(row):
                t.add(cl, *row, sum(row))
        tables.append(t)
        # agreement: raw (byte-exact), modulo output format, and semantic
        tot = Counter(r["class"] for r in tl)
        comparable = len([r for r in ll if r["verdict"] in ("match", "mismatch")])
        m = n_match.total() if hasattr(n_match, "total") else sum(n_match.values())
        sem = tot["ours-semantic-bug"] + tot["oracle-bug"] + tot["spec-gap"] + tot["untriaged"]
        t = Table("llubi_agreement", "Agreement with llubi over comparable runs (both executed the module)",
                  ["measure", "runs", "of comparable", "rate"])
        fmt = tot["ours-trace-format"]
        t.add("byte-exact match", m, comparable, _pct(m, comparable))
        t.add("match modulo output format (P*)", m + fmt, comparable, _pct(m + fmt, comparable))
        t.add("semantic divergence (B*, oracle bugs, spec gaps, untriaged)", sem, comparable, _pct(sem, comparable))
        tables.append(t)
        # per bug: runs, distinct cases, distinct units (a unit and its mutants count once)
        rule_doc = {r.id: r.root_cause for r in TR.LLUBI_RULES}
        rule_doc.update({f"normalized:{n.id}": n.doc for n in TR.NORMALIZERS})
        bug_doc = {n.bug: n.doc for n in TR.NORMALIZERS}
        bug_doc.update({r.bug: r.root_cause for r in TR.LLUBI_RULES if r.bug})
        per: dict[str, list] = defaultdict(list)
        for r in tl:
            bugs = r.get("bug") or []
            for b in ([bugs] if isinstance(bugs, str) else bugs):
                per[b].append(r)
        tr_ = [json_row for json_row in read_jsonl(out / "triage-refinement.jsonl")]
        t = Table("triage_bugs", "Confirmed bugs (difftest/BUGS.md): llubi runs, distinct cases and distinct units affected, refinement pairs",
                  ["bug", "class", "llubi runs", "cases", "units", "refinement pairs"])
        for b in sorted(set(per) | {r.get("bug") for r in tr_ if r.get("bug")}, key=lambda x: (x[0], int(x[1:]) if x[1:].isdigit() else 0)):
            rs = per.get(b, [])
            cls = Counter(r["class"] for r in rs).most_common(1)[0][0] if rs else "ours-semantic-bug"
            t.add(b, cls, len(rs), len({r["case"] for r in rs}), len({r.get("unit") for r in rs}),
                  sum(1 for r in tr_ if r.get("bug") == b))
        tables.append(t)
        t = Table("triage_rules", "Runs per triage rule (llubi)", ["rule", "class", "runs", "cases"])
        byrule: dict[tuple, set] = defaultdict(set)
        nrule: Counter = Counter()
        for r in tl:
            k = (r.get("rule") if not str(r.get("rule")).startswith("parser:") else "parser (see ours_unsupported)", r["class"])
            nrule[k] += 1
            byrule[k].add(r["case"])
        for k, n in nrule.most_common():
            t.add(k[0], k[1], n, len(byrule[k]))
        tables.append(t)
        t = Table("ours_unsupported", "Features our parser rejects (llubi accepts), by feature family (top 30 by distinct cases)",
                  ["feature", "runs", "cases"])
        uk: dict[str, set] = defaultdict(set)
        un: Counter = Counter()
        for r in tl:
            if r["class"] == "ours-unsupported" and str(r.get("rule")).startswith("parser:"):
                k = TR.unsupported_family(r.get("message", ""))
                un[k] += 1
                uk[k].add(r["case"])
        for k, _ in sorted(uk.items(), key=lambda x: -len(x[1]))[:30]:
            t.add(k, un[k], len(uk[k]))
        tables.append(t)
        import re as _re
        t = Table("oracle_unsupported", "Instructions llubi does not execute (we do), top 30 by distinct cases",
                  ["instruction", "runs", "cases"])
        ok: dict[str, set] = defaultdict(set)
        on: Counter = Counter()
        for r in tl:
            if r["class"] == "oracle-unsupported":
                line = r.get("llubi_line", "")
                mm = _re.search(r"call [^@]*@([-\w.$]+)", line) or _re.search(r"=\s*(\w+)|^\s*Unrecognized instruction:\s+(\w+)", line)
                k = (mm.group(1) or (mm.group(2) if mm.lastindex and mm.lastindex > 1 else "?")) if mm else "?"
                k = _re.sub(r"\.(p\d+|[vi]\d+|f\d+|nxv\d+\w*|v\d+\w+)+$", "", k) if k.startswith("llvm.") else k
                on[k] += 1
                ok[k].add(r["case"])
        for k, _ in sorted(ok.items(), key=lambda x: -len(x[1]))[:30]:
            t.add(k, on[k], len(ok[k]))
        tables.append(t)
    trf = list(read_jsonl(out / "triage-refinement.jsonl"))
    if trf:
        t = Table("triage_refinement", "Refinement disagreements with Alive2 by triage class",
                  ["class", "rule", "bug", "pairs"])
        for (cl, ru, bu), n in sorted(Counter((r["class"], r.get("rule"), r.get("bug")) for r in trf).items(), key=lambda x: -x[1]):
            t.add(cl, ru, bu or "", n)
        tables.append(t)

    # T8: proof coverage by feature ------------------------------------------------------------
    if le and al:
        units = {u["id"]: u for u in read_jsonl(work / "corpus" / "units.jsonl")}
        muts = {m["id"]: m for m in read_jsonl(work / "mutants" / "mutants.jsonl")}
        def feats(p: dict) -> list[str]:
            par = p.get("parent") or {}
            src = muts.get(par.get("mutant")) or units.get(par.get("unit")) or {}
            return (src.get("features") or {}).get("categories") or []
        scope = {r["pair"]: bool(r.get("static_scope")) for r in le if r["obligation"] == "prove"}
        t = Table("refinement_by_feature", "Proof and disproof rates by feature class (pairs within the function-level statement, i.e. no calls to non-intrinsics or globals)",
                  ["feature", "Alive2 correct", "proved", "rate", "Alive2 incorrect", "disproved", "rate"])
        acc: dict[str, Counter] = defaultdict(Counter)
        for pid, os_ in obls.items():
            a = alive.get(pid)
            if not a or scope.get(pid) or pid not in pairs:
                continue
            ov = our_verdict(os_)
            for f in feats(pairs[pid]) + ["all"]:
                acc[f][(a["verdict"], ov)] += 1
        for f in sorted(acc, key=lambda x: (x != "all", x)):
            c = acc[f]
            nc = sum(v for (av, _), v in c.items() if av == "correct")
            ni = sum(v for (av, _), v in c.items() if av == "incorrect")
            t.add(f, nc, c[("correct", "proved")], _pct(c[("correct", "proved")], nc),
                  ni, c[("incorrect", "disproved")], _pct(c[("incorrect", "disproved")], ni))
        tables.append(t)

    # T6: cost ----------------------------------------------------------------------------------
    cost = Table("cost", "Wall-clock time per check (seconds)", ["tool", "checks", "median", "p90", "max"])
    for name, xs in (("llubi", [r["llubi"]["wall_s"] for r in ll]), ("ours (llubi frontend)", [r["ours"]["wall_s"] for r in ll]),
                     ("alive-tv", [r["wall_s"] for r in al]), ("ours (Lean obligations)", [r["wall_s"] for r in le if "wall_s" in r])):
        if xs:
            xs = sorted(xs)
            cost.add(name, len(xs), f"{statistics.median(xs):.3f}", f"{xs[int(0.9 * (len(xs) - 1))]:.3f}", f"{xs[-1]:.3f}")
    if cost.rows:
        tables.append(cost)

    paths: list[Path] = []
    for t in tables:
        paths += t.write(out)
    md = out / "summary.md"
    md.write_text("# Differential testing summary\n\n" + "\n".join(t.markdown() for t in tables))
    paths.append(md)
    return paths
