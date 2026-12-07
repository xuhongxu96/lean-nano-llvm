#!/usr/bin/env python3
"""Reconstruct a local difftest working directory (`dtwork/`) from the Hugging Face
Parquet dataset (`xuhongxu96/lean-nano-llvm-benchmark`) or a local checkout of it.

Examples:
  # Materialize only the benchmark inputs (corpus, mutants, pairs, cases)
  uv run --with pyarrow --with huggingface_hub python3 scripts/materialize_work.py --out dtwork --stages inputs

  # Materialize inputs plus all differential-testing results and triage records
  uv run --with pyarrow --with huggingface_hub python3 scripts/materialize_work.py --out dtwork --stages all

  # Read from an already-downloaded directory
  uv run --with pyarrow python3 scripts/materialize_work.py --local-dir ./hf_bench --out dtwork --stages all
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Iterator

import pyarrow.parquet as pq

sys.set_int_max_str_digits(0)

DEFAULT_REPO_ID = "xuhongxu96/lean-nano-llvm-benchmark"

INPUT_PATTERNS = [
    "provenance.json",
    "data/corpus/**",
    "data/mutants/**",
    "data/pairs/**",
    "data/cases/**",
]

ALL_PATTERNS = [
    *INPUT_PATTERNS,
    "data/results/**",
    "data/triage/**",
]


def _iter_parquet_rows(root: Path, rel_glob: str, limit: int | None = None) -> Iterator[dict[str, Any]]:
    files = sorted(root.glob(rel_glob))
    if not files:
        raise FileNotFoundError(f"no parquet files matched {rel_glob!r} under {root}")
    emitted = 0
    for f in files:
        pf = pq.ParquetFile(f)
        for batch in pf.iter_batches(batch_size=4096):
            for row in batch.to_pylist():
                yield row
                emitted += 1
                if limit is not None and emitted >= limit:
                    return


def _write_jsonl(path: Path, rows: Iterator[dict[str, Any]]) -> int:
    path.parent.mkdir(parents=True, exist_ok=True)
    n = 0
    with path.open("w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n")
            n += 1
    return n


def _write_ir(path: Path, text: str | None) -> None:
    if text is None:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def materialize_corpus(src: Path, out: Path, limit: int | None) -> dict[str, int]:
    cdir = out / "corpus"

    def gen_units() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/corpus/units/train-*.parquet", limit):
            _write_ir(cdir / r["path"], r["ir_text"])
            origin: dict[str, Any] = {"file": r["origin_file"]}
            if r["origin_function"] is not None:
                origin["function"] = r["origin_function"]
            feat: dict[str, Any] = {
                "blocks": r["blocks"],
                "categories": r["categories"],
                "instructions": r["instructions"],
                "int_widths": r["int_widths"],
                "intrinsics": r["intrinsics"],
                "opcodes": json.loads(r["opcodes_json"]) if r["opcodes_json"] else {},
            }
            rec: dict[str, Any] = {
                "id": r["id"],
                "kind": r["kind"],
                "source": r["source"],
                "origin": origin,
                "path": r["path"],
                "text_sha256": r["text_sha256"],
                "structural_sha256": r["structural_sha256"],
                "features": feat,
            }
            if r["function"] is not None:
                rec["function"] = r["function"]
            if r["entry"] is not None:
                rec["entry"] = r["entry"]
            if r["pipelines"] is not None:
                rec["pipelines"] = r["pipelines"]
            if r["run_lines"] is not None:
                rec["run_lines"] = r["run_lines"]
            if r["alive2_test_args"] is not None:
                rec["alive2_test_args"] = r["alive2_test_args"]
            if r["xfail"] is not None:
                rec["xfail"] = r["xfail"]
            if r["expected_verdict"] is not None:
                rec["expected"] = {
                    "verdict": r["expected_verdict"],
                    "error": r["expected_error"],
                }
            yield rec

    def gen_rejected() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/corpus/rejected/train-*.parquet", limit):
            origin: dict[str, Any] = {"file": r["origin_file"]}
            if r["origin_function"] is not None:
                origin["function"] = r["origin_function"]
            yield {
                "source": r["source"],
                "origin": origin,
                "reason": r["reason"],
                "detail": r["detail"],
            }

    def gen_duplicates() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/corpus/duplicates/train-*.parquet", limit):
            origin: dict[str, Any] = {"file": r["origin_file"]}
            if r["origin_function"] is not None:
                origin["function"] = r["origin_function"]
            yield {
                "source": r["source"],
                "origin": origin,
                "dup_of": r["dup_of"],
            }

    return {
        "corpus/units": _write_jsonl(cdir / "units.jsonl", gen_units()),
        "corpus/rejected": _write_jsonl(cdir / "rejected.jsonl", gen_rejected()),
        "corpus/duplicates": _write_jsonl(cdir / "duplicates.jsonl", gen_duplicates()),
    }


def materialize_mutants(src: Path, out: Path, limit: int | None) -> dict[str, int]:
    mdir = out / "mutants"

    def gen() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/mutants/train-*.parquet", limit):
            if r["path"] is not None:
                _write_ir(mdir / r["path"], r["ir_text"])
            yield {
                "id": r["id"],
                "parent": r["parent"],
                "parent_kind": r["parent_kind"],
                "function": r["function"],
                "order": r["order"],
                "index": r["index"],
                "global_seed": r["global_seed"],
                "seed": r["seed"],
                "status": r["status"],
                "detail": r["detail"],
                "path": r["path"],
                "features": {"categories": r["categories"]},
                "sites": r["sites"],
            }

    return {"mutants": _write_jsonl(mdir / "mutants.jsonl", gen())}


def materialize_pairs(src: Path, out: Path, limit: int | None) -> dict[str, int]:
    pdir = out / "pairs"

    def gen_pairs() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/pairs/pairs/train-*.parquet", limit):
            if r["src_path"] is not None:
                _write_ir(pdir / r["src_path"], r["src_ir"])
            if r["tgt_path"] is not None:
                _write_ir(pdir / r["tgt_path"], r["tgt_ir"])
            parent: dict[str, Any] = {"unit": r["parent_unit"]}
            if r["parent_mutant"] is not None:
                parent["mutant"] = r["parent_mutant"]
            rec: dict[str, Any] = {
                "id": r["id"],
                "origin": r["origin"],
                "parent": parent,
                "single_file": r["single_file"],
                "src_fn": r["src_fn"],
                "src_path": r["src_path"],
                "tgt_fn": r["tgt_fn"],
                "tgt_path": r["tgt_path"],
            }
            if r["pipeline"] is not None:
                rec["pipeline"] = r["pipeline"]
            if r["alive2_test_args"] is not None:
                rec["alive2_test_args"] = r["alive2_test_args"]
            if r["expected_verdict"] is not None:
                rec["expected"] = {
                    "verdict": r["expected_verdict"],
                    "error": r["expected_error"],
                }
            yield rec

    def gen_skipped() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/pairs/skipped/train-*.parquet", limit):
            rec: dict[str, Any] = {"origin": r["origin"], "status": r["status"]}
            if r["unit"] is not None:
                rec["unit"] = r["unit"]
            if r["pair"] is not None:
                rec["pair"] = r["pair"]
            yield rec

    return {
        "pairs": _write_jsonl(pdir / "pairs.jsonl", gen_pairs()),
        "pairs/skipped": _write_jsonl(pdir / "skipped.jsonl", gen_skipped()),
    }


def materialize_cases(src: Path, out: Path, limit: int | None) -> dict[str, int]:
    cdir = out / "cases"
    written_paths: set[str] = set()

    def gen_cases() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/cases/cases/train-*.parquet", limit):
            p = r["path"]
            if p not in written_paths:
                _write_ir(cdir / p, r["ir_text"])
                written_paths.add(p)
            rec: dict[str, Any] = {
                "id": r["id"],
                "subject": r["subject"],
                "unit": r["unit"],
                "source": r["source"],
                "entry": r["entry"],
                "args": r["args"],
                "args_seed": r["args_seed"],
                "path": p,
                "features": {"categories": r["categories"]},
            }
            if r["mutant"] is not None:
                rec["mutant"] = r["mutant"]
            yield rec

    def gen_not_exec() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/cases/not_executable/train-*.parquet", limit):
            rec: dict[str, Any] = {
                "subject": r["subject"],
                "unit": r["unit"],
                "source": r["source"],
                "reason": r["reason"],
            }
            if r["mutant"] is not None:
                rec["mutant"] = r["mutant"]
            if r["detail"] is not None:
                rec["detail"] = r["detail"]
            yield rec

    return {
        "cases": _write_jsonl(cdir / "cases.jsonl", gen_cases()),
        "cases/not_executable": _write_jsonl(cdir / "not-executable.jsonl", gen_not_exec()),
    }


def _reconstruct_alive2_row(r: dict[str, Any]) -> dict[str, Any]:
    rec: dict[str, Any] = {
        "pair": r["pair"],
        "origin": r["origin"],
        "config": r["config"],
        "verdict": r["verdict"],
        "exit": r["exit"],
        "wall_s": r["wall_s"],
        "pair_sha256": r["pair_sha256"],
        "args": r["args"],
        "output": r["output"],
    }
    for k in ("syntactic_eq", "unique", "summary", "error", "error_kind", "reason", "note",
              "approximations", "counterexample_complete"):
        if r[k] is not None:
            rec[k] = r[k]
    if r["counterexample_json"] is not None:
        rec["counterexample"] = json.loads(r["counterexample_json"])
    return rec


def materialize_results_and_triage(src: Path, out: Path, limit: int | None) -> dict[str, int]:
    rdir = out / "results"
    repdir = out / "report"

    def gen_alive2(rel_glob: str) -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, rel_glob, limit):
            yield _reconstruct_alive2_row(r)

    def gen_lean() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/results/lean/train-*.parquet", limit):
            rec: dict[str, Any] = {
                "run_id": r["run_id"],
                "pair": r["pair"],
                "origin": r["origin"],
                "obligation": r["obligation"],
                "status": r["status"],
                "calls": r["calls"],
                "globals": r["globals"],
                "static_scope": r["static_scope"],
                "witness": r["witness"],
            }
            for k in ("mode", "wall_s", "message", "file", "batch", "batch_size"):
                if r[k] is not None:
                    rec[k] = r[k]
            if r["batch_fallback_json"] is not None:
                rec["batch_fallback"] = json.loads(r["batch_fallback_json"])
            yield rec

    def _side_dict(r: dict[str, Any], pfx: str) -> dict[str, Any]:
        d: dict[str, Any] = {
            "exit": r[f"{pfx}_exit"],
            "timeout": r[f"{pfx}_timeout"],
            "wall_s": r[f"{pfx}_wall_s"],
            "stderr_lines": r[f"{pfx}_stderr_lines"],
            "stdout_sha256": r[f"{pfx}_stdout_sha256"],
            "stderr_sha256": r[f"{pfx}_stderr_sha256"],
        }
        if r[f"{pfx}_truncated"] is not None:
            d["truncated"] = r[f"{pfx}_truncated"]
        if r[f"{pfx}_stdout"] is not None:
            d["stdout"] = r[f"{pfx}_stdout"]
        if r[f"{pfx}_stderr"] is not None:
            d["stderr"] = r[f"{pfx}_stderr"]
        return d

    def gen_llubi() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/results/llubi/train-*.parquet", limit):
            detail: dict[str, Any] = {}
            for dk, col in (
                ("channel", "detail_channel"),
                ("first_diff_line", "detail_first_diff_line"),
                ("message", "detail_message"),
                ("signal", "detail_signal"),
                ("timeout_side", "detail_timeout_side"),
            ):
                if r[col] is not None:
                    detail[dk] = r[col]
            yield {
                "run_id": r["run_id"],
                "case": r["case"],
                "subject": r["subject"],
                "unit": r["unit"],
                "mutant": r["mutant"],
                "source": r["source"],
                "seed": r["seed"],
                "verdict": r["verdict"],
                "categories": r["categories"],
                "options": r["options"],
                "module_sha256": r["module_sha256"],
                "detail": detail,
                "llubi": _side_dict(r, "llubi"),
                "ours": _side_dict(r, "ours"),
            }

    def gen_triage_llubi() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/triage/llubi/train-*.parquet", limit):
            rec: dict[str, Any] = {
                "run_id": r["run_id"],
                "case": r["case"],
                "subject": r["subject"],
                "unit": r["unit"],
                "mutant": r["mutant"],
                "source": r["source"],
                "verdict": r["verdict"],
                "categories": r["categories"],
                "class": r["class"],
                "rule": r["rule"],
            }
            bugs = r["bugs"]
            if bugs:
                rule = str(r["rule"] or "")
                rec["bug"] = bugs[0] if (len(bugs) == 1 and not rule.startswith("normalized:")) else bugs
            for k in ("first_diff_line", "llubi_line", "ours_line", "llubi_context", "ours_context", "message"):
                if r[k] is not None:
                    rec[k] = r[k]
            if r["timeout_side"] is not None:
                rec["detail"] = {"timeout_side": r["timeout_side"]}
            yield rec

    def gen_triage_refinement() -> Iterator[dict[str, Any]]:
        for r in _iter_parquet_rows(src, "data/triage/refinement/train-*.parquet", limit):
            rec: dict[str, Any] = {
                "pair": r["pair"],
                "origin": r["origin"],
                "alive2": r["alive2"],
                "ours": r["ours"],
                "class": r["triage_class"],
                "rule": r["rule"],
                "bug": r["bug"],
            }
            if r["root_cause"] is not None:
                rec["root_cause"] = r["root_cause"]
            yield rec

    return {
        "results/alive2-no-undef-input": _write_jsonl(
            rdir / "alive2-no-undef-input.jsonl", gen_alive2("data/results/alive2_no_undef/train-*.parquet")
        ),
        "results/alive2-test-args": _write_jsonl(
            rdir / "alive2-test-args.jsonl", gen_alive2("data/results/alive2_test_args/train-*.parquet")
        ),
        "results/lean": _write_jsonl(rdir / "lean.jsonl", gen_lean()),
        "results/llubi": _write_jsonl(rdir / "llubi.jsonl", gen_llubi()),
        "report/triage-llubi": _write_jsonl(repdir / "triage-llubi.jsonl", gen_triage_llubi()),
        "report/triage-refinement": _write_jsonl(repdir / "triage-refinement.jsonl", gen_triage_refinement()),
    }


def materialize_metadata(src: Path, out: Path) -> None:
    prov_path = src / "provenance.json"
    if not prov_path.exists():
        return
    prov = json.loads(prov_path.read_text(encoding="utf-8"))
    dg = prov.get("dataset_generation") or {}
    meta_map = {
        out / "corpus" / "corpus.json": dg.get("corpus"),
        out / "mutants" / "mutate.json": dg.get("mutate"),
        out / "cases" / "cases.json": dg.get("cases"),
    }
    for dest, obj in meta_map.items():
        if obj is not None:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
    top_prov = {k: v for k, v in prov.items() if k not in ("configs", "dataset_generation", "previous_hf_revision")}
    (out / "provenance.json").write_text(json.dumps(top_prov, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser(description="Materialize difftest work directory from Hugging Face Parquet files.")
    ap.add_argument("--out", required=True, type=Path, help="Output directory (dtwork).")
    ap.add_argument("--stages", choices=("inputs", "all"), default="inputs",
                    help="Which stages to materialize: 'inputs' (corpus, mutants, pairs, cases) or 'all' (also results & triage).")
    ap.add_argument("--local-dir", type=Path, default=None,
                    help="Read from a local copy of the HF dataset instead of downloading.")
    ap.add_argument("--repo-id", default=DEFAULT_REPO_ID, help=f"Hugging Face dataset repo (default: {DEFAULT_REPO_ID}).")
    ap.add_argument("--revision", default=None, help="Optional Hub revision / branch / tag.")
    ap.add_argument("--limit", type=int, default=None, help="Optional row limit per table (for smoke testing).")
    args = ap.parse_args()

    if args.local_dir is not None:
        src = args.local_dir
    else:
        from huggingface_hub import snapshot_download
        patterns = ALL_PATTERNS if args.stages == "all" else INPUT_PATTERNS
        src = Path(snapshot_download(
            repo_id=args.repo_id,
            repo_type="dataset",
            revision=args.revision,
            allow_patterns=patterns,
        ))

    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    materialize_metadata(src, out)

    counts: dict[str, int] = {}
    counts.update(materialize_corpus(src, out, args.limit))
    counts.update(materialize_mutants(src, out, args.limit))
    counts.update(materialize_pairs(src, out, args.limit))
    counts.update(materialize_cases(src, out, args.limit))
    if args.stages == "all":
        counts.update(materialize_results_and_triage(src, out, args.limit))

    print(json.dumps({"out": str(out), "stages": args.stages, "rows": counts}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
