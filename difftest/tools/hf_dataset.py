#!/usr/bin/env python3
"""Manage the Hugging Face dataset repository (`xuhongxu96/lean-nano-llvm-benchmark`):

  export    Export `difftest/work/` (inputs, results, report, provenance) to Zstd-compressed Parquet staging
  verify    Verify Parquet counts, YAML configs, DuckDB report cross-checks, and materializer
  upload    Optionally verify, tag previous revision, upload staging, and prune legacy files
  download  Download and materialize `dtwork/` (via `materialize_work.py`) or raw Parquet files
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

sys.set_int_max_str_digits(0)

TOOLS_DIR = Path(__file__).resolve().parent
DIFFTEST = TOOLS_DIR.parent
REPO = DIFFTEST.parent
sys.path.insert(0, str(DIFFTEST))

DEFAULT_REPO_ID = "xuhongxu96/lean-nano-llvm-benchmark"
DEFAULT_PREVIOUS_TAG = "v20261127-tar-zst"
DEFAULT_PREVIOUS_SHA = "403db570f9b88145cb25fb0aa1f582b1b3979852"


def _default_work() -> Path:
    return Path(os.environ.get("DT_WORK", DIFFTEST / "work"))


def _default_oracles() -> Path:
    return Path(os.environ.get("DT_ORACLES", DIFFTEST / ".oracles"))


def _resolve_hf_bin(explicit: Path | None) -> str:
    if explicit is not None:
        return str(explicit)
    found = shutil.which("hf")
    if found:
        return found
    for cand in (
        Path.home() / ".local" / "bin" / "hf",
        Path.home() / ".hf-cli" / "venv" / "bin" / "hf",
    ):
        if cand.exists():
            return str(cand)
    return "hf"


def _fmt_size(b: int) -> str:
    if b < 1024 * 1024:
        return f"{b / 1024:.1f} KiB"
    return f"{b / (1024 * 1024):.1f} MiB"


def _build_schemas(pa: Any) -> dict[str, tuple[str, Any, str]]:
    alive2_schema = pa.schema([
        ("pair", pa.string()),
        ("origin", pa.string()),
        ("config", pa.string()),
        ("verdict", pa.string()),
        ("exit", pa.int64()),
        ("wall_s", pa.float64()),
        ("pair_sha256", pa.string()),
        ("args", pa.list_(pa.string())),
        ("syntactic_eq", pa.bool_()),
        ("unique", pa.bool_()),
        ("summary", pa.list_(pa.int64())),
        ("error", pa.string()),
        ("error_kind", pa.string()),
        ("reason", pa.string()),
        ("note", pa.string()),
        ("approximations", pa.list_(pa.string())),
        ("counterexample_complete", pa.bool_()),
        ("counterexample_json", pa.string()),
        ("output", pa.string()),
    ])
    return {
        "pairs": (
            "data/pairs/pairs",
            pa.schema([
                ("id", pa.string()),
                ("origin", pa.string()),
                ("parent_unit", pa.string()),
                ("parent_mutant", pa.string()),
                ("src_fn", pa.string()),
                ("tgt_fn", pa.string()),
                ("single_file", pa.bool_()),
                ("pipeline", pa.string()),
                ("alive2_test_args", pa.string()),
                ("expected_verdict", pa.string()),
                ("expected_error", pa.string()),
                ("src_path", pa.string()),
                ("tgt_path", pa.string()),
                ("src_ir", pa.string()),
                ("tgt_ir", pa.string()),
            ]),
            "Refinement pairs (`src`, `tgt`) from Alive2 tests, `opt` translation validation, and mutation, with inlined LLVM IR",
        ),
        "pairs_skipped": (
            "data/pairs/skipped",
            pa.schema([
                ("origin", pa.string()),
                ("status", pa.string()),
                ("unit", pa.string()),
                ("pair", pa.string()),
            ]),
            "Candidate pairs excluded during pair construction (`identity`, `duplicate`, etc.)",
        ),
        "corpus_units": (
            "data/corpus/units",
            pa.schema([
                ("id", pa.string()),
                ("kind", pa.string()),
                ("source", pa.string()),
                ("origin_file", pa.string()),
                ("origin_function", pa.string()),
                ("function", pa.string()),
                ("entry", pa.string()),
                ("path", pa.string()),
                ("text_sha256", pa.string()),
                ("structural_sha256", pa.string()),
                ("pipelines", pa.list_(pa.string())),
                ("run_lines", pa.list_(pa.string())),
                ("alive2_test_args", pa.string()),
                ("xfail", pa.bool_()),
                ("expected_verdict", pa.string()),
                ("expected_error", pa.string()),
                ("blocks", pa.int64()),
                ("instructions", pa.int64()),
                ("categories", pa.list_(pa.string())),
                ("int_widths", pa.list_(pa.int64())),
                ("intrinsics", pa.list_(pa.string())),
                ("opcodes_json", pa.string()),
                ("ir_text", pa.string()),
            ]),
            "Accepted benchmark corpus units (`function`, `program`, `pair`) with structural hashes, features, and inlined IR",
        ),
        "corpus_rejected": (
            "data/corpus/rejected",
            pa.schema([
                ("source", pa.string()),
                ("origin_file", pa.string()),
                ("origin_function", pa.string()),
                ("reason", pa.string()),
                ("detail", pa.string()),
            ]),
            "Candidate corpus units excluded by selection filters (`target-specific`, `parse-or-verify`, etc.)",
        ),
        "corpus_duplicates": (
            "data/corpus/duplicates",
            pa.schema([
                ("source", pa.string()),
                ("origin_file", pa.string()),
                ("origin_function", pa.string()),
                ("dup_of", pa.string()),
            ]),
            "Candidate corpus units deduplicated by alpha-renamed structural SHA-256",
        ),
        "mutants": (
            "data/mutants",
            pa.schema([
                ("id", pa.string()),
                ("parent", pa.string()),
                ("parent_kind", pa.string()),
                ("function", pa.string()),
                ("order", pa.int64()),
                ("index", pa.int64()),
                ("global_seed", pa.int64()),
                ("seed", pa.uint64()),
                ("status", pa.string()),
                ("detail", pa.string()),
                ("path", pa.string()),
                ("categories", pa.list_(pa.string())),
                (
                    "sites",
                    pa.list_(
                        pa.struct([
                            ("operator", pa.string()),
                            ("line", pa.int64()),
                            ("choice", pa.string()),
                            ("before", pa.string()),
                            ("after", pa.string()),
                        ])
                    ),
                ),
                ("ir_text", pa.string()),
            ]),
            "Drawn first-order IR mutants (valid and invalid/noop/duplicate), edit sites, and inlined mutant IR",
        ),
        "cases": (
            "data/cases/cases",
            pa.schema([
                ("id", pa.string()),
                ("subject", pa.string()),
                ("unit", pa.string()),
                ("mutant", pa.string()),
                ("source", pa.string()),
                ("entry", pa.string()),
                ("args", pa.list_(pa.string())),
                ("args_seed", pa.uint64()),
                ("categories", pa.list_(pa.string())),
                ("path", pa.string()),
                ("ir_text", pa.string()),
            ]),
            "Executable `llubi` test cases with synthesized `@__dt_main` drivers, arguments, and inlined IR",
        ),
        "cases_not_executable": (
            "data/cases/not_executable",
            pa.schema([
                ("subject", pa.string()),
                ("unit", pa.string()),
                ("mutant", pa.string()),
                ("source", pa.string()),
                ("reason", pa.string()),
                ("detail", pa.string()),
            ]),
            "Units and mutants skipped by execution driver synthesis (unsupported parameter types/attributes)",
        ),
        "results_refinement": (
            "data/results/refinement",
            pa.schema([
                ("pair", pa.string()),
                ("origin", pa.string()),
                ("unit_source", pa.string()),
                ("unit_id", pa.string()),
                ("mutant_id", pa.string()),
                ("categories", pa.list_(pa.string())),
                ("alive2_verdict", pa.string()),
                ("alive2_error_kind", pa.string()),
                ("alive2_wall_s", pa.float64()),
                ("alive2_test_args_verdict", pa.string()),
                ("alive2_expected_verdict", pa.string()),
                ("ours_verdict", pa.string()),
                ("agreement_class", pa.string()),
                ("prove_status", pa.string()),
                ("disprove_witness_status", pa.string()),
                ("disprove_search_status", pa.string()),
                ("lean_wall_s", pa.float64()),
            ]),
            "Joined per-pair summary comparing Alive2 (`f120035c` + Z3 `5.5.0`) vs Lean (`4.28.0`) verdicts and agreement classes",
        ),
        "results_alive2_no_undef": (
            "data/results/alive2_no_undef",
            alive2_schema,
            "Raw `alive-tv` results (`--disable-undef-input --smt-to=60000`) for all 378,135 pairs",
        ),
        "results_alive2_test_args": (
            "data/results/alive2_test_args",
            alive2_schema,
            "Raw `alive-tv` sanity-check results on the 747 Alive2 tests with each test's own `TEST-ARGS`",
        ),
        "results_lean": (
            "data/results/lean",
            pa.schema([
                ("run_id", pa.string()),
                ("pair", pa.string()),
                ("origin", pa.string()),
                ("obligation", pa.string()),
                ("status", pa.string()),
                ("mode", pa.string()),
                ("wall_s", pa.float64()),
                ("message", pa.string()),
                ("file", pa.string()),
                ("batch", pa.string()),
                ("batch_size", pa.int64()),
                ("batch_fallback_json", pa.string()),
                ("witness", pa.string()),
                ("calls", pa.string()),
                ("globals", pa.string()),
                ("static_scope", pa.list_(pa.string())),
            ]),
            "Per-obligation Lean prover/disprover outcomes (`prove`, `disprove-witness`, `disprove-search`)",
        ),
        "results_llubi": (
            "data/results/llubi",
            pa.schema([
                ("run_id", pa.string()),
                ("case", pa.string()),
                ("subject", pa.string()),
                ("unit", pa.string()),
                ("mutant", pa.string()),
                ("source", pa.string()),
                ("seed", pa.int64()),
                ("verdict", pa.string()),
                ("categories", pa.list_(pa.string())),
                ("options", pa.list_(pa.string())),
                ("module_sha256", pa.string()),
                ("detail_channel", pa.string()),
                ("detail_first_diff_line", pa.int64()),
                ("detail_message", pa.string()),
                ("detail_signal", pa.int64()),
                ("detail_timeout_side", pa.string()),
                ("llubi_exit", pa.int64()),
                ("llubi_timeout", pa.bool_()),
                ("llubi_wall_s", pa.float64()),
                ("llubi_stderr_lines", pa.int64()),
                ("llubi_stdout_sha256", pa.string()),
                ("llubi_stderr_sha256", pa.string()),
                ("llubi_truncated", pa.bool_()),
                ("llubi_stdout", pa.string()),
                ("llubi_stderr", pa.string()),
                ("ours_exit", pa.int64()),
                ("ours_timeout", pa.bool_()),
                ("ours_wall_s", pa.float64()),
                ("ours_stderr_lines", pa.int64()),
                ("ours_stdout_sha256", pa.string()),
                ("ours_stderr_sha256", pa.string()),
                ("ours_truncated", pa.bool_()),
                ("ours_stdout", pa.string()),
                ("ours_stderr", pa.string()),
            ]),
            "Deduplicated differential execution results against LLVM `llubi` across seeds 0 and 1 (2,873,006 runs)",
        ),
        "triage_llubi": (
            "data/triage/llubi",
            pa.schema([
                ("run_id", pa.string()),
                ("case", pa.string()),
                ("subject", pa.string()),
                ("unit", pa.string()),
                ("mutant", pa.string()),
                ("source", pa.string()),
                ("verdict", pa.string()),
                ("categories", pa.list_(pa.string())),
                ("class", pa.string()),
                ("rule", pa.string()),
                ("bugs", pa.list_(pa.string())),
                ("first_diff_line", pa.int64()),
                ("llubi_line", pa.string()),
                ("ours_line", pa.string()),
                ("llubi_context", pa.string()),
                ("ours_context", pa.string()),
                ("message", pa.string()),
                ("timeout_side", pa.string()),
            ]),
            "Automated triage classifications, matched rules, and bug IDs for all non-matching `llubi` runs",
        ),
        "triage_refinement": (
            "data/triage/refinement",
            pa.schema([
                ("pair", pa.string()),
                ("origin", pa.string()),
                ("alive2", pa.string()),
                ("ours", pa.string()),
                ("agreement_class", pa.string()),
                ("triage_class", pa.string()),
                ("rule", pa.string()),
                ("bug", pa.string()),
                ("root_cause", pa.string()),
                ("alive2_error", pa.string()),
                ("obligations_json", pa.string()),
            ]),
            "Refinement disagreements between Lean and Alive2 with obligation diagnostics",
        ),
    }


class _ShardedParquetWriter:
    """Stream dicts to Zstd-compressed Parquet shards bounded by file size and string offsets."""

    def __init__(
        self,
        pa: Any,
        pq: Any,
        out_dir: Path,
        rel_dir: str,
        schema: Any,
        *,
        max_shard_bytes: int,
        batch_rows: int = 16384,
        max_batch_str_bytes: int = 256 * 1024 * 1024,
        compression_level: int = 6,
    ) -> None:
        self.pa = pa
        self.pq = pq
        self.out_dir = out_dir
        self.rel_dir = rel_dir
        self.schema = schema
        self.field_names = schema.names
        self.max_shard_bytes = max_shard_bytes
        self.batch_rows = batch_rows
        self.max_batch_str_bytes = max_batch_str_bytes
        self.compression_level = compression_level

        self.out_dir.mkdir(parents=True, exist_ok=True)
        self.cols: dict[str, list[Any]] = {name: [] for name in self.field_names}
        self.buf_rows = 0
        self.buf_str_bytes = 0
        self.total_rows = 0
        self.tmp_paths: list[Path] = []
        self.writer: Any = None
        self.current_tmp: Path | None = None

    def _open_shard(self) -> None:
        idx = len(self.tmp_paths)
        p = self.out_dir / f".tmp-{idx:05d}.parquet"
        self.tmp_paths.append(p)
        self.current_tmp = p
        self.writer = self.pq.ParquetWriter(
            p,
            self.schema,
            compression="zstd",
            compression_level=self.compression_level,
            write_statistics=True,
        )

    def _close_shard(self) -> None:
        if self.writer is not None:
            self.writer.close()
            self.writer = None

    def _flush(self) -> None:
        if self.buf_rows == 0 and self.tmp_paths:
            return
        if self.writer is None:
            self._open_shard()
        table = self.pa.Table.from_pydict(self.cols, schema=self.schema)
        self.writer.write_table(table)
        for name in self.field_names:
            self.cols[name].clear()
        self.buf_rows = 0
        self.buf_str_bytes = 0
        assert self.current_tmp is not None
        if self.current_tmp.stat().st_size >= self.max_shard_bytes:
            self._close_shard()

    def append(self, row: dict[str, Any]) -> None:
        str_bytes = 0
        for name in self.field_names:
            val = row.get(name)
            self.cols[name].append(val)
            if isinstance(val, str):
                str_bytes += len(val)
            elif isinstance(val, list) and val and isinstance(val[0], str):
                str_bytes += sum(len(s) for s in val)
        self.buf_rows += 1
        self.buf_str_bytes += str_bytes
        self.total_rows += 1
        if self.buf_rows >= self.batch_rows or self.buf_str_bytes >= self.max_batch_str_bytes:
            self._flush()

    def finish(self) -> dict[str, Any]:
        if self.buf_rows > 0 or not self.tmp_paths:
            self._flush()
        self._close_shard()

        n = len(self.tmp_paths)
        files_meta = []
        for i, tmp in enumerate(self.tmp_paths):
            final_name = f"train-{i:05d}-of-{n:05d}.parquet"
            final_path = self.out_dir / final_name
            tmp.rename(final_path)
            sz = final_path.stat().st_size
            h = hashlib.sha256()
            with final_path.open("rb") as fh:
                for chunk in iter(lambda: fh.read(1024 * 1024), b""):
                    h.update(chunk)
            files_meta.append({
                "path": f"{self.rel_dir}/{final_name}",
                "bytes": sz,
                "sha256": h.hexdigest(),
            })
        return {
            "rows": self.total_rows,
            "shards": n,
            "bytes": sum(f["bytes"] for f in files_meta),
            "files": files_meta,
        }


def _extract_md_section(summary_text: str, heading: str) -> str:
    marker = f"### {heading}"
    idx = summary_text.find(marker)
    if idx < 0:
        raise KeyError(f"missing section {marker!r} in summary.md")
    nxt = summary_text.find("\n### ", idx + len(marker))
    return summary_text[idx:nxt].strip() if nxt >= 0 else summary_text[idx:].strip()


def cmd_export(args: argparse.Namespace) -> int:
    import pyarrow as pa
    import pyarrow.parquet as pq
    from dt.common import read_jsonl, read_results
    from dt.report import COMPARISON, alive2_expectation, our_verdict

    work: Path = args.work
    report_dir: Path = args.report_dir if args.report_dir is not None else work / "report"
    provenance_path: Path = args.provenance if args.provenance is not None else work / "provenance.json"
    staging: Path = args.staging if args.staging is not None else work / "_hf_staging"
    alive2_src: Path = args.alive2_src
    max_shard_bytes = args.max_shard_mb * 1024 * 1024

    materialize_src = TOOLS_DIR / "materialize_work.py"
    if not materialize_src.exists():
        raise FileNotFoundError(f"missing sibling tool {materialize_src}")

    schemas = _build_schemas(pa)

    def make_writer(cfg: str) -> _ShardedParquetWriter:
        rel_dir, schema, _ = schemas[cfg]
        return _ShardedParquetWriter(
            pa, pq, staging / rel_dir, rel_dir, schema, max_shard_bytes=max_shard_bytes
        )

    t0 = time.monotonic()
    if staging.exists():
        print(f"Removing existing staging directory {staging}...", flush=True)
        shutil.rmtree(staging)
    staging.mkdir(parents=True, exist_ok=True)

    manifest: dict[str, dict[str, Any]] = {}

    # 1. Corpus
    print("[1/5] Exporting corpus...", flush=True)
    units_meta: dict[str, dict[str, Any]] = {}
    cbase = work / "corpus"
    w_units = make_writer("corpus_units")
    for r in read_jsonl(cbase / "units.jsonl"):
        ir_text = (cbase / r["path"]).read_text(encoding="utf-8")
        origin = r.get("origin") or {}
        exp = r.get("expected") or {}
        feat = r.get("features") or {}
        uid = r["id"]
        units_meta[uid] = {
            "source": r["source"],
            "origin": origin,
            "categories": feat.get("categories") or [],
            "xfail": r.get("xfail"),
            "expected": r.get("expected"),
        }
        w_units.append({
            "id": uid,
            "kind": r["kind"],
            "source": r["source"],
            "origin_file": origin.get("file"),
            "origin_function": origin.get("function"),
            "function": r.get("function"),
            "entry": r.get("entry"),
            "path": r["path"],
            "text_sha256": r["text_sha256"],
            "structural_sha256": r["structural_sha256"],
            "pipelines": r.get("pipelines"),
            "run_lines": r.get("run_lines"),
            "alive2_test_args": r.get("alive2_test_args"),
            "xfail": r.get("xfail"),
            "expected_verdict": exp.get("verdict") if exp else None,
            "expected_error": exp.get("error") if exp else None,
            "blocks": feat.get("blocks"),
            "instructions": feat.get("instructions"),
            "categories": feat.get("categories") or [],
            "int_widths": feat.get("int_widths") or [],
            "intrinsics": feat.get("intrinsics") or [],
            "opcodes_json": json.dumps(feat["opcodes"], sort_keys=True) if "opcodes" in feat else None,
            "ir_text": ir_text,
        })
    manifest["corpus_units"] = w_units.finish()

    w_rej = make_writer("corpus_rejected")
    for r in read_jsonl(cbase / "rejected.jsonl"):
        origin = r.get("origin") or {}
        w_rej.append({
            "source": r["source"],
            "origin_file": origin.get("file"),
            "origin_function": origin.get("function"),
            "reason": r["reason"],
            "detail": r["detail"],
        })
    manifest["corpus_rejected"] = w_rej.finish()

    w_dup = make_writer("corpus_duplicates")
    for r in read_jsonl(cbase / "duplicates.jsonl"):
        origin = r.get("origin") or {}
        w_dup.append({
            "source": r["source"],
            "origin_file": origin.get("file"),
            "origin_function": origin.get("function"),
            "dup_of": r["dup_of"],
        })
    manifest["corpus_duplicates"] = w_dup.finish()

    # 2. Mutants
    print("[2/5] Exporting mutants...", flush=True)
    mbase = work / "mutants"
    mut_cats: dict[str, list[str]] = {}
    n_valid_mutants = 0
    w_mut = make_writer("mutants")
    for r in read_jsonl(mbase / "mutants.jsonl"):
        p = r.get("path")
        if r.get("status") == "ok":
            n_valid_mutants += 1
        ir_text = (mbase / p).read_text(encoding="utf-8") if p else None
        cats = (r.get("features") or {}).get("categories") or []
        mut_cats[r["id"]] = cats
        sites = [
            {
                "operator": s.get("operator"),
                "line": s.get("line"),
                "choice": s.get("choice"),
                "before": s.get("before"),
                "after": s.get("after"),
            }
            for s in (r.get("sites") or [])
        ]
        w_mut.append({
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
            "path": p,
            "categories": cats,
            "sites": sites,
            "ir_text": ir_text,
        })
    manifest["mutants"] = w_mut.finish()

    # 3. Pairs
    print("[3/5] Exporting pairs...", flush=True)
    pbase = work / "pairs"
    pairs_meta: dict[str, dict[str, Any]] = {}
    w_pairs = make_writer("pairs")
    for r in read_jsonl(pbase / "pairs.jsonl"):
        parent = r.get("parent") or {}
        exp = r.get("expected") or {}
        src_p = r.get("src_path")
        tgt_p = r.get("tgt_path")
        src_ir = (pbase / src_p).read_text(encoding="utf-8") if src_p else None
        tgt_ir = (pbase / tgt_p).read_text(encoding="utf-8") if tgt_p else None
        pid = r["id"]
        pairs_meta[pid] = {
            "id": pid,
            "origin": r["origin"],
            "parent": parent,
            "expected": r.get("expected"),
        }
        w_pairs.append({
            "id": pid,
            "origin": r["origin"],
            "parent_unit": parent.get("unit"),
            "parent_mutant": parent.get("mutant"),
            "src_fn": r["src_fn"],
            "tgt_fn": r["tgt_fn"],
            "single_file": r["single_file"],
            "pipeline": r.get("pipeline"),
            "alive2_test_args": r.get("alive2_test_args"),
            "expected_verdict": exp.get("verdict") if exp else None,
            "expected_error": exp.get("error") if exp else None,
            "src_path": src_p,
            "tgt_path": tgt_p,
            "src_ir": src_ir,
            "tgt_ir": tgt_ir,
        })
    manifest["pairs"] = w_pairs.finish()

    w_skip = make_writer("pairs_skipped")
    for r in read_jsonl(pbase / "skipped.jsonl"):
        w_skip.append({
            "origin": r["origin"],
            "status": r["status"],
            "unit": r.get("unit"),
            "pair": r.get("pair"),
        })
    manifest["pairs_skipped"] = w_skip.finish()

    # 4. Cases
    print("[4/5] Exporting cases...", flush=True)
    c_dir = work / "cases"
    w_cases = make_writer("cases")
    last_path: str | None = None
    last_ir: str | None = None
    for r in read_jsonl(c_dir / "cases.jsonl"):
        p = r["path"]
        if p != last_path:
            last_path = p
            last_ir = (c_dir / p).read_text(encoding="utf-8")
        w_cases.append({
            "id": r["id"],
            "subject": r["subject"],
            "unit": r["unit"],
            "mutant": r.get("mutant"),
            "source": r["source"],
            "entry": r["entry"],
            "args": r.get("args"),
            "args_seed": r.get("args_seed"),
            "categories": (r.get("features") or {}).get("categories") or [],
            "path": p,
            "ir_text": last_ir,
        })
    manifest["cases"] = w_cases.finish()

    w_ne = make_writer("cases_not_executable")
    for r in read_jsonl(c_dir / "not-executable.jsonl"):
        w_ne.append({
            "subject": r["subject"],
            "unit": r["unit"],
            "mutant": r.get("mutant"),
            "source": r["source"],
            "reason": r["reason"],
            "detail": r.get("detail"),
        })
    manifest["cases_not_executable"] = w_ne.finish()

    # 5. Results & Triage
    print("[5/5] Exporting results & triage...", flush=True)

    def export_alive2(cfg: str, src_jsonl: Path) -> dict[str, dict[str, Any]]:
        w = make_writer(cfg)
        meta: dict[str, dict[str, Any]] = {}
        for r in read_results(src_jsonl, key="pair"):
            meta[r["pair"]] = {
                "verdict": r["verdict"],
                "error_kind": r.get("error_kind"),
                "wall_s": r.get("wall_s"),
            }
            has_ce = "counterexample" in r and r["counterexample"] is not None
            w.append({
                "pair": r["pair"],
                "origin": r["origin"],
                "config": r["config"],
                "verdict": r["verdict"],
                "exit": r.get("exit"),
                "wall_s": r.get("wall_s"),
                "pair_sha256": r["pair_sha256"],
                "args": r.get("args"),
                "syntactic_eq": r.get("syntactic_eq"),
                "unique": r.get("unique"),
                "summary": r.get("summary"),
                "error": r.get("error"),
                "error_kind": r.get("error_kind"),
                "reason": r.get("reason"),
                "note": r.get("note"),
                "approximations": r.get("approximations"),
                "counterexample_complete": r.get("counterexample_complete"),
                "counterexample_json": json.dumps(r["counterexample"], sort_keys=True, ensure_ascii=False)
                if has_ce
                else None,
                "output": r.get("output"),
            })
        manifest[cfg] = w.finish()
        return meta

    a2_nu = export_alive2("results_alive2_no_undef", work / "results" / "alive2-no-undef-input.jsonl")
    a2_ta = export_alive2("results_alive2_test_args", work / "results" / "alive2-test-args.jsonl")

    w_lean = make_writer("results_lean")
    lean_by_pair: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in read_results(work / "results" / "lean.jsonl", key="run_id"):
        lean_by_pair[r["pair"]].append({
            "obligation": r["obligation"],
            "status": r.get("status"),
            "wall_s": r.get("wall_s"),
        })
        bf = r.get("batch_fallback")
        ss = r.get("static_scope")
        w_lean.append({
            "run_id": r["run_id"],
            "pair": r["pair"],
            "origin": r["origin"],
            "obligation": r["obligation"],
            "status": r["status"],
            "mode": r.get("mode"),
            "wall_s": float(r["wall_s"]) if r.get("wall_s") is not None else None,
            "message": r.get("message"),
            "file": r.get("file"),
            "batch": r.get("batch"),
            "batch_size": r.get("batch_size"),
            "batch_fallback_json": json.dumps(bf, sort_keys=True, ensure_ascii=False) if bf is not None else None,
            "witness": r.get("witness"),
            "calls": r.get("calls"),
            "globals": r.get("globals"),
            "static_scope": [str(x) for x in ss] if ss is not None else None,
        })
    manifest["results_lean"] = w_lean.finish()

    a2_src = alive2_src if alive2_src.exists() else None
    w_ref = make_writer("results_refinement")
    for pid, p in pairs_meta.items():
        par = p.get("parent") or {}
        uid = par.get("unit")
        mid = par.get("mutant")
        u = units_meta.get(uid, {}) if uid else {}
        cats = mut_cats.get(mid) if (mid and mid in mut_cats) else u.get("categories") or []
        a = a2_nu.get(pid, {})
        ta = a2_ta.get(pid)
        os_ = lean_by_pair.get(pid, [])
        av = a.get("verdict")
        ov = our_verdict(os_) if os_ else None
        st_map = {o["obligation"]: o.get("status") for o in os_}
        walls = [float(o["wall_s"]) for o in os_ if o.get("wall_s") is not None]
        exp_v = alive2_expectation(u, p["expected"]["verdict"], a2_src) if p.get("expected") else None
        w_ref.append({
            "pair": pid,
            "origin": p["origin"],
            "unit_source": u.get("source"),
            "unit_id": uid,
            "mutant_id": mid,
            "categories": cats,
            "alive2_verdict": av,
            "alive2_error_kind": a.get("error_kind"),
            "alive2_wall_s": a.get("wall_s"),
            "alive2_test_args_verdict": ta.get("verdict") if ta else None,
            "alive2_expected_verdict": exp_v,
            "ours_verdict": ov,
            "agreement_class": COMPARISON.get((av, ov), "other") if (av and ov) else None,
            "prove_status": st_map.get("prove"),
            "disprove_witness_status": st_map.get("disprove-witness"),
            "disprove_search_status": st_map.get("disprove-search"),
            "lean_wall_s": round(sum(walls), 4) if walls else None,
        })
    manifest["results_refinement"] = w_ref.finish()

    w_ll = make_writer("results_llubi")
    for r in read_results(work / "results" / "llubi.jsonl", key="run_id"):
        d = r.get("detail") or {}
        L = r["llubi"]
        O = r["ours"]
        w_ll.append({
            "run_id": r["run_id"],
            "case": r["case"],
            "subject": r["subject"],
            "unit": r.get("unit"),
            "mutant": r.get("mutant"),
            "source": r.get("source"),
            "seed": r["seed"],
            "verdict": r["verdict"],
            "categories": r.get("categories") or [],
            "options": r.get("options") or [],
            "module_sha256": r["module_sha256"],
            "detail_channel": d.get("channel"),
            "detail_first_diff_line": d.get("first_diff_line"),
            "detail_message": d.get("message"),
            "detail_signal": d.get("signal"),
            "detail_timeout_side": d.get("timeout_side"),
            "llubi_exit": L.get("exit"),
            "llubi_timeout": L.get("timeout"),
            "llubi_wall_s": L.get("wall_s"),
            "llubi_stderr_lines": L.get("stderr_lines"),
            "llubi_stdout_sha256": L.get("stdout_sha256"),
            "llubi_stderr_sha256": L.get("stderr_sha256"),
            "llubi_truncated": L.get("truncated"),
            "llubi_stdout": L.get("stdout"),
            "llubi_stderr": L.get("stderr"),
            "ours_exit": O.get("exit"),
            "ours_timeout": O.get("timeout"),
            "ours_wall_s": O.get("wall_s"),
            "ours_stderr_lines": O.get("stderr_lines"),
            "ours_stdout_sha256": O.get("stdout_sha256"),
            "ours_stderr_sha256": O.get("stderr_sha256"),
            "ours_truncated": O.get("truncated"),
            "ours_stdout": O.get("stdout"),
            "ours_stderr": O.get("stderr"),
        })
    manifest["results_llubi"] = w_ll.finish()

    w_tll = make_writer("triage_llubi")
    for r in read_jsonl(work / "report" / "triage-llubi.jsonl"):
        b = r.get("bug")
        bugs = [b] if isinstance(b, str) else list(b) if b is not None else []
        d = r.get("detail") or {}
        w_tll.append({
            "run_id": r["run_id"],
            "case": r["case"],
            "subject": r["subject"],
            "unit": r.get("unit"),
            "mutant": r.get("mutant"),
            "source": r.get("source"),
            "verdict": r["verdict"],
            "categories": r.get("categories") or [],
            "class": r["class"],
            "rule": r.get("rule"),
            "bugs": bugs,
            "first_diff_line": r.get("first_diff_line"),
            "llubi_line": r.get("llubi_line"),
            "ours_line": r.get("ours_line"),
            "llubi_context": r.get("llubi_context"),
            "ours_context": r.get("ours_context"),
            "message": r.get("message"),
            "timeout_side": d.get("timeout_side"),
        })
    manifest["triage_llubi"] = w_tll.finish()

    rt_map = {r["pair"]: r for r in read_jsonl(work / "report" / "refinement-triage.jsonl")}
    tr_map = {r["pair"]: r for r in read_jsonl(work / "report" / "triage-refinement.jsonl")}
    if set(rt_map) != set(tr_map):
        raise RuntimeError(f"refinement triage key mismatch: {len(rt_map)} vs {len(tr_map)}")
    w_tref = make_writer("triage_refinement")
    for pid in sorted(tr_map):
        tr = tr_map[pid]
        rt = rt_map[pid]
        w_tref.append({
            "pair": pid,
            "origin": tr["origin"],
            "alive2": tr["alive2"],
            "ours": tr["ours"],
            "agreement_class": rt.get("class"),
            "triage_class": tr["class"],
            "rule": tr.get("rule"),
            "bug": tr.get("bug"),
            "root_cause": tr.get("root_cause"),
            "alive2_error": rt.get("alive2_error"),
            "obligations_json": json.dumps(rt.get("obligations") or [], sort_keys=True, ensure_ascii=False),
        })
    manifest["triage_refinement"] = w_tref.finish()

    # Copy report & materialize_work.py
    rep_dst = staging / "report"
    rep_dst.mkdir(parents=True, exist_ok=True)
    shutil.copy2(report_dir / "summary.md", rep_dst / "summary.md")
    if (report_dir / "tables").is_dir():
        shutil.copytree(report_dir / "tables", rep_dst / "tables", dirs_exist_ok=True)
    else:
        tbl_dst = rep_dst / "tables"
        tbl_dst.mkdir(parents=True, exist_ok=True)
        for ext in ("*.csv", "*.tex"):
            for p in sorted(report_dir.glob(ext)):
                shutil.copy2(p, tbl_dst / p.name)
    shutil.copytree(report_dir / "figures", rep_dst / "figures", dirs_exist_ok=True)

    scr_dst = staging / "scripts"
    scr_dst.mkdir(parents=True, exist_ok=True)
    shutil.copy2(materialize_src, scr_dst / "materialize_work.py")

    # Write provenance.json
    base_prov = json.loads(provenance_path.read_text(encoding="utf-8"))
    base_prov["dataset_generation"] = {
        "corpus": json.loads((work / "corpus" / "corpus.json").read_text(encoding="utf-8")),
        "mutate": json.loads((work / "mutants" / "mutate.json").read_text(encoding="utf-8")),
        "cases": json.loads((work / "cases" / "cases.json").read_text(encoding="utf-8")),
    }
    if args.previous_tag or args.previous_sha:
        prev_info: dict[str, Any] = {}
        if args.previous_tag:
            prev_info["tag"] = args.previous_tag
        if args.previous_sha:
            prev_info["sha"] = args.previous_sha
        base_prov["previous_hf_revision"] = prev_info
    base_prov["configs"] = {
        cfg: {
            "rows": info["rows"],
            "shards": info["shards"],
            "bytes": info["bytes"],
            "files": info["files"],
        }
        for cfg, info in manifest.items()
    }
    (staging / "provenance.json").write_text(json.dumps(base_prov, indent=2) + "\n", encoding="utf-8")

    # Write README.md
    config_order = [
        "pairs",
        "pairs_skipped",
        "corpus_units",
        "corpus_rejected",
        "corpus_duplicates",
        "mutants",
        "cases",
        "cases_not_executable",
        "results_refinement",
        "results_alive2_no_undef",
        "results_alive2_test_args",
        "results_lean",
        "results_llubi",
        "triage_llubi",
        "triage_refinement",
    ]
    yaml_lines = [
        "---",
        "license: apache-2.0",
        "pretty_name: lean-nano-llvm Differential-Testing Benchmark and Campaign Results",
        "tags:",
        "  - llvm",
        "  - llvm-ir",
        "  - compiler-testing",
        "  - differential-testing",
        "  - mutation-testing",
        "  - formal-verification",
        "  - lean4",
        "  - alive2",
        "size_categories:",
        "  - 1M<n<10M",
        "configs:",
    ]
    for cfg in config_order:
        rel_dir, _, _ = schemas[cfg]
        yaml_lines.append(f"  - config_name: {cfg}")
        if cfg == "pairs":
            yaml_lines.append("    default: true")
        yaml_lines.append("    data_files:")
        yaml_lines.append("      - split: train")
        yaml_lines.append(f"        path: {rel_dir}/train-*.parquet")
    yaml_lines.append("---")

    total_bytes = sum(v["bytes"] for v in manifest.values())
    total_shards = sum(v["shards"] for v in manifest.values())
    total_rows = sum(v["rows"] for v in manifest.values())

    cfg_rows = []
    for cfg in config_order:
        _, schema, desc = schemas[cfg]
        info = manifest[cfg]
        cols_preview = ", ".join(f"`{c}`" for c in schema.names[:8])
        if len(schema.names) > 8:
            cols_preview += f", ... ({len(schema.names)} cols)"
        cfg_rows.append(
            f"| `{cfg}` | {info['rows']:,} | {info['shards']} | {_fmt_size(info['bytes'])} | {desc} ({cols_preview}) |"
        )
    cfg_table = "\n".join([
        "| Config | Rows | Shards | Parquet size | Description |",
        "|---|---:|---:|---:|---|",
        *cfg_rows,
        f"| **Total** | **{total_rows:,}** | **{total_shards}** | **{_fmt_size(total_bytes)}** | All 15 benchmark & result subsets |",
    ])

    summary_text = (report_dir / "summary.md").read_text(encoding="utf-8")
    sec_llubi_agr = _extract_md_section(summary_text, "Agreement with llubi over comparable runs")
    sec_a2_sanity = _extract_md_section(summary_text, "Oracle sanity check: Alive2 verdicts")
    sec_ref_sum = _extract_md_section(summary_text, "Agreement classes between our verdicts and Alive2's")
    sec_ref_conf = _extract_md_section(summary_text, "Our verdicts (columns) against Alive2's (rows), all origins")

    prev_note = ""
    if args.previous_tag:
        sha_part = f" (`{args.previous_sha}`)" if args.previous_sha else ""
        prev_note = (
            "\n> [!NOTE]\n"
            f"> The earlier single-archive snapshot (`difftest-data-20261127.tar.zst` and initial Alive2 `03ed63f` "
            f"JSONL results) is preserved verbatim at Git tag `{args.previous_tag}`{sha_part}.\n"
        )

    nl = "\n"
    readme_body = f"""{nl.join(yaml_lines)}

# lean-nano-llvm Differential-Testing Benchmark and Campaign Results

Large-scale differential-testing benchmark and complete oracle campaign results for
[`lean-nano-llvm`](https://github.com/arco-compilers/lean-nano-llvm) against two independent oracles:

- **LLVM `llubi`** (UB-aware reference interpreter): byte-for-byte differential execution on
  exit codes, stdout, and `--verbose` instruction traces (`{manifest['results_llubi']['rows']:,}` unique runs across seeds `0` and `1`).
- **Alive2 (`alive-tv`) + Lean 4 refinement prover**: translation validation and mutation testing
  on `{manifest['pairs']['rows']:,}` refinement pairs (`{manifest['results_lean']['rows']:,}` kernel-checked Lean proof/disproof obligations).

All benchmark inputs (with LLVM IR modules inlined directly as text columns), oracle outputs,
Lean verdicts, and triage records are stored as **sharded Zstd-compressed Apache Parquet files**
rather than `.tar.zst` / `.jsonl.zst` archives so the repository supports the Hugging Face Dataset Viewer,
streaming via `datasets.load_dataset(...)`, column pruning, and remote DuckDB analytics via `hf datasets sql`.
{prev_note}
![Refinement confusion and origin breakdown](report/figures/refinement_full_overview.png)

## Headline Results

{sec_llubi_agr}

{sec_a2_sanity}

{sec_ref_conf}

{sec_ref_sum}

Full 20 tables (`.csv` and `.tex`), 6 figures (`.png` and `.pdf`), and the full report are under
[`report/`](report/summary.md) ([`report/tables/`](report/tables/), [`report/figures/`](report/figures/)).

## Directory Layout

```text
.
├── README.md                                 # Dataset card, YAML `configs:`, headline tables, usage
├── provenance.json                           # Tool pins, versions, generation seeds, file SHA-256 manifest
├── data/
│   ├── corpus/
│   │   ├── units/train-*.parquet             # {manifest['corpus_units']['rows']:,} accepted units (IR text inlined)
│   │   ├── rejected/train-*.parquet          # {manifest['corpus_rejected']['rows']:,} excluded candidates with reasons
│   │   └── duplicates/train-*.parquet        # {manifest['corpus_duplicates']['rows']:,} alpha-renamed structural duplicates
│   ├── mutants/
│   │   └── train-*.parquet                   # {manifest['mutants']['rows']:,} first-order mutants ({n_valid_mutants:,} valid with IR inlined)
│   ├── pairs/
│   │   ├── pairs/train-*.parquet             # {manifest['pairs']['rows']:,} refinement pairs (`src_ir`, `tgt_ir` inlined)
│   │   └── skipped/train-*.parquet           # {manifest['pairs_skipped']['rows']:,} skipped pairs (`identity`, `duplicate`, ...)
│   ├── cases/
│   │   ├── cases/train-*.parquet             # {manifest['cases']['rows']:,} execution cases (`@__dt_main` IR inlined)
│   │   └── not_executable/train-*.parquet    # {manifest['cases_not_executable']['rows']:,} subjects without an execution driver
│   ├── results/
│   │   ├── refinement/train-*.parquet        # {manifest['results_refinement']['rows']:,} joined per-pair Alive2 vs Lean verdicts
│   │   ├── alive2_no_undef/train-*.parquet   # {manifest['results_alive2_no_undef']['rows']:,} raw `alive-tv --disable-undef-input` runs
│   │   ├── alive2_test_args/train-*.parquet  # {manifest['results_alive2_test_args']['rows']:,} raw `alive-tv` TEST-ARGS sanity runs
│   │   ├── lean/train-*.parquet              # {manifest['results_lean']['rows']:,} per-obligation Lean prover/disprover runs
│   │   └── llubi/train-*.parquet             # {manifest['results_llubi']['rows']:,} deduplicated `llubi` differential runs
│   └── triage/
│       ├── llubi/train-*.parquet             # {manifest['triage_llubi']['rows']:,} triaged non-matching `llubi` runs
│       └── refinement/train-*.parquet        # {manifest['triage_refinement']['rows']:,} triaged refinement disagreements + obligations
├── report/
│   ├── summary.md                            # Complete Markdown campaign report
│   ├── tables/*.{{csv,tex}}                    # All 20 CSV and booktabs LaTeX tables
│   └── figures/*.{{png,pdf}}                   # All 6 campaign figures (incl. `refinement_full_overview`)
└── scripts/
    └── materialize_work.py                   # Reconstructs local `dtwork/` (`JSONL` + `.ll` files)
```

### Materialized local layout (`dtwork/`)

Running `scripts/materialize_work.py --out dtwork --stages inputs` (or `--stages all`) expands the Parquet tables into the directory layout expected by `DT_WORK=... difftest/bin/dt`:
- `corpus/{{units.jsonl,rejected.jsonl,duplicates.jsonl,units/*.ll,corpus.json}}`
- `mutants/{{mutants.jsonl,units/*.ll,mutate.json}}`
- `pairs/{{pairs.jsonl,skipped.jsonl,files/*.ll}}`
- `cases/{{cases.jsonl,not-executable.jsonl,files/*.ll,cases.json}}`
- With `--stages all`: `results/{{llubi,alive2-no-undef-input,alive2-test-args,lean}}.jsonl` and `report/{{triage-llubi,triage-refinement}}.jsonl`

## Subsets (`configs`)

{cfg_table}

## Usage

### 1. Load directly with Hugging Face `datasets`

```python
from datasets import load_dataset

# Default subset: refinement pairs with inlined src_ir and tgt_ir
pairs = load_dataset("{args.repo_id}", "pairs", split="train", streaming=True)
print(next(iter(pairs)).keys())

# Joined per-pair comparison table (Alive2 vs Lean)
ref = load_dataset("{args.repo_id}", "results_refinement", split="train")
```

### 2. Query directly with SQL (`hf datasets sql` or DuckDB)

```bash
hf datasets sql "
  SELECT origin, agreement_class, COUNT(*) AS pairs
  FROM read_parquet('https://huggingface.co/datasets/{args.repo_id}/resolve/main/data/results/refinement/train-*.parquet')
  GROUP BY origin, agreement_class
  ORDER BY origin, pairs DESC
"
```

### 3. Reconstruct a local `difftest/work/` (`dtwork/`) directory

If you want to run `difftest/bin/dt` locally (for example, to re-run `dt report` or test a new Lean/llubi build):

```bash
# Materialize corpus, mutants, pairs, and execution cases into ./dtwork
uv run --with pyarrow --with huggingface_hub python3 scripts/materialize_work.py --out dtwork --stages inputs

# Or also materialize all oracle & Lean result JSONLs and triage files
uv run --with pyarrow --with huggingface_hub python3 scripts/materialize_work.py --out dtwork --stages all

export DT_WORK="$PWD/dtwork"
difftest/bin/dt report --config no-undef-input
```

## Provenance

* **Harness branch:** [`difftest/alive2-z3-5.5-results`](https://github.com/arco-compilers/lean-nano-llvm/tree/difftest/alive2-z3-5.5-results/difftest)
* **Pins recorded in [`provenance.json`](provenance.json):** `ALIVE2_COMMIT={base_prov['pins']['ALIVE2_COMMIT']}`, `LLVM_COMMIT={base_prov['pins']['LLVM_COMMIT']}`, `Z3_TAG={base_prov['pins']['Z3_TAG']}`, Lean `{base_prov.get('lean', '').split(',')[0]}`.

## License

Apache-2.0 for the generated benchmark data, results, scripts, and reports. Corpus source tests derive from `llvm-project` (Apache License 2.0 with LLVM Exceptions) and `Alive2` (MIT License).
"""
    (staging / "README.md").write_text(readme_body, encoding="utf-8")

    dt_s = time.monotonic() - t0
    print(f"\nExport complete in {dt_s:.1f}s -> {staging}")
    for cfg in config_order:
        info = manifest[cfg]
        print(f"  {cfg:25s}: {info['rows']:>10,} rows, {info['shards']:>2} shards, {_fmt_size(info['bytes']):>10}")
    print(f"  TOTAL PARQUET            : {_fmt_size(total_bytes)}")
    return 0


def _leading_int(cell: str) -> int:
    return int(cell.strip().split()[0])


def _verify_staging(staging: Path, work: Path | None, smoke_limit: int) -> None:
    import duckdb
    import pyarrow.parquet as pq
    import yaml

    prov_path = staging / "provenance.json"
    assert prov_path.exists(), f"missing {prov_path}"
    prov = json.loads(prov_path.read_text(encoding="utf-8"))
    cfg_manifest: dict[str, Any] = prov["configs"]

    readme = (staging / "README.md").read_text(encoding="utf-8")
    parts = readme.split("---", 2)
    assert len(parts) == 3, "README.md missing YAML frontmatter"
    meta = yaml.safe_load(parts[1])
    configs = meta["configs"]
    assert [c["config_name"] for c in configs] and set(c["config_name"] for c in configs) == set(cfg_manifest), (
        "README configs do not match provenance.json configs"
    )
    defaults = [c["config_name"] for c in configs if c.get("default")]
    assert len(defaults) == 1, f"expected 1 default config, got {defaults}"

    matched_files: set[Path] = set()
    con = duckdb.connect()
    print("=== Parquet Row Count & Schema Verification ===")
    total_bytes = 0
    for c in configs:
        name = c["config_name"]
        assert len(c["data_files"]) == 1 and c["data_files"][0]["split"] == "train"
        glob_pat = c["data_files"][0]["path"]
        files = sorted(staging.glob(glob_pat))
        assert files, f"glob {glob_pat} matched no files"
        matched_files.update(f.resolve() for f in files)
        row_sum = sum(pq.ParquetFile(f).metadata.num_rows for f in files)
        sz = sum(f.stat().st_size for f in files)
        total_bytes += sz
        exp_rows = cfg_manifest[name]["rows"]
        exp_bytes = cfg_manifest[name]["bytes"]
        assert row_sum == exp_rows, f"{name}: expected {exp_rows} rows, got {row_sum}"
        assert sz == exp_bytes, f"{name}: expected {exp_bytes} bytes, got {sz}"
        print(f"  OK {name:25s}: {row_sum:>10,} rows ({len(files):>2} files, {sz / (1024 * 1024):6.1f} MiB)")

    all_parquets = {p.resolve() for p in (staging / "data").rglob("*.parquet")}
    assert all_parquets == matched_files, f"unmatched parquet files: {all_parquets ^ matched_files}"

    # DuckDB integrity + report CSV cross-checks
    def q1(sql: str) -> Any:
        return con.execute(sql).fetchone()[0]

    n_ok_mutants = q1(f"SELECT COUNT(*) FROM read_parquet('{staging}/data/mutants/train-*.parquet') WHERE status = 'ok'")
    n_mutants_ir = q1(f"SELECT COUNT(*) FROM read_parquet('{staging}/data/mutants/train-*.parquet') WHERE ir_text IS NOT NULL")
    assert n_ok_mutants == n_mutants_ir, (n_ok_mutants, n_mutants_ir)
    assert q1(f"SELECT COUNT(*) FROM read_parquet('{staging}/data/pairs/pairs/train-*.parquet') WHERE src_ir IS NULL") == 0
    assert q1(f"SELECT COUNT(*) FROM read_parquet('{staging}/data/cases/cases/train-*.parquet') WHERE ir_text IS NULL") == 0

    tables_dir = staging / "report" / "tables"
    ref_glob = f"{staging}/data/results/refinement/train-*.parquet"
    ref_aggs = dict(con.execute(f"SELECT agreement_class, COUNT(*) FROM read_parquet('{ref_glob}') GROUP BY 1").fetchall())
    label_to_cls = {
        "agree: proved (A2 correct)": "agree: proved",
        "agree: disproved (A2 incorrect)": "agree: disproved",
        "DISAGREE: we prove an Alive2-refuted pair (A2 incorrect)": "DISAGREE: we prove an Alive2-refuted pair",
        "DISAGREE: we refute an Alive2-verified pair (A2 correct)": "DISAGREE: we refute an Alive2-verified pair",
        "gap: proof not found (A2 correct)": "gap: proof not found",
        "gap: disproof not found (A2 incorrect)": "gap: disproof not found",
        "other (A2 undecided + parse error)": "other",
    }
    with (tables_dir / "refinement_summary.csv").open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            lbl = row["class (local basis)"]
            n_csv = _leading_int(row["all"])
            if lbl == "total":
                assert sum(ref_aggs.values()) == n_csv
            else:
                cls_key = label_to_cls[lbl]
                assert ref_aggs.get(cls_key, 0) == n_csv, (cls_key, ref_aggs.get(cls_key), n_csv)

    a2_aggs = dict(con.execute(f"SELECT alive2_verdict, COUNT(*) FROM read_parquet('{ref_glob}') GROUP BY 1").fetchall())
    ours_aggs = dict(con.execute(f"SELECT ours_verdict, COUNT(*) FROM read_parquet('{ref_glob}') GROUP BY 1").fetchall())
    with (tables_dir / "refinement_confusion.csv").open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            av = row["Alive2 \\ ours"]
            if av == "total":
                for ov in ("proved", "disproved", "unknown", "translation-error", "inconsistent"):
                    assert ours_aggs.get(ov, 0) == _leading_int(row[ov]), (ov, ours_aggs.get(ov), row[ov])
            else:
                assert a2_aggs.get(av, 0) == _leading_int(row["total"]), (av, a2_aggs.get(av), row["total"])

    ll_glob = f"{staging}/data/results/llubi/train-*.parquet"
    ll_aggs = dict(con.execute(f"SELECT verdict, COUNT(*) FROM read_parquet('{ll_glob}') GROUP BY 1").fetchall())
    ll_csv_totals: dict[str, int] = defaultdict(int)
    with (tables_dir / "llubi_verdicts.csv").open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            for k in ("invalid", "timeout", "llubi-crash", "ours-crash", "ours-unsupported", "match", "mismatch"):
                ll_csv_totals[k] += int(row[k])
    for k, exp in ll_csv_totals.items():
        if exp or ll_aggs.get(k, 0):
            assert ll_aggs.get(k, 0) == exp, (k, ll_aggs.get(k, 0), exp)
    print("  OK DuckDB cross-checks against report/tables/*.csv passed!")

    # Materializer smoke test
    if smoke_limit > 0:
        materialize_py = staging / "scripts" / "materialize_work.py"
        with tempfile.TemporaryDirectory(prefix="dtwork_smoke_") as td:
            smoke_dir = Path(td)
            res = subprocess.run(
                [
                    sys.executable,
                    str(materialize_py),
                    "--local-dir", str(staging),
                    "--out", str(smoke_dir),
                    "--stages", "all",
                    "--limit", str(smoke_limit),
                ],
                capture_output=True,
                text=True,
                check=True,
            )
            info = json.loads(res.stdout)
            for tbl_key, cfg_key in (
                ("corpus/units", "corpus_units"),
                ("mutants", "mutants"),
                ("pairs", "pairs"),
                ("cases", "cases"),
                ("results/llubi", "results_llubi"),
                ("results/lean", "results_lean"),
            ):
                exp = min(smoke_limit, cfg_manifest[cfg_key]["rows"])
                assert info["rows"][tbl_key] == exp, (tbl_key, info["rows"][tbl_key], exp)

            if work is not None and work.exists():
                for rel_jl, sub_dir, field in (
                    ("corpus/units.jsonl", "corpus", "path"),
                    ("mutants/mutants.jsonl", "mutants", "path"),
                    ("cases/cases.jsonl", "cases", "path"),
                ):
                    with (smoke_dir / rel_jl).open(encoding="utf-8") as fh:
                        for line in fh:
                            rec = json.loads(line)
                            p = rec.get(field)
                            if p and (work / sub_dir / p).exists():
                                h_smoke = hashlib.sha256((smoke_dir / sub_dir / p).read_bytes()).hexdigest()
                                h_work = hashlib.sha256((work / sub_dir / p).read_bytes()).hexdigest()
                                assert h_smoke == h_work, f"SHA-256 mismatch for {sub_dir}/{p}"
        print(f"  OK materialize_work.py smoke test (--limit {smoke_limit}) passed!")
    print(f"Verification passed. Total Parquet size: {_fmt_size(total_bytes)}")


def cmd_verify(args: argparse.Namespace) -> int:
    work = None if args.no_work_compare else args.work
    staging = args.staging if args.staging is not None else args.work / "_hf_staging"
    _verify_staging(staging, work, args.smoke_limit)
    return 0


def _run_hf(argv: list[str], dry_run: bool) -> None:
    print("+", " ".join(shlex.quote(a) for a in argv), flush=True)
    if not dry_run:
        subprocess.run(argv, check=True)


def cmd_upload(args: argparse.Namespace) -> int:
    staging = args.staging if args.staging is not None else args.work / "_hf_staging"
    if not args.skip_verify:
        work = None if args.no_work_compare else args.work
        _verify_staging(staging, work, args.smoke_limit)

    hf = _resolve_hf_bin(args.hf_bin)
    if args.tag_previous:
        if not args.previous_revision:
            raise SystemExit("--tag-previous requires --previous-revision")
        tag_cmd = [
            hf, "repos", "tag", "create", args.repo_id, args.tag_previous,
            "--repo-type", "dataset",
            "--revision", args.previous_revision,
            "-m", f"Archive snapshot {args.previous_revision} before update",
        ]
        _run_hf(tag_cmd, args.dry_run)

    up_cmd = [
        hf, "upload", args.repo_id, str(staging), ".",
        "--repo-type", "dataset",
        "--commit-message", args.commit_message,
    ]
    if args.commit_description:
        up_cmd.extend(["--commit-description", args.commit_description])
    _run_hf(up_cmd, args.dry_run)

    if args.delete:
        del_cmd = [
            hf, "repos", "delete-files", args.repo_id,
            *args.delete,
            "--repo-type", "dataset",
            "--commit-message", "Remove obsolete files after update",
        ]
        _run_hf(del_cmd, args.dry_run)
    return 0


def cmd_download(args: argparse.Namespace) -> int:
    out: Path = args.out
    if args.raw_parquet:
        hf = _resolve_hf_bin(args.hf_bin)
        cmd = [hf, "download", args.repo_id, "--repo-type", "dataset", "--local-dir", str(out)]
        if args.revision:
            cmd.extend(["--revision", args.revision])
        subprocess.run(cmd, check=True)
        return 0

    materialize_py = TOOLS_DIR / "materialize_work.py"
    cmd = [
        sys.executable,
        str(materialize_py),
        "--out", str(out),
        "--stages", args.stages,
        "--repo-id", args.repo_id,
    ]
    if args.revision:
        cmd.extend(["--revision", args.revision])
    if args.local_dir is not None:
        cmd.extend(["--local-dir", str(args.local_dir)])
    if args.limit is not None:
        cmd.extend(["--limit", str(args.limit)])
    subprocess.run(cmd, check=True)
    return 0


def main(argv: list[str] | None = None) -> int:
    default_work = _default_work()
    default_alive2 = _default_oracles() / "src" / "alive2"

    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    s_exp = sub.add_parser("export", help="Export work/ (inputs, results, report, provenance) into Zstd Parquet staging")
    s_exp.add_argument("--work", type=Path, default=default_work, help="dt work directory (default: $DT_WORK or difftest/work)")
    s_exp.add_argument("--report-dir", type=Path, default=None, help="report dir with summary.md, tables, and figures (default: <work>/report)")
    s_exp.add_argument("--provenance", type=Path, default=None, help="provenance JSON file (default: <work>/provenance.json)")
    s_exp.add_argument("--staging", type=Path, default=None, help="staging output directory (default: <work>/_hf_staging)")
    s_exp.add_argument("--alive2-src", type=Path, default=default_alive2, help="Alive2 source checkout for test expectations")
    s_exp.add_argument("--repo-id", default=DEFAULT_REPO_ID, help=f"HF dataset repo ID (default: {DEFAULT_REPO_ID})")
    s_exp.add_argument("--previous-tag", default=DEFAULT_PREVIOUS_TAG, help="tag name of archived tar.zst snapshot (empty to omit)")
    s_exp.add_argument("--previous-sha", default=DEFAULT_PREVIOUS_SHA, help="commit SHA of archived tar.zst snapshot (empty to omit)")
    s_exp.add_argument("--max-shard-mb", type=int, default=150, help="target max compressed MiB per Parquet shard (default: 150)")
    s_exp.set_defaults(fn=cmd_export)

    s_ver = sub.add_parser("verify", help="Verify staged Parquet counts, YAML configs, DuckDB aggregates, and materializer")
    s_ver.add_argument("--work", type=Path, default=default_work, help="source dt work dir for IR SHA-256 check")
    s_ver.add_argument("--staging", type=Path, default=None, help="staged HF directory (default: <work>/_hf_staging)")
    s_ver.add_argument("--no-work-compare", action="store_true", help="skip comparing materialized IR SHA-256s against --work")
    s_ver.add_argument("--smoke-limit", type=int, default=25, help="rows per table for materialize_work smoke test (0 to skip)")
    s_ver.set_defaults(fn=cmd_verify)

    s_up = sub.add_parser("upload", help="Upload staged Parquet dataset to Hugging Face Hub")
    s_up.add_argument("--work", type=Path, default=default_work, help="source dt work dir (for default --staging / verification)")
    s_up.add_argument("--staging", type=Path, default=None, help="staged HF directory (default: <work>/_hf_staging)")
    s_up.add_argument("--repo-id", default=DEFAULT_REPO_ID, help=f"HF dataset repo ID (default: {DEFAULT_REPO_ID})")
    s_up.add_argument("--hf-bin", type=Path, default=None, help="path to `hf` CLI binary")
    s_up.add_argument("--commit-message", default="Update benchmark datasets and campaign results (Parquet)")
    s_up.add_argument("--commit-description", default=None)
    s_up.add_argument("--tag-previous", default=None, help="create this tag on --previous-revision before uploading")
    s_up.add_argument("--previous-revision", default=None, help="commit revision for --tag-previous")
    s_up.add_argument("--delete", action="append", default=[], help="glob/path to delete from remote repo after upload (repeatable)")
    s_up.add_argument("--skip-verify", action="store_true", help="skip pre-upload local verification")
    s_up.add_argument("--no-work-compare", action="store_true", help="when verifying, skip IR SHA-256 check against --work")
    s_up.add_argument("--smoke-limit", type=int, default=25, help="smoke-test limit when verifying")
    s_up.add_argument("--dry-run", action="store_true", help="print `hf` commands without executing them")
    s_up.set_defaults(fn=cmd_upload)

    s_dl = sub.add_parser("download", help="Download benchmark from Hugging Face and materialize dtwork/ or raw Parquet")
    s_dl.add_argument("--repo-id", default=DEFAULT_REPO_ID, help=f"HF dataset repo ID (default: {DEFAULT_REPO_ID})")
    s_dl.add_argument("--out", type=Path, default=default_work, help="output directory (default: $DT_WORK or difftest/work)")
    s_dl.add_argument("--stages", choices=("inputs", "all"), default="inputs", help="materialize inputs only or inputs+results+triage")
    s_dl.add_argument("--revision", default=None, help="optional Hub branch/tag/commit")
    s_dl.add_argument("--local-dir", type=Path, default=None, help="materialize from local Parquet directory instead of Hub")
    s_dl.add_argument("--limit", type=int, default=None, help="optional row limit per table (passed to materialize_work.py)")
    s_dl.add_argument("--raw-parquet", action="store_true", help="download raw HF Parquet repo layout via `hf download` without unpacking")
    s_dl.add_argument("--hf-bin", type=Path, default=None, help="path to `hf` CLI binary (used with --raw-parquet)")
    s_dl.set_defaults(fn=cmd_download)

    args = ap.parse_args(argv)
    return args.fn(args)


if __name__ == "__main__":
    raise SystemExit(main())
