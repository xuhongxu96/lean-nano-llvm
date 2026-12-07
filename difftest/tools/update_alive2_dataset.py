#!/usr/bin/env python3
"""Update only the `alive2-tests` slice (corpus, mutants, pairs) in a `dt` work directory.

Preserves `llvm-transforms`, `llubi-tests`, `repo-tests`, `opt` pairs, `function`-parent
mutation pairs, execution `cases/`, and existing `llubi` results untouched. Optionally writes
pair ID lists (`--ids-dir`) for targeted `run-lean` reruns and stale-row pruning.
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import os
import shutil
import sys
import tempfile
from pathlib import Path
from typing import Any

DIFFTEST = Path(__file__).resolve().parent.parent
REPO = DIFFTEST.parent
sys.path.insert(0, str(DIFFTEST))

from dt import corpus as corpus_mod
from dt import ir, mutate, pairs
from dt.common import ORACLES, WORK, git_rev, read_jsonl, write_jsonl

DEFAULT_SEED = 20261127


def _atomic_write_jsonl(path: Path, rows: list[dict[str, Any]]) -> int:
    tmp = path.with_name(path.name + ".tmp")
    n = write_jsonl(tmp, rows)
    os.replace(tmp, path)
    return n


def _atomic_write_text(path: Path, text: str) -> None:
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text)
    os.replace(tmp, path)


def update_corpus(
    work: Path,
    alive2_src: Path,
    jobs: int,
    allow_unpinned: bool,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    corpus_dir = work / "corpus"
    with tempfile.TemporaryDirectory(prefix="dt_alive2_corpus_") as tmp_dir_str:
        tmp_dir = Path(tmp_dir_str)
        corpus_mod.collect(
            llvm_src=None,
            alive2_src=alive2_src,
            repo_root=REPO,
            transform_dirs=[],
            max_instr=200,
            jobs=jobs,
            limit=None,
            out=tmp_dir,
            allow_unpinned=allow_unpinned,
        )
        new_a2_units = [r for r in read_jsonl(tmp_dir / "units.jsonl") if r["source"] == "alive2-tests"]
        new_a2_rej = [r for r in read_jsonl(tmp_dir / "rejected.jsonl") if r["source"] == "alive2-tests"]
        new_a2_dup = [r for r in read_jsonl(tmp_dir / "duplicates.jsonl") if r["source"] == "alive2-tests"]

        units_dir = corpus_dir / "units"
        units_dir.mkdir(parents=True, exist_ok=True)
        for u in new_a2_units:
            src_ll = tmp_dir / u["path"]
            dst_ll = corpus_dir / u["path"]
            dst_ll.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src_ll, dst_ll)

    def merge_by_source(old_rows: list[dict[str, Any]], new_a2_rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
        before = [r for r in old_rows if r["source"] in ("llvm-transforms", "llubi-tests")]
        after = [r for r in old_rows if r["source"] == "repo-tests"]
        other = [
            r for r in old_rows
            if r["source"] not in ("llvm-transforms", "llubi-tests", "alive2-tests", "repo-tests")
        ]
        assert not other, f"Unexpected corpus sources: {other[:3]}"
        return before + new_a2_rows + after

    old_units = list(read_jsonl(corpus_dir / "units.jsonl"))
    old_rej = list(read_jsonl(corpus_dir / "rejected.jsonl"))
    old_dup = list(read_jsonl(corpus_dir / "duplicates.jsonl"))

    old_other_counts = {
        s: sum(1 for r in old_units if r["source"] == s)
        for s in ("llvm-transforms", "llubi-tests", "repo-tests")
    }

    merged_units = merge_by_source(old_units, new_a2_units)
    merged_rej = merge_by_source(old_rej, new_a2_rej)
    merged_dup = merge_by_source(old_dup, new_a2_dup)

    new_other_counts = {
        s: sum(1 for r in merged_units if r["source"] == s)
        for s in ("llvm-transforms", "llubi-tests", "repo-tests")
    }
    assert new_other_counts == old_other_counts, (old_other_counts, new_other_counts)

    _atomic_write_jsonl(corpus_dir / "units.jsonl", merged_units)
    _atomic_write_jsonl(corpus_dir / "rejected.jsonl", merged_rej)
    _atomic_write_jsonl(corpus_dir / "duplicates.jsonl", merged_dup)

    meta_path = corpus_dir / "corpus.json"
    meta = json.loads(meta_path.read_text()) if meta_path.exists() else {"source_revisions": {}}
    meta.setdefault("source_revisions", {})["alive2"] = git_rev(alive2_src)
    meta["accepted"] = len(merged_units)
    meta["rejected"] = len(merged_rej)
    meta["duplicates"] = len(merged_dup)
    meta["candidates"] = len(merged_units) + len(merged_rej) + len(merged_dup)
    _atomic_write_text(meta_path, json.dumps(meta, indent=2, sort_keys=True))

    stats = {
        "old_a2_units": sum(1 for r in old_units if r["source"] == "alive2-tests"),
        "new_a2_units": len(new_a2_units),
        "new_a2_rej": len(new_a2_rej),
        "new_a2_dup": len(new_a2_dup),
        "preserved_units": new_other_counts,
    }
    return new_a2_units, stats


def update_mutants(
    work: Path,
    pair_units: list[dict[str, Any]],
    seed: int,
    per_unit: int,
    max_order: int,
    jobs: int,
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    corpus_dir = work / "corpus"
    out_dir = work / "mutants"
    units_dir = out_dir / "units"
    units_dir.mkdir(parents=True, exist_ok=True)

    loaded_units: list[dict[str, Any]] = []
    for u in pair_units:
        ucopy = dict(u)
        ucopy["text"] = (corpus_dir / u["path"]).read_text()
        loaded_units.append(ucopy)

    def one(u: dict[str, Any]) -> list[dict[str, Any]]:
        fn = "tgt"
        rows: list[dict[str, Any]] = []
        for order in range(1, max_order + 1):
            try:
                ms = mutate.mutate_unit(
                    u["id"],
                    u["text"],
                    fn,
                    global_seed=seed,
                    count=per_unit,
                    order=order,
                    operators=None,
                )
            except Exception as e:
                rows.append({
                    "id": f"{u['id']}-o{order}-error",
                    "parent": u["id"],
                    "parent_kind": "pair",
                    "function": fn,
                    "order": order,
                    "status": "error",
                    "sites": [],
                    "detail": f"{type(e).__name__}: {e}"[:500],
                })
                continue
            for m in ms:
                mid = f"{u['id']}-o{order}-{m.index}"
                row: dict[str, Any] = {
                    "id": mid,
                    "parent": u["id"],
                    "parent_kind": "pair",
                    "function": fn,
                    "order": order,
                    "index": m.index,
                    "seed": m.seed,
                    "global_seed": seed,
                    "sites": m.sites,
                    "status": m.status,
                    "detail": m.detail,
                }
                if m.text is not None:
                    (units_dir / f"{mid}.ll").write_text(m.text)
                    row["path"] = f"units/{mid}.ll"
                    row["features"] = {"categories": ir.features(m.text).categories()}
                rows.append(row)
        return rows

    new_pair_mutants: list[dict[str, Any]] = []
    with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
        for rows in ex.map(one, loaded_units):
            new_pair_mutants.extend(rows)

    old_mutants = list(read_jsonl(out_dir / "mutants.jsonl"))
    untouched_mutants = [r for r in old_mutants if r["parent_kind"] != "pair"]
    merged_mutants = untouched_mutants + new_pair_mutants
    merged_mutants.sort(key=lambda r: r["id"])
    _atomic_write_jsonl(out_dir / "mutants.jsonl", merged_mutants)

    stats = {
        "old_pair_mutants": sum(1 for r in old_mutants if r["parent_kind"] == "pair"),
        "new_pair_mutants_total": len(new_pair_mutants),
        "new_pair_mutants_ok": sum(1 for r in new_pair_mutants if r["status"] == "ok"),
        "untouched_mutants": len(untouched_mutants),
    }
    return loaded_units, stats


def update_pairs(
    work: Path,
    loaded_pair_units: list[dict[str, Any]],
    ids_dir: Path | None,
) -> dict[str, Any]:
    pairs_dir = work / "pairs"
    old_pairs = list(read_jsonl(pairs_dir / "pairs.jsonl"))
    old_single_ids = {p["id"] for p in old_pairs if p["single_file"]}
    two_file_pairs = [p for p in old_pairs if not p["single_file"]]
    two_file_ids = {p["id"] for p in two_file_pairs}

    units_by_id = {u["id"]: u for u in loaded_pair_units}
    mutants_dir = work / "mutants"
    pair_mutants = [
        m for m in read_jsonl(mutants_dir / "mutants.jsonl")
        if m["parent_kind"] == "pair" and m["status"] == "ok"
    ]

    single_rows: list[dict[str, Any]] = []
    for u in loaded_pair_units:
        single_rows.append(
            pairs.make_pair(
                "alive2-test",
                u["text"],
                None,
                "src",
                "tgt",
                {"unit": u["id"]},
                {"expected": u["expected"], "alive2_test_args": u["alive2_test_args"]},
            )
        )
    for m in pair_mutants:
        u = units_by_id[m["parent"]]
        mt = (mutants_dir / m["path"]).read_text()
        single_rows.append(
            pairs.make_pair(
                "mutation",
                mt,
                None,
                "src",
                "tgt",
                {"unit": u["id"], "mutant": m["id"]},
            )
        )

    order = {o: i for i, o in enumerate(pairs.PAIR_ORIGINS)}
    single_rows.sort(key=lambda r: (order[r["origin"]], r["id"]))
    seen: set[str] = set()
    kept_single: list[dict[str, Any]] = []
    new_dups: list[dict[str, Any]] = []
    for r in single_rows:
        if r["id"] in seen:
            new_dups.append({"origin": r["origin"], "pair": r["id"], "status": "duplicate"})
            continue
        seen.add(r["id"])
        kept_single.append(r)

    new_single_ids = {r["id"] for r in kept_single}
    overlap = new_single_ids & two_file_ids
    assert not overlap, f"Unexpected ID collision between single_file and two_file pairs: {overlap}"

    stored_single = pairs.store(kept_single, pairs_dir / "files")
    merged_pairs = stored_single + two_file_pairs
    merged_pairs.sort(key=lambda r: (order[r["origin"]], r["id"]))
    _atomic_write_jsonl(pairs_dir / "pairs.jsonl", merged_pairs)

    old_skipped = list(read_jsonl(pairs_dir / "skipped.jsonl"))
    kept_skipped = [
        r for r in old_skipped
        if not (
            r.get("origin") == "alive2-test"
            or (r.get("origin") == "mutation" and r.get("status") == "duplicate" and r.get("pair") in old_single_ids)
        )
    ]
    _atomic_write_jsonl(pairs_dir / "skipped.jsonl", kept_skipped + new_dups)

    alive2_test_ids = sorted(r["id"] for r in stored_single if r["origin"] == "alive2-test")
    alive2_mutant_ids = sorted(r["id"] for r in stored_single if r["origin"] == "mutation")
    new_alive2_mutant_ids = sorted(set(alive2_mutant_ids) - old_single_ids)
    removed_ids = sorted(old_single_ids - new_single_ids)

    if ids_dir is not None:
        ids_dir.mkdir(parents=True, exist_ok=True)
        (ids_dir / "alive2_test_pair_ids.txt").write_text("".join(i + "\n" for i in alive2_test_ids))
        (ids_dir / "alive2_mutant_pair_ids.txt").write_text("".join(i + "\n" for i in alive2_mutant_ids))
        (ids_dir / "new_alive2_mutant_pair_ids.txt").write_text("".join(i + "\n" for i in new_alive2_mutant_ids))
        (ids_dir / "removed_pair_ids.txt").write_text("".join(i + "\n" for i in removed_ids))

    for p in merged_pairs:
        assert (pairs_dir / p["src_path"]).exists(), f"Missing src_path {p['src_path']}"
        if p.get("tgt_path"):
            assert (pairs_dir / p["tgt_path"]).exists(), f"Missing tgt_path {p['tgt_path']}"

    return {
        "old_single_pairs": len(old_single_ids),
        "new_single_pairs": len(new_single_ids),
        "new_alive2_test_pairs": len(alive2_test_ids),
        "new_alive2_mutant_pairs": len(alive2_mutant_ids),
        "added_new_mutant_pairs": len(new_alive2_mutant_ids),
        "removed_old_single_pairs": len(removed_ids),
        "new_single_dups": len(new_dups),
        "preserved_two_file_pairs": len(two_file_pairs),
        "total_pairs": len(merged_pairs),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, default=WORK, help="dt work directory (default: difftest/work or $DT_WORK)")
    ap.add_argument("--alive2-src", type=Path, default=ORACLES / "src" / "alive2", help="Alive2 source checkout")
    ap.add_argument("--seed", type=int, default=DEFAULT_SEED)
    ap.add_argument("--per-unit", type=int, default=10)
    ap.add_argument("--max-order", type=int, default=1)
    ap.add_argument("--jobs", "-j", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--ids-dir", type=Path, default=None, help="optional directory to write updated pair ID lists")
    ap.add_argument("--allow-unpinned", action="store_true")
    args = ap.parse_args()

    new_a2_units, cstats = update_corpus(args.work, args.alive2_src, args.jobs, args.allow_unpinned)
    loaded_units, mstats = update_mutants(args.work, new_a2_units, args.seed, args.per_unit, args.max_order, args.jobs)
    pstats = update_pairs(args.work, loaded_units, args.ids_dir)

    print(json.dumps({"corpus": cstats, "mutants": mstats, "pairs": pstats}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
