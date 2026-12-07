#!/usr/bin/env bash
# Build a complete differential-testing dataset (`corpus/`, `mutants/`, `pairs/`,
# `cases/`, and `provenance.json`) from pinned LLVM and Alive2 checkouts.
#
# Run `difftest/tools/collect_dataset.sh --help` for options.
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
DIFFTEST=$(cd "$HERE/.." && pwd)
DT="$DIFFTEST/bin/dt"

WORK="${DT_WORK:-$DIFFTEST/work}"
ORACLES_DIR="${DT_ORACLES:-$DIFFTEST/.oracles}"
LLVM_SRC="$ORACLES_DIR/src/llvm-project"
ALIVE2_SRC="$ORACLES_DIR/src/alive2"
JOBS="$(nproc 2>/dev/null || echo 4)"
SEED="20261127"
PER_UNIT="10"
MAX_ORDER="1"
ARGS_PER_FUNCTION="4"
ARGS_PER_MUTANT="4"
MAX_INSTRUCTIONS="200"
ORIGINS="alive2-test,opt,mutation"
LIMIT=""
ALLOW_UNPINNED=0

usage() {
  cat <<'EOF'
Usage: difftest/tools/collect_dataset.sh [OPTIONS]

Build a complete differential-testing dataset under --work (`provenance`, `collect`,
`mutate`, `pairs`, and `cases`).

Options:
  --work DIR              Target work directory (default: $DT_WORK or difftest/work)
  --llvm-src DIR          llvm-project checkout at LLVM_COMMIT (default: $DT_ORACLES/src/llvm-project)
  --alive2-src DIR        alive2 checkout at ALIVE2_COMMIT (default: $DT_ORACLES/src/alive2)
  -j, --jobs N            Worker threads per stage (default: nproc)
  --seed N                Global deterministic RNG seed (default: 20261127)
  --per-unit N            Mutants per corpus unit (default: 10)
  --max-order N           Maximum mutation order (default: 1)
  --args-per-function N   Argument vectors per corpus function (default: 4)
  --args-per-mutant N     Argument vectors per valid mutant (default: 4)
  --max-instructions N    Maximum instructions per unit (default: 200)
  --origins LIST          Comma-separated pair origins (default: alive2-test,opt,mutation)
  --limit N               First N files per source during `collect` (for smoke tests)
  --allow-unpinned        Allow LLVM/Alive2 checkouts not matching difftest/tools/pins.env
  -h, --help              Show this help and exit
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --work) WORK="$2"; shift 2 ;;
    --llvm-src) LLVM_SRC="$2"; shift 2 ;;
    --alive2-src) ALIVE2_SRC="$2"; shift 2 ;;
    -j|--jobs) JOBS="$2"; shift 2 ;;
    --seed) SEED="$2"; shift 2 ;;
    --per-unit) PER_UNIT="$2"; shift 2 ;;
    --max-order) MAX_ORDER="$2"; shift 2 ;;
    --args-per-function) ARGS_PER_FUNCTION="$2"; shift 2 ;;
    --args-per-mutant) ARGS_PER_MUTANT="$2"; shift 2 ;;
    --max-instructions) MAX_INSTRUCTIONS="$2"; shift 2 ;;
    --origins) ORIGINS="$2"; shift 2 ;;
    --limit) LIMIT="$2"; shift 2 ;;
    --allow-unpinned) ALLOW_UNPINNED=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

export DT_WORK="$WORK"
mkdir -p "$WORK"

COLLECT_ARGS=(
  --llvm-src "$LLVM_SRC"
  --alive2-src "$ALIVE2_SRC"
  --max-instructions "$MAX_INSTRUCTIONS"
)
if [[ -n "$LIMIT" ]]; then
  COLLECT_ARGS+=(--limit "$LIMIT")
fi
if [[ "$ALLOW_UNPINNED" -eq 1 ]]; then
  COLLECT_ARGS+=(--allow-unpinned)
fi

echo "[1/5] Recording provenance -> $WORK/provenance.json"
"$DT" --work "$WORK" provenance

echo "[2/5] Collecting corpus (jobs=$JOBS, max-instructions=$MAX_INSTRUCTIONS)..."
"$DT" --work "$WORK" -j "$JOBS" collect "${COLLECT_ARGS[@]}"

echo "[3/5] Generating mutants (seed=$SEED, per-unit=$PER_UNIT, max-order=$MAX_ORDER)..."
"$DT" --work "$WORK" -j "$JOBS" mutate \
  --seed "$SEED" --per-unit "$PER_UNIT" --max-order "$MAX_ORDER"

echo "[4/5] Constructing refinement pairs (origins=$ORIGINS)..."
"$DT" --work "$WORK" -j "$JOBS" pairs --origins "$ORIGINS"

echo "[5/5] Synthesizing execution cases (args-per-function=$ARGS_PER_FUNCTION, args-per-mutant=$ARGS_PER_MUTANT)..."
"$DT" --work "$WORK" -j "$JOBS" cases \
  --seed "$SEED" \
  --args-per-function "$ARGS_PER_FUNCTION" \
  --args-per-mutant "$ARGS_PER_MUTANT"

echo "Dataset collection complete under $WORK"
