#!/usr/bin/env bash
# Run all N shards of `difftest/bin/dt` in parallel in the foreground, waiting for all to complete.
#
#   difftest/tools/run_shards.sh STAGE N JOBS -- [stage args...]
#
# Launches N concurrent `dt STAGE --shard i/N -j JOBS` workers, logging to
# $WORK/logs/STAGE-<tag>.shard-i-of-N.log, and cleans up children on TERM/INT.
set -euo pipefail

if [ "$#" -lt 3 ]; then
  echo "Usage: $0 STAGE N JOBS [-- stage args...]" >&2
  exit 2
fi

HERE=$(cd "$(dirname "$0")" && pwd)
DT="$HERE/../bin/dt"

STAGE=$1
N=$2
JOBS=$3
shift 3
if [ "${1:-}" = "--" ]; then
  shift
fi

WORK="${DT_WORK:-$HERE/../work}"
mkdir -p "$WORK/logs"
TAG=$(printf '%s' "$*" | tr -c 'A-Za-z0-9,=-' '_' | cut -c1-60)

PIDS=()
cleanup() {
  for pid in "${PIDS[@]:-}"; do
    kill -TERM "$pid" 2>/dev/null || true
  done
  wait || true
}
trap cleanup TERM INT

for ((i = 0; i < N; i++)); do
  log="$WORK/logs/${STAGE}-${TAG}.shard-${i}-of-${N}.log"
  echo "$(date -u +%FT%TZ) start $STAGE --shard $i/$N -j $JOBS $*" >>"$log"
  "$DT" -j "$JOBS" "$STAGE" --shard "$i/$N" "$@" >>"$log" 2>&1 &
  PIDS+=("$!")
done

echo "Launched $N shards of $STAGE (-j $JOBS each, $((N * JOBS)) total workers) $*"

FAIL=0
for ((i = 0; i < N; i++)); do
  if ! wait "${PIDS[$i]}"; then
    echo "Shard $i/$N failed (see $WORK/logs/${STAGE}-${TAG}.shard-${i}-of-${N}.log)" >&2
    FAIL=1
  fi
done

if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
echo "$(date -u +%FT%TZ) ALL $N shards of $STAGE completed successfully."
