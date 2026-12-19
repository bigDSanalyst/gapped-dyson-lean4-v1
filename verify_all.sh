#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

MODULES=(
  GappedDyson
  GappedDysonCrossover
  GappedDysonSharpness
  GappedDysonOperator
  GappedDysonMain
  GappedDysonDirac
  GappedDysonDiracLimit
  GappedDysonDiracSharpness
  GappedDysonDiracHigher
  GappedDysonDiscrete
)

mkdir -p .lake/build/lib/lean
LOG="verify_all_$(date +%Y%m%d_%H%M%S).log"
: > "$LOG"

FAILED=0
for f in "${MODULES[@]}"; do
  echo "=== $f ===" | tee -a "$LOG"
  if ! lake env lean -o ".lake/build/lib/lean/${f}.olean" "${f}.lean" 2>&1 | tee -a "$LOG"; then
    FAILED=1
  fi
done

if [ "$FAILED" -ne 0 ]; then
  echo "FAILURE: some modules failed to compile" >&2
  exit 1
fi
if grep -q "sorryAx" "$LOG"; then
  echo "FAILURE: sorryAx present in build output" >&2
  exit 1
fi
echo "OK: ${#MODULES[@]} modules verified, log -> $LOG"
