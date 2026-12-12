#!/usr/bin/env bash
# Robustness fuzzing (PLAN.md, Testing 7): grammar-based generation and
# token-level mutation of the parser corpus, through `lake exe fuzz`.
# CI runs fixed seeds; the nightly job (NIGHTLY=1) runs a larger random range.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
FUZZ="$ROOT/.lake/build/bin/fuzz"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
# The corpus: every parser fixture, preprocessed by the frontend in its own
# dialect (a first-line `/* lean-cfront: -std=STD */`, default gnu17), and
# grouped by dialect: each group is mutated, and the grammar generator run,
# in that dialect. A preprocessing failure, or an empty result, fails the
# test.
n=0; fixtures=0
for f in "$ROOT"/tests/parse/ok/*.c; do
  fixtures=$((fixtures+1))
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p')
  std=${std:-gnu17}
  mkdir -p "$WORK/$std"
  out="$WORK/$std/$(basename "$f" .c).i"
  if ! "$BIN" -std="$std" -E "$f" -o "$out"; then
    echo "FAIL: preprocessing $f for the fuzzing corpus"; exit 1
  fi
  if ! grep -qv '^#' "$out"; then
    echo "FAIL: preprocessing $f gave no tokens"; exit 1
  fi
  n=$((n+1))
done
[ "$n" -gt 0 ] && [ "$n" -eq "$fixtures" ] || { echo "FAIL: $n of $fixtures fixtures in the fuzzing corpus"; exit 1; }
# The per-case deadline is enforced: a case that never finishes fails, with
# the watchdog's status 1 (not the outer timeout's 124) and its message.
code=0
out=$(timeout 60 "$FUZZ" --check-deadline --time-limit 500 2>&1) || code=$?
if [ "$code" -ne 1 ] || ! echo "$out" | grep -q "still running at the deadline"; then
  echo "FAIL: the fuzzer's deadline is not enforced (exit $code):"; echo "$out"; exit 1
fi
if [ "${NIGHTLY:-}" = 1 ]; then
  seeds=$(python3 -c "import random; print(' '.join(str(random.randrange(1, 2**31)) for _ in range(20)))")
  count=5000
else
  seeds="1 2 3"
  count=1000
fi
export LEAN_ABORT_ON_PANIC=1
for dir in "$WORK"/*/; do
  std=$(basename "$dir")
  for s in $seeds; do
    out=$("$FUZZ" --std "$std" --seed "$s" --count "$count" --time-limit 5000 "$dir"*.i) || { echo "$out"; exit 1; }
    echo "$out"
    # One watchdog, not a thread per case.
    threads=$(echo "$out" | sed -n 's/.*; \([0-9]*\) threads$/\1/p')
    if [ -z "$threads" ] || [ "$threads" -gt 8 ]; then
      echo "FAIL: the fuzzer has ${threads:-?} threads"; exit 1
    fi
  done
done
