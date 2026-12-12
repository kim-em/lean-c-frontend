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
# The corpus: each default-dialect parser fixture, preprocessed by the
# frontend. A preprocessing failure, or an empty result, fails the test.
n=0
for f in "$ROOT"/tests/parse/ok/*.c; do
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p')
  [ -n "$std" ] && continue   # the fuzzer runs in the default dialect
  out="$WORK/$(basename "$f" .c).i"
  if ! "$BIN" -E "$f" -o "$out"; then
    echo "FAIL: preprocessing $f for the fuzzing corpus"; exit 1
  fi
  if ! grep -qv '^#' "$out"; then
    echo "FAIL: preprocessing $f gave no tokens"; exit 1
  fi
  n=$((n+1))
done
[ "$n" -gt 0 ] || { echo "FAIL: empty fuzzing corpus"; exit 1; }
# The per-case deadline is enforced: a case that never finishes fails.
if out=$(timeout 60 "$FUZZ" --check-deadline --time-limit 500 2>&1) \
    || ! echo "$out" | grep -q "still running at the deadline"; then
  echo "FAIL: the fuzzer's deadline is not enforced:"; echo "$out"; exit 1
fi
if [ "${NIGHTLY:-}" = 1 ]; then
  seeds=$(python3 -c "import random; print(' '.join(str(random.randrange(1, 2**31)) for _ in range(20)))")
  count=5000
else
  seeds="1 2 3"
  count=1000
fi
export LEAN_ABORT_ON_PANIC=1
for s in $seeds; do
  "$FUZZ" --seed "$s" --count "$count" --time-limit 5000 "$WORK"/*.i
done
