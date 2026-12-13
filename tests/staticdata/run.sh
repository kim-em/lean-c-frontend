#!/usr/bin/env bash
# Static data cross-check against GCC (PLAN.md, Testing 4), plus mutation
# self-tests showing that the comparison rejects wrong data.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
DIR="$ROOT/tests/staticdata"
fail=0
for std in gnu17 gnu23; do
  python3 "$DIR/crosscheck.py" "$BIN" "$std" "$DIR"/*.c || fail=1
done
for m in int addr size string string-addend string-end; do
  if LCF_MUTATE=$m python3 "$DIR/crosscheck.py" "$BIN" gnu17 "$DIR/addresses.c" "$DIR/aggregates.c" > /dev/null; then
    echo "FAIL mutation '$m' was not detected"; fail=1
  else echo "ok mutation '$m' detected"; fi
done
[ $fail = 0 ] && echo "static data cross-checks passed"
exit $fail
