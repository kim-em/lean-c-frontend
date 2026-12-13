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
  # The JSON encoding of every program decodes to the same program.
  for f in "$DIR"/*.c; do
    if ! out=$("$BIN" -std="$std" -w --emit=json-roundtrip "$f" 2>&1); then
      echo "FAIL $(basename "$f") [-std=$std]: JSON round trip:"; echo "$out" | head -5; fail=1
    fi
  done
done
for m in int addr size string; do
  if CFRONTEND_MUTATE=$m python3 "$DIR/crosscheck.py" "$BIN" gnu17 "$DIR/addresses.c" "$DIR/aggregates.c" > /dev/null; then
    echo "FAIL mutation '$m' was not detected"; fail=1
  else echo "ok mutation '$m' detected"; fi
done
[ $fail = 0 ] && echo "static data cross-checks passed"
exit $fail
