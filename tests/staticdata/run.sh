#!/usr/bin/env bash
# Static data cross-check against GCC (PLAN.md, Testing 4), plus mutation
# self-tests showing that the comparison rejects wrong data, and the
# alignment of objects with static storage (align.sh).
#
# For the second target (PLAN.md, Testing 13): CFRONTEND_TARGET names it, and GCC,
# READELF and OBJCOPY are its tools (see crosscheck.py):
#   CFRONTEND_TARGET=aarch64-linux GCC=aarch64-linux-gnu-gcc \
#     READELF=aarch64-linux-gnu-readelf OBJCOPY=aarch64-linux-gnu-objcopy tests/staticdata/run.sh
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
"$DIR/align.sh" || fail=1
for m in int addr size string string-addend string-end; do
  if CFRONTEND_MUTATE=$m python3 "$DIR/crosscheck.py" "$BIN" gnu17 "$DIR/addresses.c" "$DIR/aggregates.c" > /dev/null; then
    echo "FAIL mutation '$m' was not detected"; fail=1
  else echo "ok mutation '$m' detected"; fi
done
for m in common-align common-kind not-common; do
  if CFRONTEND_MUTATE=$m python3 "$DIR/crosscheck.py" "$BIN" gnu17 "$DIR/common.c" > /dev/null; then
    echo "FAIL mutation '$m' was not detected"; fail=1
  else echo "ok mutation '$m' detected"; fi
done
# Padding, unnamed bit-fields and inactive union bytes are not compared:
# changing them must not be detected, and the fixture must have some, on
# the target and with the compiler that the mutation uses.
topts=()
[ -n "${CFRONTEND_TARGET:-}" ] && topts=(--target="$CFRONTEND_TARGET" --cc="${GCC:-gcc}")
if ! CFRONTEND_MUTATE=unspecified python3 "$DIR/crosscheck.py" "$BIN" gnu17 "$DIR/aggregates.c" > /dev/null; then
  echo "FAIL mutation 'unspecified' (bits C leaves unspecified) was detected"; fail=1
elif ! "$BIN" "${topts[@]}" --emit=data "$DIR/aggregates.c" | grep '^  defined ' | grep -qv '^  defined \(ff\)*$'; then
  echo "FAIL aggregates.c has no unspecified bits for the 'unspecified' mutation"; fail=1
else echo "ok mutation 'unspecified' ignored"; fi
[ $fail = 0 ] && echo "static data cross-checks (${CFRONTEND_TARGET:-x86_64-linux}) passed"
exit $fail
