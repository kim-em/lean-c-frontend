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
    # (-fcommon where the first line names it, as crosscheck.py.)
    fc=(); head -1 "$f" | grep -q -- -fcommon && fc=(-fcommon)
    if ! out=$("$BIN" -std="$std" -w "${fc[@]}" --emit=json-roundtrip "$f" 2>&1); then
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
# The address of a file-scope object taken for that of a block-scope
# static of its name (#363): detected as that address.
out=$(CFRONTEND_MUTATE=static-target python3 "$DIR/crosscheck.py" "$BIN" gnu17 "$DIR/static-shadow.c")
if [ $? = 1 ] && printf '%s\n' "$out" | grep -qE ': address x\.f\.[0-9]+\+0, GCC x\+0$'; then
  echo "ok mutation 'static-target' detected"
else
  echo "FAIL mutation 'static-target' was not detected as expected:"; printf '%s\n' "$out" | head -5 | sed 's/^/  /'; fail=1
fi
# Each common-symbol mutation must be detected as the mismatch it makes,
# for the object it changed (crosscheck.py prints `mutated NAME`), with
# the corpus exemptions too.
for corpus in "" 1; do
  for m in common-align common-size common-kind common-undefined common-missing not-common; do
    out=$(CFRONTEND_CORPUS=$corpus CFRONTEND_MUTATE=$m python3 "$DIR/crosscheck.py" "$BIN" gnu17 "$DIR/common.c")
    rc=$?
    n=$(printf '%s\n' "$out" | sed -n 's/^mutated //p' | head -1)
    case $m in
      common-align|common-size) want="$n: common, size" ;;
      common-kind) want="$n: zero, but GCC makes it a common symbol" ;;
      common-undefined) want="$n: undefined, but GCC makes it a common symbol" ;;
      common-missing) want="GCC makes $n a common symbol, the frontend has no such object" ;;
      not-common) want="$n: a common symbol, but GCC does not make it one" ;;
    esac
    if [ $rc = 1 ] && [ -n "$n" ] && printf '%s\n' "$out" | grep -qF "$want"; then
      echo "ok mutation '$m'${corpus:+ (corpus)} detected"
    else
      echo "FAIL mutation '$m'${corpus:+ (corpus)} was not detected as expected (exit $rc):"
      printf '%s\n' "$out" | head -5 | sed 's/^/  /'; fail=1
    fi
  done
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
