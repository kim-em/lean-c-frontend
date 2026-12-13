#!/usr/bin/env bash
# The ABI's minimum alignment of objects with static storage
# (`Target.arrayObjectAlign`), against GCC as a black box: for each object
# of a generated translation unit, the alignment that `--emit=summary`
# records must be at most that of the object's own section when GCC
# compiles the unit with -Os -fdata-sections (GCC never aligns an object
# below the ABI's minimum, but it may align it further for speed).
#
# x86-64 (System V AMD64 ABI §3.1.2): an array of 16 bytes or more is
# aligned to at least 16 (GCC also gives char arrays 8 or 32 there, at
# -Os too). AArch64 (AAPCS64): no such minimum; at -Os GCC aligns every
# object by its type alone (at -O0 and -O2 it over-aligns them), so there
# the alignments must be equal, which shows that the minimum is none.
#
# CFRONTEND_TARGET and GCC select the target and its compiler, READELF its
# readelf, as for tests/staticdata/run.sh.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
READELF="${READELF:-readelf}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Objects around the x86-64 threshold, of several element types, arrays
# and not, initialised and zero, plus an explicit alignment.
{
  for n in 1 7 8 15 16 17 31 32 33 64 100; do
    echo "char c$n[$n] = {1};"
    echo "char z$n[$n];"
    echo "struct s$n { char c[$n]; } t$n = {{1}};"
  done
  for n in 4 7 8 9 16 33; do
    echo "short h$n[$n] = {1};"
    echo "int i$n[$n];"
  done
  echo "double d2[2] = {1};"
  echo "long l1[1];"
  echo "struct { char c; } u3[16];"
  echo "_Alignas(4) char e16[16] = {1};"
  echo "_Alignas(32) char e8[8] = {1};"
} > "$WORK/a.c"

if ! "$BIN" --target="$TARGET" --cc="$GCC" --emit=summary "$WORK/a.c" > "$WORK/summary.txt" 2> "$WORK/err.txt"; then
  echo "FAIL lean-cfront:"; head -5 "$WORK/err.txt"; exit 1
fi
sed -n 's/^object \([a-z0-9]*\):.* align \([0-9]*\)$/\1 \2/p' "$WORK/summary.txt" | sort > "$WORK/frontend.txt"
if ! "$GCC" -std=gnu17 -Os -fdata-sections -fno-common -c "$WORK/a.c" -o "$WORK/a.o" 2> "$WORK/err.txt"; then
  echo "FAIL $GCC:"; head -5 "$WORK/err.txt"; exit 1
fi
"$READELF" -SW "$WORK/a.o" |
  sed -n 's/^ *\[ *[0-9]*\] \.\(data\|bss\|rodata\)\.\([a-z0-9]*\) .* \([0-9]*\)$/\2 \3/p' | sort > "$WORK/gcc.txt"
n=$(wc -l < "$WORK/frontend.txt")
if [ "$n" -lt 50 ] || [ "$(wc -l < "$WORK/gcc.txt")" != "$n" ]; then
  echo "FAIL object alignment ($TARGET): $n objects from the frontend, $(wc -l < "$WORK/gcc.txt") from $GCC"
  exit 1
fi
exact=0; [ "$TARGET" = aarch64-linux ] && exact=1
bad=$(join "$WORK/gcc.txt" "$WORK/frontend.txt" |
  awk -v exact=$exact '$3 > $2 || (exact && $3 != $2) { print "  " $1 ": GCC " $2 ", frontend " $3 }')
if [ -n "$bad" ]; then
  echo "FAIL object alignment ($TARGET) against $GCC -Os:"; echo "$bad" | head -20; exit 1
fi
if [ $exact = 1 ]; then
  echo "ok object alignment ($TARGET): $n objects aligned as $GCC -Os aligns them"
else
  echo "ok object alignment ($TARGET): $n objects aligned at most as $GCC -Os aligns them"
fi
