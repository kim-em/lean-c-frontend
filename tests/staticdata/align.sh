#!/usr/bin/env bash
# The ABI's minimum alignment of objects with static storage
# (`Target.arrayObjectAlign`), against GCC as a black box: for each object
# of a generated translation unit, the alignment that `--emit=summary`
# records must be the ABI's minimum (or the explicit alignment), and at
# most that of the object's own section when GCC compiles the unit with -Os
# -fdata-sections (GCC never aligns an object below the ABI's minimum, but
# it may align it further for speed). Both sides must list exactly the
# generated objects.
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
# and not, initialised and zero, plus explicit alignments. Each is listed
# in expected.txt with the alignment the frontend must give it: its type's
# (or its explicit one, or the one an `aligned` attribute lowers it to), raised on x86-64 to 16 for an array of 16 bytes or
# more without an explicit alignment (_Alignas(0) is none).
x86=0; [ "${TARGET%-ldbl64}" = x86_64-linux ] && x86=1
: > "$WORK/expected.txt"
obj() {  # obj <declaration> <name> <size> <type alignment> <explicit alignment or 0>
  echo "$1" >> "$WORK/a.c"
  local al=$4
  if [ "$5" != 0 ]; then al=$5
  elif [ $x86 = 1 ] && [[ "$1" == *"$2["* ]] && [ "$3" -ge 16 ] && [ "$al" -lt 16 ]; then al=16; fi
  echo "$2 $al" >> "$WORK/expected.txt"
}
: > "$WORK/a.c"
for n in 1 7 8 15 16 17 31 32 33 64 100; do
  obj "char c$n[$n] = {1};" c$n $n 1 0
  obj "char z$n[$n];" z$n $n 1 0
  obj "struct s$n { char c[$n]; } t$n = {{1}};" t$n $n 1 0
done
for n in 4 7 8 9 16 33; do
  obj "short h$n[$n] = {1};" h$n $((2 * n)) 2 0
  obj "int i$n[$n];" i$n $((4 * n)) 4 0
done
obj "double d2[2] = {1};" d2 16 8 0
obj "long l1[1];" l1 8 8 0
obj "struct { char c; } u3[16];" u3 16 1 0
obj "_Alignas(4) char e16[16] = {1};" e16 16 1 4
obj "_Alignas(32) char e8[8] = {1};" e8 8 1 32
obj "_Alignas(0) char e0[16] = {1};" e0 16 1 0
# `aligned` on an object may lower its alignment below its type's (#350),
# where the type is complete and unless another declaration has none;
# `_Alignas` beside it gives the larger.
obj "long la4 __attribute__((aligned(4)));" la4 8 8 4
obj "__attribute__((aligned(4))) long lsp;" lsp 8 8 4
obj "long double lda2 __attribute__((aligned(2))) = 1;" lda2 16 16 2
obj "long lar[10] __attribute__((aligned(4))) = {1};" lar 80 8 4
obj "struct sl { long x; } sla __attribute__((aligned(2))) = {1};" sla 8 8 2
obj "_Alignas(8) long lae __attribute__((aligned(2)));" lae 8 8 8
obj "extern long rd1; long rd1 __attribute__((aligned(4)));" rd1 8 8 0
obj "long rd2 __attribute__((aligned(4))); extern long rd2 __attribute__((aligned(2)));" rd2 8 8 4
obj "struct si sinc __attribute__((aligned(2))); struct si { double d; };" sinc 8 8 0
obj "long ia[] __attribute__((aligned(2))) = {1};" ia 8 8 0
obj "extern long ib[2] __attribute__((aligned(2))); long ib[] __attribute__((aligned(2)));" ib 16 8 2
sort -o "$WORK/expected.txt" "$WORK/expected.txt"

if ! "$BIN" --target="$TARGET" --cc="$GCC" --emit=summary "$WORK/a.c" > "$WORK/summary.txt" 2> "$WORK/err.txt"; then
  echo "FAIL lean-cfront:"; head -5 "$WORK/err.txt"; exit 1
fi
sed -n 's/^object \([a-z0-9]*\):.* align \([0-9]*\)$/\1 \2/p' "$WORK/summary.txt" | sort > "$WORK/frontend.txt"
if ! "$GCC" -std=gnu17 -Os -fdata-sections -fno-common -c "$WORK/a.c" -o "$WORK/a.o" 2> "$WORK/err.txt"; then
  echo "FAIL $GCC:"; head -5 "$WORK/err.txt"; exit 1
fi
"$READELF" -SW "$WORK/a.o" |
  sed -n 's/^ *\[ *[0-9]*\] \.\(data\|bss\|rodata\)\.\([a-z0-9]*\) .* \([0-9]*\)$/\2 \3/p' | sort > "$WORK/gcc.txt"
# Both sides list exactly the expected objects, each once.
for side in frontend gcc; do
  if ! diff <(cut -d' ' -f1 "$WORK/expected.txt") <(cut -d' ' -f1 "$WORK/$side.txt") > "$WORK/names.diff"; then
    echo "FAIL object alignment ($TARGET): the $side objects are not the expected ones:"
    head -10 "$WORK/names.diff"; exit 1
  fi
done
n=$(wc -l < "$WORK/expected.txt")
# The frontend's alignment is exactly the expected one: the ABI's minimum
# and any explicit alignment, no more.
bad=$(join "$WORK/expected.txt" "$WORK/frontend.txt" |
  awk '$3 != $2 { print "  " $1 ": expected " $2 ", frontend " $3 }')
if [ -n "$bad" ]; then
  echo "FAIL object alignment ($TARGET):"; echo "$bad" | head -20; exit 1
fi
# GCC aligns each object at least as much; on AArch64, exactly as much.
exact=0; [ "$TARGET" = aarch64-linux ] && exact=1
bad=$(join "$WORK/gcc.txt" "$WORK/frontend.txt" |
  awk -v exact=$exact '$3 > $2 || (exact && $3 != $2) { print "  " $1 ": GCC " $2 ", frontend " $3 }')
if [ -n "$bad" ]; then
  echo "FAIL object alignment ($TARGET) against $GCC -Os:"; echo "$bad" | head -20; exit 1
fi
if [ $exact = 1 ]; then
  echo "ok object alignment ($TARGET): $n objects aligned as expected and as $GCC -Os aligns them"
else
  echo "ok object alignment ($TARGET): $n objects aligned as expected and at most as $GCC -Os aligns them"
fi
