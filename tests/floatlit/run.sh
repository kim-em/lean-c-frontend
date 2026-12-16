#!/usr/bin/env bash
# Floating literals against the C library (PLAN.md, Testing 1): each
# spelling from lits.py (fixed edge cases, midpoints and their neighbours,
# subnormals, overflow, and seeded random ones) is written in a C file as a
# `float` literal (`f` suffix), a `double` literal and a `long double`
# literal (`L` suffix: the x87 extended format of x86_64-linux), and the bit
# patterns the frontend puts in the static data (`--emit=data`) are compared
# with what strtof, strtod and strtold (each called directly, never through
# another format) give for the same spelling. SEED picks the random
# spellings.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
DIR="$ROOT/tests/floatlit"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -I "$DIR/lits.py" "${SEED:-1}" > "$work/lits.txt" || { echo "FAIL generating spellings"; exit 1; }
awk '{ printf "float f%d = %sf;\ndouble d%d = %s;\nlong double l%d = %sL;\n", NR - 1, $0, NR - 1, $0, NR - 1, $0 }' "$work/lits.txt" > "$work/lits.c"
"$BIN" -w --emit=data "$work/lits.c" > "$work/data.txt" 2> "$work/err.txt" ||
  { echo "FAIL the frontend rejected the literals:"; head -5 "$work/err.txt"; exit 1; }
"$GCC" -O0 -o "$work/oracle" "$DIR/oracle.c" || { echo "FAIL compiling the oracle"; exit 1; }
"$work/oracle" < "$work/lits.txt" > "$work/oracle.txt" || { echo "FAIL running the oracle"; exit 1; }
python3 -I "$DIR/compare.py" "$work/lits.txt" "$work/data.txt" "$work/oracle.txt"
