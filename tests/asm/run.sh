#!/usr/bin/env bash
# GNU asm statements (milestone 13, PLAN.md: Statements, Inline assembly),
# for the target CFRONTEND_TARGET (default x86_64-linux), with GCC (or $GCC,
# a compiler for the target) and CFRONTEND_RUN to run its programs (empty on
# the host, `qemu-aarch64 -L ...` for AArch64; tests/aarch64/run.sh sets
# them).
#  TARGET/*.c       programs whose asm statements the target executes:
#                   (a) the original, compiled by $GCC -O0, and the
#                   `--emit=c` output, compiled the same way, both run to
#                   completion, exit with status 0 and print TARGET/*.expected
#                   (the differential test available on the frontend side);
#                   (b) the output elaborates again without diagnostics, and
#                   printing it again is a fixed point;
#                   (c) the interpreter reports `unsupported asm`;
#                   (d) the JSON encoding decodes to the same program.
#  TARGET/fail/*.c  first line `/* expect: ID */`: the frontend rejects the
#                   program with that diagnostic (exit 1), and unless ID is
#                   `unsupported.*`, $GCC rejects it too (-c).
# tests/emitc/progs/asm_x86.c (the x86-64 corpus program) and
# tests/elab/ok/asm.c and tests/elab/fail/asm-*.c (target-independent
# forms, and x86-64 diagnostics) are checked by those suites.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
GCC="${GCC:-gcc}"
RUN="${CFRONTEND_RUN:-}"
DIR="$ROOT/tests/asm/$TARGET"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0
bad() { echo "FAIL $1: $2"; [ -n "${3:-}" ] && head -10 "$3" | sed 's/^/  /'; fail=1; }
fe() { "$BIN" --target="$TARGET" --cc="$GCC" "$@"; }
# Run a program: its stdout into $2, and print its exit status.
runprog() { local s; timeout 60 $RUN "$1" > "$2" 2> /dev/null; s=$?; echo "$s"; }
[ -d "$DIR" ] || { echo "no asm tests for $TARGET"; exit 1; }
for f in "$DIR"/*.c; do
  [ -e "$f" ] || continue
  n="$TARGET/$(basename "$f")"
  if ! "$GCC" -O0 -std=gnu17 -w -o "$WORK/orig" "$f" 2> "$WORK/err"; then bad "$n" "gcc rejects it" "$WORK/err"; continue; fi
  st=$(runprog "$WORK/orig" "$WORK/orig.out")
  # A launcher that fails, or a program that crashes, prints nothing and
  # does not exit with 0: neither run may count as an observation.
  if [ ! -f "${f%.c}.expected" ]; then bad "$n" "no ${f%.c}.expected"; continue; fi
  if [ "$st" != 0 ] || ! cmp -s "${f%.c}.expected" "$WORK/orig.out"; then
    bad "$n" "the original exits $st (or its stdout is not the .expected)"; diff "${f%.c}.expected" "$WORK/orig.out" | head -5; continue
  fi
  if ! fe --emit=c "$f" > "$WORK/e1.c" 2> "$WORK/err" || [ -s "$WORK/err" ]; then bad "$n" "--emit=c failed or warned" "$WORK/err"; continue; fi
  if ! "$GCC" -O0 -std=gnu17 -w -o "$WORK/emit" "$WORK/e1.c" 2> "$WORK/err"; then bad "$n" "gcc rejects the --emit=c output" "$WORK/err"; continue; fi
  est=$(runprog "$WORK/emit" "$WORK/emit.out")
  if [ "$st" != "$est" ] || ! cmp -s "$WORK/orig.out" "$WORK/emit.out"; then
    bad "$n" "the round trip exits $est, the original $st (or stdout differs)"; diff "$WORK/orig.out" "$WORK/emit.out" | head -5; continue
  fi
  if ! fe --emit=c "$WORK/e1.c" > "$WORK/e2.c" 2> "$WORK/err" || [ -s "$WORK/err" ]; then bad "$n" "the output does not elaborate cleanly" "$WORK/err"; continue; fi
  fe --emit=c "$WORK/e2.c" > "$WORK/e3.c" 2> /dev/null
  if ! cmp -s "$WORK/e2.c" "$WORK/e3.c"; then bad "$n" "printing is not a fixed point"; diff "$WORK/e2.c" "$WORK/e3.c" | head -5; continue; fi
  fe -w --run "$f" > "$WORK/run.out" 2> /dev/null
  if ! grep -q '^observation 1: unsupported asm ' "$WORK/run.out" || grep -q '^observation 2' "$WORK/run.out"; then
    bad "$n" "the interpreter does not report unsupported asm" "$WORK/run.out"; continue
  fi
  if ! out=$(fe -w --emit=json-roundtrip "$f" 2>&1); then bad "$n" "JSON round trip: $out"; continue; fi
  pass=$((pass+1))
done
for f in "$DIR"/fail/*.c; do
  [ -e "$f" ] || continue
  n="$TARGET/fail/$(basename "$f")"
  id=$(head -1 "$f" | sed -n 's|.*expect: \([a-z0-9.-]*\).*|\1|p')
  out=$(fe --emit=summary "$f" 2>&1); code=$?
  if [ $code -ne 1 ] || ! grep -qF "[$id]" <<< "$out"; then
    bad "$n" "expected [$id] (exit 1), got exit $code: $(head -3 <<< "$out")"; continue
  fi
  case $id in
    unsupported.*) ;;
    *) if "$GCC" -std=gnu17 -pedantic-errors -c -o /dev/null "$f" 2> /dev/null; then
         bad "$n" "GCC accepts it, so [$id] is not an error"; continue
       fi ;;
  esac
  pass=$((pass+1))
done
if [ $fail = 0 ]; then echo "asm tests ($TARGET): $pass passed"; else echo "asm tests ($TARGET): FAILED"; fi
exit $fail
