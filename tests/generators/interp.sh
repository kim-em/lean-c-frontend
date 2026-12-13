#!/usr/bin/env bash
# Differential tests on generated programs (PLAN.md, Testing 2): Csmith and
# YARPGen (C mode) programs are run by GCC -O0 and by the interpreter
# (`lean-cfront --run`). The interpreter must report no undefined behaviour
# (and nothing unsupported) on a generated program, and GCC's stdout and
# exit status must be among its observations (tests/interp/compare.py).
# A run that is out of fuel, or that does not finish in the time limit, is
# skipped, never passed or failed.
#
# CI runs fixed seeds, which must all elaborate. With NIGHTLY=1, a larger
# range of seeds that changes every day (GEN_SEED_BASE, default the date)
# is run as well; there, programs the elaborator rejects are counted and
# skipped (Csmith often compares pointers to differently qualified types,
# which GCC accepts with a warning and C11 6.5.9p2 does not allow).
# A YARPGen program is two files (driver.c and func.c, which includes
# init.h): they are concatenated into one translation unit.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
TOOLS_DIR="${TOOLS_DIR:-$HOME/.cache/cfrontend-tools}"
CSMITH="$TOOLS_DIR/bin/csmith"
YARPGEN="$TOOLS_DIR/bin/yarpgen"
CSMITH_INC="$TOOLS_DIR/include"
for t in "$CSMITH" "$YARPGEN"; do
  [ -x "$t" ] || { echo "missing $t: run scripts/install-tools.sh"; exit 1; }
done
CMP=(python3 -I "$ROOT/tests/interp/compare.py")
RUNPROG=(python3 -I "$ROOT/tests/interp/runprog.py")
LIMIT="${GEN_TIME_LIMIT:-120}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0; skipped=0; rejected=0

# check <name> <must-elaborate> <source> <include-dir>
check() {
  local name=$1 must=$2 src=$3 inc=$4
  if ! gcc -O0 -w -I"$inc" "$src" -o "$WORK/prog" 2> "$WORK/gccerr"; then
    echo "FAIL $name: gcc rejects it"; head -3 "$WORK/gccerr"; fail=1; return
  fi
  local status
  status=$("${RUNPROG[@]}" "$WORK/prog" "$WORK/gcc.out")
  if [ "$status" = timeout ]; then skipped=$((skipped+1)); echo "SKIP $name: gcc's program timed out"; return; fi
  timeout "$LIMIT" "$BIN" -w -I"$inc" --run "$src" > "$WORK/run.out" 2> "$WORK/run.err"; local rc=$?
  if ! head -c 5 "$WORK/run.out" | grep -q '^run: '; then
    if [ $rc -eq 124 ]; then skipped=$((skipped+1)); echo "SKIP $name: the interpreter did not finish in ${LIMIT}s"; return; fi
    if [ "$must" = no ] && [ $rc -eq 1 ] && grep -q 'error:' "$WORK/run.err" && ! grep -q '\[internal' "$WORK/run.err"; then
      rejected=$((rejected+1)); return
    fi
    echo "FAIL $name: no report (exit $rc):"; head -3 "$WORK/run.err"; fail=1; return
  fi
  local detail r
  detail=$("${CMP[@]}" prog "$WORK/run.out" "$WORK/gcc.out" "$status"); r=$?
  case $r in
    0) pass=$((pass+1)) ;;
    2) skipped=$((skipped+1)); echo "SKIP $name: $detail" ;;
    *) echo "FAIL $name: $detail"; fail=1 ;;
  esac
}

csmith() {  # csmith <seed> <must-elaborate>
  "$CSMITH" --no-packed-struct --seed "$1" > "$WORK/cs.c" || { echo "FAIL csmith seed $1: csmith failed"; fail=1; return; }
  check "csmith seed $1" "$2" "$WORK/cs.c" "$CSMITH_INC"
}

yarpgen() {  # yarpgen <seed> <must-elaborate>
  rm -rf "$WORK/y"; mkdir "$WORK/y"
  # Bounded array dimensions keep the data within the small code model.
  "$YARPGEN" --std=c -s "$1" --max-array-dims=3 --emit-pragmas=none -o "$WORK/y" > /dev/null ||
    { echo "FAIL yarpgen seed $1: yarpgen failed"; fail=1; return; }
  cat "$WORK/y/driver.c" "$WORK/y/func.c" > "$WORK/y/all.c"
  check "yarpgen seed $1" "$2" "$WORK/y/all.c" "$WORK/y"
}

for s in 1 3 6 18 20; do csmith "$s" yes; done
for s in 1 3 4 5 7 8; do yarpgen "$s" yes; done
if [ "${NIGHTLY:-0}" = 1 ]; then
  base="${GEN_SEED_BASE:-$(date -u +%Y%m%d)}"
  n="${GEN_COUNT:-100}"
  echo "nightly range: seeds $base to $((base + n - 1))"
  for s in $(seq "$base" $((base + n - 1))); do csmith "$s" no; yarpgen "$s" no; done
fi
echo "generated programs: $pass agree with gcc, $skipped skipped (out of fuel or time), $rejected not elaborated (nightly range)"
exit $fail
