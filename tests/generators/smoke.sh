#!/usr/bin/env bash
# Smoke test of the random program generators: one Csmith and one YARPGen
# (C mode) program at fixed seeds are generated, compiled and run with GCC,
# and preprocessed with the frontend's external preprocessor command.
# The differential tests on generated programs arrive with the interpreter
# (milestone 6).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
TOOLS_DIR="${TOOLS_DIR:-$HOME/.cache/lean-c-frontend-tools}"
CSMITH="$TOOLS_DIR/bin/csmith"
YARPGEN="$TOOLS_DIR/bin/yarpgen"
CSMITH_INC="$TOOLS_DIR/include"
for t in "$CSMITH" "$YARPGEN"; do
  [ -x "$t" ] || { echo "missing $t: run scripts/install-tools.sh"; exit 1; }
done
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Run the frontend's preprocessor command for a file: the command must be
# printed successfully and be non-empty, and must itself succeed.
preprocess() {  # preprocess <output> <lean-cfront args...>
  local out=$1 cmd; shift
  if ! cmd=$("$BIN" --print-cpp-command "$@"); then
    echo "FAIL: lean-cfront --print-cpp-command $* failed"; exit 1
  fi
  if [ -z "$cmd" ]; then
    echo "FAIL: lean-cfront --print-cpp-command $* printed nothing"; exit 1
  fi
  if ! eval "$cmd" > "$out"; then
    echo "FAIL: the preprocessor command for $* failed"; exit 1
  fi
}

"$CSMITH" --seed 1 > "$WORK/csmith.c"
gcc -O0 -w -I"$CSMITH_INC" "$WORK/csmith.c" -o "$WORK/csmith"
timeout 10 "$WORK/csmith" > "$WORK/csmith.out"
preprocess "$WORK/csmith.i" -I"$CSMITH_INC" "$WORK/csmith.c"
echo "ok csmith seed 1: $(cat "$WORK/csmith.out")"

mkdir "$WORK/y"
# Bounded array dimensions keep the data within the small code model.
"$YARPGEN" --std=c -s 1 --max-array-dims=3 --emit-pragmas=none -o "$WORK/y" > /dev/null
gcc -O0 -w "$WORK"/y/*.c -o "$WORK/yarpgen"
timeout 10 "$WORK/yarpgen" > "$WORK/yarpgen.out"
for f in "$WORK"/y/*.c; do
  preprocess /dev/null -I"$WORK/y" "$f"
done
echo "ok yarpgen seed 1: $(cat "$WORK/yarpgen.out")"
