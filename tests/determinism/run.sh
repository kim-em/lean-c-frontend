#!/usr/bin/env bash
# Determinism (PLAN.md, Testing 12): elaborating the same input twice gives
# byte-identical output, for every emit that has a stable format. The
# frontend elaborates sequentially; once function bodies are elaborated in
# parallel (Testing 11), the two runs use different parallelism settings.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; n=0
emits="summary layout data"
for f in "$ROOT"/tests/elab/ok/*.c "$ROOT"/tests/staticdata/*.c "$ROOT"/tests/layout/*.c \
         "$ROOT"/tests/cli/*.c; do
  [ -e "$f" ] || continue
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  for e in $emits; do
    "$BIN" -std="$std" -w --emit="$e" "$f" > "$WORK/a" 2>&1; ca=$?
    "$BIN" -std="$std" -w --emit="$e" "$f" > "$WORK/b" 2>&1; cb=$?
    if [ $ca -ne $cb ] || ! cmp -s "$WORK/a" "$WORK/b"; then
      echo "FAIL $(basename "$f") --emit=$e: two runs differ"; diff "$WORK/a" "$WORK/b" | head -5; fail=1
    fi
    n=$((n+1))
  done
done
# Self-test: the comparison detects a difference.
echo x > "$WORK/a"; echo y > "$WORK/b"
if cmp -s "$WORK/a" "$WORK/b"; then echo "FAIL self-test: cmp does not detect a difference"; fail=1; fi
[ $fail = 0 ] && echo "determinism: $n runs compared"
exit $fail
