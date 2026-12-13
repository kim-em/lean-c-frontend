#!/usr/bin/env bash
# Determinism (PLAN.md, Testing 12): elaborating the same input twice gives
# byte-identical output, for every emit that has a stable format (summary,
# layout, data and json). The
# frontend elaborates sequentially; once function bodies are elaborated in
# parallel (Testing 11), the two runs use different parallelism settings.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; n=0
emits="summary layout data json"
# Every file in the corpus elaborates, so both runs must succeed; the
# summary always has a first line naming the file, so it is never empty.
for f in "$ROOT"/tests/elab/ok/*.c "$ROOT"/tests/staticdata/*.c "$ROOT"/tests/layout/*.c \
         "$ROOT"/tests/cli/*.c; do
  [ -e "$f" ] || continue
  # The dialect: the `/* lean-cfront: -std=STD */` first line, or the first
  # one of a `/* dialects: ... */` line (tests/layout), or gnu17.
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p')
  [ -z "$std" ] && std=$(sed -n 's|^/\* dialects: \([a-z0-9]*\).*\*/$|\1|p' "$f" | head -1)
  std=${std:-gnu17}
  for e in $emits; do
    "$BIN" -std="$std" -w --emit="$e" "$f" > "$WORK/a" 2> "$WORK/ea"; ca=$?
    "$BIN" -std="$std" -w --emit="$e" "$f" > "$WORK/b" 2> "$WORK/eb"; cb=$?
    if [ $ca -ne 0 ] || [ $cb -ne 0 ]; then
      echo "FAIL $(basename "$f") --emit=$e [-std=$std]: exit $ca, then $cb"; head -5 "$WORK/ea"; fail=1
    elif [ "$e" = summary ] && [ ! -s "$WORK/a" ]; then
      echo "FAIL $(basename "$f") --emit=$e [-std=$std]: no output"; fail=1
    elif ! cmp -s "$WORK/a" "$WORK/b" || ! cmp -s "$WORK/ea" "$WORK/eb"; then
      echo "FAIL $(basename "$f") --emit=$e [-std=$std]: two runs differ"
      diff "$WORK/a" "$WORK/b" | head -5; diff "$WORK/ea" "$WORK/eb" | head -5; fail=1
    fi
    n=$((n+1))
  done
done
# Self-test: the comparison detects a difference.
echo x > "$WORK/a"; echo y > "$WORK/b"
if cmp -s "$WORK/a" "$WORK/b"; then echo "FAIL self-test: cmp does not detect a difference"; fail=1; fi
[ $fail = 0 ] && echo "determinism: $n runs compared"
exit $fail
