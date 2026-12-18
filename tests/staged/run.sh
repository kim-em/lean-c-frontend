#!/usr/bin/env bash
# The pre-split oracle of staged elaboration (PLAN.md, milestone 18): on
# every C file of the corpus (tests/**/*.c but tests/aarch64 and
# tests/realcode), with the built-in preprocessor, the AST JSON, the
# diagnostics (as JSON) and the exit status of `--emit=json
# --diagnostics=json` must hash to what the elaborator before the split
# gave, as recorded in tests/staged/oracle.txt. Because the recorded hashes
# come from another binary, a change to lowering that changes `elaborate`
# and `lower` alike cannot pass by agreeing with itself.
#
# Usage: run.sh                   check the built lean-cfront (or $LEAN_CFRONT)
#        run.sh --update BIN REV  record the outputs of BIN, a lean-cfront
#                                 built at commit REV (named in the first line)
# An intended change of output regenerates the oracle with --update from a
# binary of a commit before the split that has the change, or, once
# milestone 18's per-construct moves are done, retires it.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
ORACLE="$ROOT/tests/staged/oracle.txt"
mode=check
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
if [ "${1:-}" = --update ]; then mode=update; BIN=$2; REV=$3; fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export BIN
one() {  # one FILE: its relative path and hash
  local f=$1 std flags=()
  std=$(head -1 "$f" | grep -o -- '-std=[a-z0-9]*' | head -1 | sed 's/-std=//')
  case $f in */ldbl64/*) flags+=(-mlong-double-64) ;; esac
  local out
  out=$(cd "$(dirname "$f")" && { "$BIN" -std="${std:-gnu17}" "${flags[@]}" --cpp=internal --emit=json \
      --diagnostics=json "$(basename "$f")" 2>&1; echo "exit $?"; } | sha256sum | cut -c1-64)
  echo "${f#"$ROOT"/} $out"
}
export -f one
export ROOT
find "$ROOT/tests" -name '*.c' -not -path '*/aarch64/*' -not -path '*/realcode/*' | sort \
  | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/now"
if [ $mode = update ]; then
  { echo "# recorded by lean-cfront built at $REV, before the split; path sha256"; cat "$work/now"; } > "$ORACLE"
  echo "oracle: $(wc -l < "$work/now") files recorded"; exit 0
fi
grep -v '^#' "$ORACLE" > "$work/want"
fail=0
# Files added since the oracle was recorded are not compared; files it
# records must still exist.
missing=$(join -v1 "$work/want" "$work/now" | wc -l)
if [ "$missing" != 0 ]; then echo "FAIL $missing recorded files are missing:"; join -v1 "$work/want" "$work/now" | head -5; fail=1; fi
diffs=$(join "$work/want" "$work/now" | awk '$2 != $3 { print $1 }')
if [ -n "$diffs" ]; then
  echo "FAIL the output differs from the pre-split elaborator's on:"; echo "$diffs" | head -20; fail=1
fi
n=$(join "$work/want" "$work/now" | wc -l)
new=$(join -v2 "$work/want" "$work/now" | wc -l)
echo "staged elaboration oracle: $n files compared, $(echo -n "$diffs" | grep -c . ) different, $new newer than the oracle"
exit $fail
