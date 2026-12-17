#!/usr/bin/env bash
# The reconstruction test (PLAN.md, Source fidelity; milestone 17) on the
# corpus, with both preprocessors: `--emit=reconstruct` checks, for every
# node of the syntax tree, its source text as pieces (with --cpp=internal),
# or its tokens' ranges in the preprocessed text (with --cpp=external), and
# re-parses every exact expression, statement and external declaration in
# its context. A fixture that the frontend rejects before the test (a
# parse or preprocessing error, as most of tests/*/fail are meant to give)
# is counted as rejected, not failed; every other fixture must pass.
# The dialect is the one on the fixture's first line (-std=STD), gnu17 by
# default; the fixtures of tests/ldbl64 are run with -mlong-double-64.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
JOBS="${CFRONTEND_JOBS:-$(n=$(nproc 2>/dev/null || echo 2); [ "$n" -gt 16 ] && n=16; echo "$n")}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export BIN work
one() {
  local f=$1 std flags=() cpp out
  std=$(head -1 "$f" | grep -o -- '-std=[a-z0-9]*' | head -1 | sed 's/-std=//')
  case $f in */ldbl64/*) flags+=(-mlong-double-64) ;; esac
  for cpp in internal external; do
    if out=$("$BIN" -std="${std:-gnu17}" "${flags[@]}" --cpp=$cpp -w --emit=reconstruct "$f" 2>&1); then
      echo "ok $cpp $f"
    elif echo "$out" | grep -q 'internal\.reconstruct\|reconstruction failures'; then
      echo "FAIL $cpp $f"; echo "$out" | head -8 | sed 's/^/  /'
    else
      echo "rejected $cpp $f"
    fi
  done
}
export -f one
find "$ROOT/tests" -name '*.c' \
    -not -path '*/aarch64/*' -not -path '*/realcode/*' -not -path '*/robustness/*' | sort \
  | xargs -P "$JOBS" -I{} bash -c 'one "$1"' _ {} > "$work/log" 2>&1
grep -v '^ok \|^rejected ' "$work/log"
ok=$(grep -c '^ok ' "$work/log"); rej=$(grep -c '^rejected ' "$work/log"); nf=$(grep -c '^FAIL ' "$work/log")
echo "reconstruction: $ok runs passed, $rej rejected before the test, $nf failed"
[ "$nf" = 0 ] && [ "$ok" -gt 0 ]
