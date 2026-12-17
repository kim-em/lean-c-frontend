#!/usr/bin/env bash
# The reconstruction test (PLAN.md, Source fidelity; milestone 17) on the
# corpus, with both preprocessors: `--emit=reconstruct` checks, for every
# node of the syntax tree, its source text as pieces (with --cpp=internal),
# or its tokens' ranges in the preprocessed text (with --cpp=external), and
# re-parses every exact expression, statement and external declaration in
# its context. A fixture that the frontend rejects before the test (a
# parse or preprocessing error, as most of tests/*/fail are meant to give)
# is counted as rejected, not failed, when `--emit=parse` rejects it the
# same way (exit status 1, the same diagnostics): any other exit (a crash,
# an option refused, a rejection that parsing alone does not give) fails.
# Every other fixture must pass, and each preprocessor must pass some,
# with some nodes re-parsed. The fixture fidelity.c (pasted, stringised and
# __LINE__ tokens, nodes of macro and file pieces, an #include inside an
# initialiser) must give exactly fidelity.expected with each preprocessor.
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
    local args=(-std="${std:-gnu17}" "${flags[@]}" --cpp=$cpp -w)
    out=$("$BIN" "${args[@]}" --emit=reconstruct "$f" 2>&1); local rc=$?
    # (The statistics after `::`, for the totals and fidelity.expected.)
    if [ $rc = 0 ]; then echo "ok $cpp $f :: $out"; continue; fi
    ref=$("$BIN" "${args[@]}" --emit=parse -o /dev/null "$f" 2>&1); local rrc=$?
    if [ $rc = 1 ] && [ $rrc = 1 ] && [ "$out" = "$ref" ] &&
        ! echo "$out" | grep -q 'internal\.reconstruct\|reconstruction failures'; then
      echo "rejected $cpp $f"
    else
      echo "FAIL $cpp $f (exit $rc; --emit=parse: exit $rrc)"; echo "$out" | head -8 | sed 's/^/  /'
    fi
  done
}
export -f one
# Self-test, first: a crash, and a rejection that parsing does not give,
# are failures, not rejections; a rejection that parsing gives the same is
# one.
selftest() {
  local f="$work/self.c" fake="$work/fake" res
  echo "int x;" > "$f"
  mkdir -p "$fake"
  printf '#!/bin/sh\nkill -SEGV $$\n' > "$fake/crash"
  printf '#!/bin/sh\ncase "$*" in *reconstruct*) echo "lean-cfront: error: no" >&2; exit 1;; esac\nexit 0\n' > "$fake/only"
  printf '#!/bin/sh\necho "lean-cfront: error: no" >&2; exit 1\n' > "$fake/both"
  chmod +x "$fake"/*
  for b in crash only both; do
    res=$(BIN="$fake/$b" one "$f" | grep -o '^[a-zA-Z]*' | sort -u | tr '\n' ' ')
    case $b:$res in crash:"FAIL " | only:"FAIL " | both:"rejected ") ;;
      *) echo "FAIL the self-test: a frontend that does '$b' gives: $res"; exit 1 ;; esac
  done
}
selftest
find "$ROOT/tests" -name '*.c' \
    -not -path '*/aarch64/*' -not -path '*/realcode/*' -not -path '*/robustness/*' | sort \
  | xargs -P "$JOBS" -I{} bash -c 'one "$1"' _ {} > "$work/log" 2>&1
grep -v '^ok \|^rejected ' "$work/log"
# The nodes checked and re-parsed, over the runs that passed, by preprocessor:
# a preprocessor that checks nothing fails.
totals() {
  grep "^ok $1 " "$work/log" | sed 's/.* :: //' |
    awk '{ n += $3; r += $(NF-1) } END { print n + 0, r + 0 }'
}
read -r ni ri <<< "$(totals internal)"; read -r ne re <<< "$(totals external)"
low=0
if [ "$ni" = 0 ] || [ "$ri" = 0 ] || [ "$ne" = 0 ] || [ "$re" = 0 ]; then
  echo "FAIL a preprocessor checked no nodes or re-parsed none (--cpp=internal: $ni nodes, $ri re-parsed; --cpp=external: $ne, $re)"
  low=1
fi
fid=$(for cpp in internal external; do
  echo "$cpp: $(grep "^ok $cpp $ROOT/tests/reconstruct/fidelity.c :: " "$work/log" | sed 's/.* :: //')"; done)
if [ "$fid" != "$(cat "$ROOT/tests/reconstruct/fidelity.expected")" ]; then
  echo "FAIL tests/reconstruct/fidelity.c does not give fidelity.expected:"
  diff <(echo "$fid") "$ROOT/tests/reconstruct/fidelity.expected" | sed 's/^/  /'; low=1
fi
ok=$(grep -c '^ok ' "$work/log"); rej=$(grep -c '^rejected ' "$work/log"); nf=$(grep -c '^FAIL ' "$work/log")
oki=$(grep -c '^ok internal ' "$work/log"); oke=$(grep -c '^ok external ' "$work/log")
echo "reconstruction: $ok runs passed ($oki --cpp=internal, $oke --cpp=external; $ni and $ne nodes, $ri and $re re-parsed), $rej rejected before the test as parsing rejects them, $nf failed"
[ "$nf" = 0 ] && [ "$low" = 0 ] && [ "$oki" -gt 0 ] && [ "$oke" -gt 0 ]
