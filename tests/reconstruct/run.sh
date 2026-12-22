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
# The report of a successful run: one line, `reconstruction ok: N nodes (...),
# E exact, R re-parsed`, with every count a number.
REPORT='^reconstruction ok: [0-9]+ nodes \([0-9]+ of several pieces, [0-9]+ with a macro invocation, [0-9]+ from several files\), [0-9]+ exact, [0-9]+ re-parsed$'
export REPORT
one() {
  local f=$1 std flags=() cpp out
  std=$(head -1 "$f" | grep -o -- '-std=[a-z0-9]*' | head -1 | sed 's/-std=//')
  case $f in */ldbl64/*) flags+=(-mlong-double-64) ;; esac
  for cpp in internal external; do
    local args=(-std="${std:-gnu17}" "${flags[@]}" --cpp=$cpp -w)
    out=$("$BIN" "${args[@]}" --emit=reconstruct "$f" 2>&1); local rc=$?
    # (The report after `::`, for the totals and fidelity.expected.) A run
    # that exits 0 without exactly one valid report fails.
    if [ $rc = 0 ]; then
      if [ "$(printf '%s\n' "$out" | wc -l)" = 1 ] && [[ $out =~ $REPORT ]]; then
        echo "ok $cpp $f :: $out"
      else
        echo "FAIL $cpp $f (exit 0 without a valid report)"; printf '%s\n' "$out" | head -8 | sed 's/^/  /'
      fi
      continue
    fi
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
# Self-test, first: a crash, a rejection that parsing does not give, and a
# success without a valid report (no output, a count that is not a number,
# two reports) are failures, not rejections; a rejection that parsing gives
# the same is one, and a valid report passes.
selftest() {
  local f="$work/self.c" fake="$work/fake" res
  echo "int x;" > "$f"
  mkdir -p "$fake"
  printf '#!/bin/sh\nkill -SEGV $$\n' > "$fake/crash"
  printf '#!/bin/sh\ncase "$*" in *reconstruct*) echo "lean-cfront: error: no" >&2; exit 1;; esac\nexit 0\n' > "$fake/only"
  printf '#!/bin/sh\necho "lean-cfront: error: no" >&2; exit 1\n' > "$fake/both"
  local good='reconstruction ok: 3 nodes (0 of several pieces, 0 with a macro invocation, 0 from several files), 3 exact, 1 re-parsed'
  printf '#!/bin/sh\nexit 0\n' > "$fake/silent"
  printf '#!/bin/sh\necho "reconstruction ok:  nodes (0 of several pieces, 0 with a macro invocation, 0 from several files), 3 exact, 1 re-parsed"\n' > "$fake/blank"
  printf '#!/bin/sh\necho "%s"; echo "%s"\n' "$good" "$good" > "$fake/twice"
  printf '#!/bin/sh\necho "%s"\n' "$good" > "$fake/good"
  chmod +x "$fake"/*
  for b in crash only both silent blank twice good; do
    res=$(BIN="$fake/$b" one "$f" | grep -o '^[a-zA-Z]*' | sort -u | tr '\n' ' ')
    case $b:$res in crash:"FAIL " | only:"FAIL " | both:"rejected " | silent:"FAIL " | blank:"FAIL " \
        | twice:"FAIL " | good:"ok ") ;;
      *) echo "FAIL the self-test: a frontend that does '$b' gives: $res"; exit 1 ;; esac
  done
}
selftest
find "$ROOT/tests" -name '*.c' \
    -not -path '*/aarch64/*' -not -path '*/realcode/*' -not -path '*/robustness/*' | sort \
  | xargs -P "$JOBS" -I{} bash -c 'one "$1"' _ {} > "$work/log" 2>&1
grep -v '^ok \|^rejected ' "$work/log"
# The nodes checked and re-parsed, over the runs that passed (each with a
# valid report, `one`), by preprocessor: a preprocessor that checks nothing,
# or totals that are not two numbers, fail.
totals() {
  grep "^ok $1 " "$work/log" | sed 's/.* :: //' |
    awk '!/^reconstruction ok: / { bad = 1 } { n += $3; r += $(NF-1) } END { if (bad) exit 1; print n + 0, r + 0 }'
}
low=0
ti=$(totals internal) || low=1; te=$(totals external) || low=1
read -r ni ri <<< "$ti"; read -r ne re <<< "$te"
num() { [[ $1 =~ ^[0-9]+$ ]] && [ "$1" -gt 0 ]; }
if [ $low = 1 ] || ! num "$ni" || ! num "$ri" || ! num "$ne" || ! num "$re"; then
  echo "FAIL a preprocessor checked no nodes or re-parsed none, or its totals are not numbers (--cpp=internal: '$ni' nodes, '$ri' re-parsed; --cpp=external: '$ne', '$re')"
  low=1
fi
# (The fixture's path is matched as text, not as a pattern.)
fid=$(for cpp in internal external; do
  echo "$cpp: $(awk -v p="ok $cpp $ROOT/tests/reconstruct/fidelity.c :: " 'index($0, p) == 1 { print substr($0, length(p) + 1) }' "$work/log")"; done)
if [ "$fid" != "$(cat "$ROOT/tests/reconstruct/fidelity.expected")" ]; then
  echo "FAIL tests/reconstruct/fidelity.c does not give fidelity.expected:"
  diff <(echo "$fid") "$ROOT/tests/reconstruct/fidelity.expected" | sed 's/^/  /'; low=1
fi
ok=$(grep -c '^ok ' "$work/log"); rej=$(grep -c '^rejected ' "$work/log"); nf=$(grep -c '^FAIL ' "$work/log")
oki=$(grep -c '^ok internal ' "$work/log"); oke=$(grep -c '^ok external ' "$work/log")
echo "reconstruction: $ok runs passed ($oki --cpp=internal, $oke --cpp=external; $ni and $ne nodes, $ri and $re re-parsed), $rej rejected before the test as parsing rejects them, $nf failed"
[ "$nf" = 0 ] && [ "$low" = 0 ] && [ "$oki" -gt 0 ] && [ "$oke" -gt 0 ]
