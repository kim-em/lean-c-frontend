#!/usr/bin/env bash
# Erasing enumerated types (--erase-enums, Ast.Program.eraseEnums; issue
# #374), over the elaborator's and the interpreter's corpora: every program
# of tests/elab/{ok,warn}, tests/interp/{progs,ub,unsupported,floating,
# listorder,fenvemit,constfold} and tests/emitc/progs, with the flags its
# suite gives it (the dialect its first line names; -fpermissive, --no-check
# and --minimal-math where its first two lines ask for them):
#  * the erased program is well typed: `--emit=json` and `--emit=json
#    --erase-enums`, which runs the checker on the erased program, both
#    succeed;
#  * its static data are the same bytes: `--emit=data` and `--emit=data
#    --erase-enums` both succeed and write the same output;
#  * for the interpreter's corpora, it runs the same: `--run` and `--run
#    --erase-enums` both write a report (`run: ...`), the same one, with
#    the same status.
# Every program of these corpora elaborates and has its static data
# written, so a failure on both sides is a failure too.
# The count of programs whose encoding the erasure changes (those with a
# complete enumerated type) is reported, and must not be zero.
# JOBS (default 8) programs are checked at once.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
JOBS="${JOBS:-8}"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
export BIN TMP

check_one() {
  local kind=$1 f=$2
  local name=${f#"$ROOT"/tests/}
  local d; d=$(mktemp -d -p "$TMP")
  local first; first=$(head -2 "$f")
  local std; std=$(head -1 "$f" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  local flags=(-std="$std" -w)
  case $first in *-fpermissive*) flags+=(-fpermissive) ;; esac
  case $first in *--no-check*) flags+=(--no-check) ;; esac
  case $first in *--minimal-math*) flags+=(--minimal-math) ;; esac
  local tl; tl=$(echo "$first" | sed -n 's|.*time-limit: \([0-9]*\).*|\1|p'); tl=${tl:-120}
  local res=ok
  {
  "$BIN" "${flags[@]}" --emit=json "$f" > "$d/j0" 2> "$d/e0"; local r0=$?
  "$BIN" "${flags[@]}" --emit=json --erase-enums "$f" > "$d/j1" 2> "$d/e1"; local r1=$?
  if [ $r0 != 0 ] || [ $r1 != 0 ]; then
    echo "FAIL $name: --emit=json exits $r0, with --erase-enums $r1:"; head -5 "$d/e0" "$d/e1"; res=fail
  fi
  if [ $r0 = 0 ] && [ $r1 = 0 ] && ! cmp -s "$d/j0" "$d/j1"; then echo "CHANGED $name"; fi
  "$BIN" "${flags[@]}" --emit=data "$f" > "$d/d0" 2> /dev/null; r0=$?
  "$BIN" "${flags[@]}" --emit=data --erase-enums "$f" > "$d/d1" 2> /dev/null; r1=$?
  if [ $r0 != 0 ] || [ $r1 != 0 ] || ! cmp -s "$d/d0" "$d/d1"; then
    echo "FAIL $name: the static data differ (status $r0, with --erase-enums $r1)"; res=fail
  fi
  if [ "$kind" = interp ]; then
    timeout "$tl" "$BIN" "${flags[@]}" --run "$f" > "$d/r0" 2> /dev/null; r0=$?
    timeout "$tl" "$BIN" "${flags[@]}" --run --erase-enums "$f" > "$d/r1" 2> /dev/null; r1=$?
    if [ $r0 = 124 ] || [ $r1 = 124 ]; then
      echo "FAIL $name: --run timed out (status $r0, with --erase-enums $r1)"; res=fail
    elif ! head -1 "$d/r0" | grep -q '^run: ' || ! head -1 "$d/r1" | grep -q '^run: '; then
      echo "FAIL $name: --run writes no report (status $r0, with --erase-enums $r1)"; res=fail
    elif [ $r0 != $r1 ] || ! cmp -s "$d/r0" "$d/r1"; then
      echo "FAIL $name: the interpreter's reports differ (status $r0, with --erase-enums $r1):"
      diff "$d/r0" "$d/r1" | head -6; res=fail
    fi
  fi
  [ $res = ok ] && echo "PASS $name"
  } > "$d/log"
  cat "$d/log"
  rm -rf "$d"
}
export -f check_one
export ROOT

{
  for f in "$ROOT"/tests/elab/ok/*.c "$ROOT"/tests/elab/warn/*.c; do
    [ -e "$f" ] && printf 'elab\t%s\n' "$f"
  done
  for g in progs ub unsupported floating listorder fenvemit constfold; do
    for f in "$ROOT"/tests/interp/$g/*.c; do [ -e "$f" ] && printf 'interp\t%s\n' "$f"; done
  done
  for f in "$ROOT"/tests/emitc/progs/*.c; do [ -e "$f" ] && printf 'interp\t%s\n' "$f"; done
} > "$TMP/list"
total=$(wc -l < "$TMP/list")
tr '\t' '\n' < "$TMP/list" | xargs -d '\n' -n 2 -P "$JOBS" bash -c 'check_one "$1" "$2"' _ | tee "${EE_LOG:-/dev/null}" > "$TMP/out"
grep -v '^PASS\|^CHANGED' "$TMP/out"
pass=$(grep -c '^PASS' "$TMP/out"); changed=$(grep -c '^CHANGED' "$TMP/out")
echo "erase-enums: $pass/$total programs agree erased and unerased ($changed with a complete enumerated type)"
[ "$pass" = "$total" ] && [ "$changed" -gt 0 ]
