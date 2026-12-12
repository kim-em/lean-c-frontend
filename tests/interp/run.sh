#!/usr/bin/env bash
# Interpreter tests (PLAN.md, Semantics).
#  progs/*.c        defined programs: GCC -O0's stdout and exit status must be
#                   among the interpreter's permitted observations, and no
#                   observation may be ub or unsupported. Out-of-fuel runs are
#                   skipped, never passed or failed. Every program also passes
#                   the constant-folding property check (--emit=constfold-check).
#  ub/*.c           first line `/* expect-ub: REASON */`: every observation is
#                   `ub REASON`.
#  unsupported/*.c  first line `/* expect-unsupported: WHAT */`: every
#                   observation is `unsupported WHAT`.
#  tests/emitc/progs/*.c, when that directory exists, are run like progs.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
DIR="$ROOT/tests/interp"
CMP=(python3 -I "$DIR/compare.py")
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
fail=0; ppass=0; ptotal=0; skipped=0; upass=0; utotal=0; npass=0; ntotal=0; folded=0

progs=("$DIR"/progs/*.c)
if [ -d "$ROOT/tests/emitc/progs" ]; then progs+=("$ROOT"/tests/emitc/progs/*.c); fi
for f in "${progs[@]}"; do
  [ -e "$f" ] || continue
  name=${f#"$ROOT"/tests/}
  ptotal=$((ptotal+1))
  if ! "$GCC" -O0 -std=gnu17 -w -o "$TMP/prog" "$f" 2> "$TMP/gccerr"; then
    echo "FAIL $name: gcc rejects it:"; head -5 "$TMP/gccerr"; fail=1; continue
  fi
  { timeout 60 "$TMP/prog" > "$TMP/gcc.out" 2>/dev/null; } 2>/dev/null; status=$?
  timeout 120 "$BIN" -w --run "$f" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
  if ! head -c 5 "$TMP/run.out" | grep -q '^run: '; then
    # No report: an elaboration error, a crash or the timeout.
    echo "FAIL $name: interpreter produced no report (exit $rc):"; head -5 "$TMP/run.err"; fail=1; continue
  fi
  detail=$("${CMP[@]}" prog "$TMP/run.out" "$TMP/gcc.out" "$status"); r=$?
  case $r in
    0) ppass=$((ppass+1)) ;;
    2) skipped=$((skipped+1)); echo "SKIP $name: $detail" ;;
    *) echo "FAIL $name: $detail"; fail=1 ;;
  esac
  cf=$(timeout 120 "$BIN" -w --emit=constfold-check "$f" 2>&1); r=$?
  n=$(echo "$cf" | sed -n 's/^constfold: \([0-9]*\) checked, \([0-9]*\) mismatches$/\1/p' | head -1)
  if [ $r -ne 0 ] || [ -z "$n" ]; then
    echo "FAIL $name: constant folding check:"; echo "$cf" | head -5; fail=1
  else
    folded=$((folded+n))
  fi
done

for f in "$DIR"/ub/*.c; do
  [ -e "$f" ] || continue
  utotal=$((utotal+1))
  reason=$(head -1 "$f" | sed -n 's|.*expect-ub: \([a-z0-9-]*\).*|\1|p')
  timeout 120 "$BIN" -w --run "$f" > "$TMP/run.out" 2> "$TMP/run.err"
  if detail=$("${CMP[@]}" ub "$TMP/run.out" "$reason"); then upass=$((upass+1))
  else echo "FAIL ub/$(basename "$f"): $detail"; head -3 "$TMP/run.err"; fail=1; fi
done

for f in "$DIR"/unsupported/*.c; do
  [ -e "$f" ] || continue
  ntotal=$((ntotal+1))
  what=$(head -1 "$f" | sed -n 's|.*expect-unsupported: \([a-z0-9-]*\).*|\1|p')
  timeout 120 "$BIN" -w --run "$f" > "$TMP/run.out" 2> "$TMP/run.err"
  if detail=$("${CMP[@]}" unsupported "$TMP/run.out" "$what"); then npass=$((npass+1))
  else echo "FAIL unsupported/$(basename "$f"): $detail"; head -3 "$TMP/run.err"; fail=1; fi
done

if [ "$folded" -eq 0 ]; then
  echo "FAIL constant folding: no integer constant expressions were checked"; fail=1
fi
echo "interpreter: $ppass/$ptotal programs agree with gcc ($skipped skipped, out of fuel), $upass/$utotal ub tests, $npass/$ntotal unsupported tests, constfold: $folded checked"
exit $fail
