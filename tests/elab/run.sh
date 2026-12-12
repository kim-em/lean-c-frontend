#!/usr/bin/env bash
# Elaborator tests.
#  ok/*.c    elaborate without diagnostics, with the summary (--emit=summary)
#            in ok/*.summary, and GCC accepts them with -pedantic-errors in
#            the same dialect.
#  fail/*.c  fail (exit 1) with the diagnostic named on their first line,
#            `/* expect: ID [-std=STD] [gcc=FLAG] */`. Unless the ID is
#            `unsupported.*`, GCC must also reject the program with
#            -pedantic-errors (and FLAG, for a GCC warning that the frontend
#            treats as an error, such as -Werror=invalid-memory-model), so
#            each one is a genuine constraint violation or invalid use.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
DIR="$ROOT/tests/elab"
fail=0; pass=0
gccstd() { case $1 in c23) echo c2x ;; gnu23) echo gnu2x ;; *) echo "$1" ;; esac; }
# GCC before 13 lacks much of C23 (constexpr, nullptr, fixed enum types), so
# with it the GCC side of the C23 tests is skipped. CI runs GCC 15.
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
skipped=0
oldc23() { case $1 in c23|gnu23) [ "$gccmajor" -lt 13 ] ;; *) false ;; esac; }
for f in "$DIR"/ok/*.c; do
  [ -e "$f" ] || continue
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  if ! out=$("$BIN" -std="$std" --emit=summary "$f" 2>&1 >/dev/null) || [ -n "$out" ]; then
    echo "FAIL $(basename "$f") [-std=$std]:"; echo "$out" | head -10; fail=1; continue
  fi
  # The summary (without its first line, which names the file) must match
  # the expected one.
  if ! diff -u "${f%.c}.summary" <("$BIN" -std="$std" --emit=summary "$f" | tail -n +2) > "$DIR/.diff"; then
    echo "FAIL $(basename "$f"): summary differs from $(basename "${f%.c}").summary:"; head -30 "$DIR/.diff"; fail=1; continue
  fi
  if oldc23 "$std"; then skipped=$((skipped+1))
  elif ! "$GCC" -std="$(gccstd "$std")" -pedantic-errors -fsyntax-only "$f" 2> "$DIR/.gccerr"; then
    echo "FAIL $(basename "$f"): GCC rejects it:"; head -5 "$DIR/.gccerr"; fail=1; continue
  fi
  pass=$((pass+1))
done
for f in "$DIR"/fail/*.c; do
  first=$(head -1 "$f")
  id=$(echo "$first" | sed -n 's|.*expect: \([a-z0-9.-]*\).*|\1|p')
  std=$(echo "$first" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  gflag=$(echo "$first" | sed -n 's|.*gcc=\([^ ]*\).*|\1|p')
  out=$("$BIN" -std="$std" --emit=summary "$f" 2>&1); code=$?
  if [ $code -ne 1 ] || ! echo "$out" | grep -qF "[$id]"; then
    echo "FAIL $(basename "$f"): expected [$id] (exit 1), got exit $code:"; echo "$out" | head -5; fail=1; continue
  fi
  case $id in
    unsupported.*) ;;
    *) if "$GCC" -std="$(gccstd "$std")" -pedantic-errors $gflag -c -o /dev/null "$f" 2>/dev/null; then
         echo "FAIL $(basename "$f"): GCC accepts it, so [$id] is not a constraint violation"; fail=1; continue
       fi ;;
  esac
  pass=$((pass+1))
done
rm -f "$DIR/.gccerr" "$DIR/.diff"
echo "$pass elaborator tests passed$( [ $skipped -gt 0 ] && echo " (GCC $gccmajor: the GCC check of $skipped C23 ok tests skipped)")"
exit $fail
