#!/usr/bin/env bash
# Parser tests.
#  ok/*.c    parse without diagnostics (stderr must be empty: warnings exit
#            0 too), and pass the parser-level round trip
#            (print, re-parse, equal trees, idempotent printing). Unless the
#            file asks for C23, GCC must also accept it (-fsyntax-only), so
#            the corpus is valid C. A first-line comment
#            `/* lean-cfront: -std=STD */` selects the dialect.
#  fail/*.c  fail with the diagnostic named on their first line.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
DIR="$ROOT/tests/parse"
fail=0; pass=0
for f in "$DIR"/ok/*.c; do
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p')
  std=${std:-gnu17}
  if ! out=$("$BIN" -std="$std" --emit=parse-roundtrip "$f" 2> /tmp/lcferr.$$) \
      || [ -s /tmp/lcferr.$$ ]; then
    echo "FAIL $(basename "$f") [-std=$std]:"; echo "$out" | head -5; head -20 /tmp/lcferr.$$; fail=1
  else pass=$((pass+1)); fi
  case $std in
    *23) ;;
    *) if ! gcc -std="$std" -fsyntax-only -w "$f" 2> /tmp/gccerr.$$; then
         echo "FAIL $(basename "$f"): GCC rejects it:"; head -5 /tmp/gccerr.$$; fail=1
       fi ;;
  esac
done
rm -f /tmp/gccerr.$$ /tmp/lcferr.$$
for f in "$DIR"/fail/*.c; do
  first=$(head -1 "$f")
  id=$(echo "$first" | sed -n 's|.*expect: \([a-z0-9.-]*\).*|\1|p')
  std=$(echo "$first" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p')
  std=${std:-gnu17}
  out=$("$BIN" -std="$std" --emit=parse "$f" 2>&1); code=$?
  if [ $code -ne 1 ] || ! echo "$out" | grep -qF "[$id]"; then
    echo "FAIL $(basename "$f"): expected [$id] (exit 1), got exit $code:"; echo "$out" | head -5; fail=1
  else pass=$((pass+1)); fi
done
echo "$pass parser tests passed"
exit $fail
