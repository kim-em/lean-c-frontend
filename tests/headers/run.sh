#!/usr/bin/env bash
# Header smoke test (PLAN.md, Testing 10).
#
# For every dialect:
#  1. an empty translation unit elaborates without diagnostics;
#  2. the headers available on this host are determined with a reference
#     probe that runs the host compiler ($CC, default cc) directly, in its
#     default configuration, on `#include <h>` for each header;
#  3. the frontend's `__has_include` must find exactly the available set;
#  4. a translation unit that includes every available header preprocesses
#     through the frontend (`lean-cfront -E`) without any diagnostic, and
#     every one of them appears in the output.
#  5. it lexes and parses without any diagnostic, and passes the
#     parser-level round trip;
#  6. the available headers, apart from the exclusions listed at step 6,
#     elaborate without any diagnostic, and pass the JSON round trip
#     (decode (encode p) = p).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# The C11 headers (C11 7.1.2), plus the C23 additions.
HEADERS_C11="assert.h complex.h ctype.h errno.h fenv.h float.h inttypes.h iso646.h
limits.h locale.h math.h setjmp.h signal.h stdalign.h stdarg.h stdatomic.h
stdbool.h stddef.h stdint.h stdio.h stdlib.h stdnoreturn.h string.h tgmath.h
threads.h time.h uchar.h wchar.h wctype.h"
HEADERS_C23="stdbit.h stdckdint.h"

# No header is excluded. <tgmath.h> is the frontend's own (glibc's cannot be
# preprocessed for this frontend; see docs/PREPROCESSING.md), and
# tests/headers/tgmath.sh checks its macros.

# CC is the reference compiler, and the frontend uses the same one (--cc),
# so that differences between compilers are not taken for regressions.
CC="${CC:-cc}"
fail=0
: > "$WORK/empty.c"
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
  # 1. Empty translation unit.
  if ! "$BIN" --cc="$CC" -std=$std "$WORK/empty.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] empty translation unit:"; cat "$WORK/err.txt"; fail=1
  fi
  hs="$HEADERS_C11"
  case $std in *23) hs="$hs $HEADERS_C23";; esac
  hoststd=$std
  case $std in
    *23) "$CC" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
  esac
  # 2. Reference probe: the host compiler on its own.
  avail=""
  for h in $hs; do
    if printf '#include <%s>\n' "$h" | env -u CPATH -u C_INCLUDE_PATH \
        "$CC" -std=$hoststd -E -x c - -o /dev/null 2> /dev/null; then
      avail="$avail $h"
    fi
  done
  # 3. The frontend's __has_include.
  for h in $hs; do
    printf '#if __has_include(<%s>)\nlean_cfront_has %s\n#endif\n' "$h" "$h"
  done > "$WORK/has.c"
  found=""
  if "$BIN" --cc="$CC" -std=$std -E "$WORK/has.c" > "$WORK/has.i" 2> "$WORK/err.txt" && [ ! -s "$WORK/err.txt" ]; then
    found=" $(awk '$1 == "lean_cfront_has" { print $2 }' "$WORK/has.i" | tr '\n' ' ' | sed 's/ $//')"
  else
    echo "FAIL [$std] __has_include probe:"; cat "$WORK/err.txt"; fail=1
  fi
  if [ "$found" != "$avail" ]; then
    echo "FAIL [$std] the frontend finds '$found', the host compiler '$avail'"; fail=1
  fi
  if [ -z "$avail" ]; then
    echo "FAIL [$std] the host compiler finds no standard header"; fail=1; continue
  fi
  # 4. Every available header, through the frontend.
  for h in $avail; do printf '#include <%s>\n' "$h"; done > "$WORK/all.c"
  if ! "$BIN" --cc="$CC" -std=$std -E "$WORK/all.c" > "$WORK/all.i" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] preprocessing every available standard header:"; cat "$WORK/err.txt"; fail=1
    continue
  fi
  n=0
  for h in $avail; do
    if grep -q "/$h\"" "$WORK/all.i"; then n=$((n+1)); else
      echo "FAIL [$std] $h does not appear in the preprocessed output"; fail=1
    fi
  done
  # 5. Lex and parse without any diagnostic, and pass the parser-level
  #    round trip.
  if ! "$BIN" --cc="$CC" -std=$std --emit=parse-roundtrip "$WORK/all.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] parsing every available standard header:"; head -20 "$WORK/err.txt"; fail=1
    continue
  fi
  rt=$(cat "$WORK/out.txt")
  # 6. Elaborate, without any diagnostic. Not elaborated, with the reason for
  #    each:
  #     complex.h    declares functions on _Complex types, which this frontend
  #                  rejects; it defines __STDC_NO_COMPLEX__, so by C11
  #                  6.10.8.3 it provides no complex types.
  #     tgmath.h     includes <complex.h>.
  #     stdatomic.h  needs _Atomic (milestone 9); until then the frontend
  #                  defines __STDC_NO_ATOMICS__ (C11 6.10.8.3).
  for h in $avail; do
    case " complex.h tgmath.h stdatomic.h " in *" $h "*) continue ;; esac
    printf '#include <%s>\n' "$h"
  done > "$WORK/elab.c"
  m=$(grep -c . "$WORK/elab.c" || true)
  if ! "$BIN" --cc="$CC" -std=$std --emit=summary "$WORK/elab.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] elaborating the available standard headers:"; head -20 "$WORK/err.txt"; fail=1
    continue
  fi
  if ! "$BIN" --cc="$CC" -std=$std --emit=json-roundtrip "$WORK/elab.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] JSON round trip of the available standard headers:"; head -20 "$WORK/err.txt"; fail=1
    continue
  fi
  echo "ok [$std] empty TU; $n of $(echo $avail | wc -w) available headers preprocessed cleanly, parsed and round-tripped ($rt); $m elaborated"
done
exit $fail
