#!/usr/bin/env bash
# Header smoke test (PLAN.md, Testing 10).
#
# For every dialect:
#  1. an empty translation unit elaborates without diagnostics;
#  2. the headers available on this host are determined with a reference
#     probe that runs the host compiler ($CC, default cc) directly, in its
#     default configuration, on `#include <h>` for each header of the whole
#     list (the C11 headers and the C23 additions, in every dialect: a host
#     may provide a C23 header in earlier dialects too, and this probe
#     decides);
#  3. the frontend's `__has_include` must find exactly the available set;
#  4. a translation unit that includes every available header preprocesses
#     through the frontend (`lean-cfront -E`) without any diagnostic, and
#     every one of them appears in the output;
#  5. every available header preprocesses on its own without any
#     diagnostic, and none expands to `_Imaginary`, which the frontend
#     rejects (complex types are accepted since milestone 14; the report
#     counts the headers that use them).
#  6. the available headers lex and parse together without any diagnostic,
#     and pass the parser-level round trip.
#  7. the available headers, except those of NOT_ELABORATED and
#     NOT_YET_ELABORATED, elaborate together without any diagnostic, and
#     pass the JSON round trip (decode (encode p) = p);
#  8. so do they with glibc's fortification wrappers
#     (-D_FORTIFY_SOURCE=1 or 2 -D__OPTIMIZE__), which must be enabled
#     (the summary declares __memcpy_chk, which glibc's memcpy calls).
#
# CFRONTEND_TARGET selects the target (default x86_64-linux), with CC a compiler
# for it: CFRONTEND_TARGET=aarch64-linux CC=aarch64-linux-gnu-gcc tests/headers/run.sh
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# The C11 headers (C11 7.1.2), plus the C23 additions, all probed in every
# dialect.
HEADERS="assert.h complex.h ctype.h errno.h fenv.h float.h inttypes.h iso646.h
limits.h locale.h math.h setjmp.h signal.h stdalign.h stdarg.h stdatomic.h
stdbool.h stddef.h stdint.h stdio.h stdlib.h stdnoreturn.h string.h tgmath.h
threads.h time.h uchar.h wchar.h wctype.h stdbit.h stdckdint.h"

# No header is excluded from preprocessing. <tgmath.h> is the frontend's own
# (glibc's cannot be preprocessed for this frontend; see
# docs/PREPROCESSING.md), and tests/headers/tgmath.sh checks its macros.
#
# Excluded from elaboration, with the reason for each (PLAN.md, Definition
# of done: every exclusion is listed with its reason): none (<complex.h>
# elaborates since milestone 14).
NOT_ELABORATED=""
# Not elaborated until a later milestone, with the reason for each (none:
# <stdatomic.h> elaborates since milestone 9).
NOT_YET_ELABORATED=""

# CC is the reference compiler, and the frontend uses the same one (--cc),
# so that differences between compilers are not taken for regressions.
CC="${CC:-cc}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
fail=0
: > "$WORK/empty.c"
for std in c99 c11 c17 c23 gnu99 gnu11 gnu17 gnu23; do
  # 1. Empty translation unit.
  if ! "$BIN" --target="$TARGET" --cc="$CC" -std=$std "$WORK/empty.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] empty translation unit:"; cat "$WORK/err.txt"; fail=1
  fi
  hs="$HEADERS"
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
  if "$BIN" --target="$TARGET" --cc="$CC" -std=$std -E "$WORK/has.c" > "$WORK/has.i" 2> "$WORK/err.txt" && [ ! -s "$WORK/err.txt" ]; then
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
  if ! "$BIN" --target="$TARGET" --cc="$CC" -std=$std -E "$WORK/all.c" > "$WORK/all.i" 2> "$WORK/err.txt" \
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
  # 5. Header by header; _Imaginary, which the frontend rejects, nowhere.
  excluded=""; clean=0
  for h in $avail; do
    printf '#include <%s>\n' "$h" > "$WORK/one.c"
    if ! "$BIN" --target="$TARGET" --cc="$CC" -std=$std -E "$WORK/one.c" > "$WORK/one.i" 2> "$WORK/err.txt" \
        || [ -s "$WORK/err.txt" ]; then
      echo "FAIL [$std] preprocessing $h alone:"; head -5 "$WORK/err.txt"; fail=1; continue
    fi
    if [ "$(grep -v '^#' "$WORK/one.i" | grep -cE '\b_Imaginary\b' || true)" != 0 ]; then
      echo "FAIL [$std] $h uses _Imaginary, which the frontend rejects"; fail=1
    fi
    c=$(grep -v '^#' "$WORK/one.i" | grep -cE '\b(_Complex|__complex__)\b' || true)
    [ "$c" = 0 ] && clean=$((clean+1))
    case " $NOT_ELABORATED " in *" $h "*) excluded="$excluded $h";; esac
  done
  # 6. Lex and parse without any diagnostic, and pass the parser-level
  #    round trip.
  if ! "$BIN" --target="$TARGET" --cc="$CC" -std=$std --emit=parse-roundtrip "$WORK/all.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] parsing every available standard header:"; head -20 "$WORK/err.txt"; fail=1
    continue
  fi
  rt=$(cat "$WORK/out.txt")
  # 7. Elaborate, without any diagnostic.
  for h in $avail; do
    case " $NOT_ELABORATED $NOT_YET_ELABORATED " in *" $h "*) continue ;; esac
    printf '#include <%s>\n' "$h"
  done > "$WORK/elab.c"
  m=$(grep -c . "$WORK/elab.c" || true)
  if ! "$BIN" --target="$TARGET" --cc="$CC" -std=$std --emit=summary "$WORK/elab.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] elaborating the available standard headers:"; head -20 "$WORK/err.txt"; fail=1
    continue
  fi
  if ! "$BIN" --target="$TARGET" --cc="$CC" -std=$std --emit=json-roundtrip "$WORK/elab.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] JSON round trip of the available standard headers:"; head -20 "$WORK/err.txt"; fail=1
    continue
  fi
  # 8. The same with glibc's fortification wrappers (docs/PREPROCESSING.md,
  #    Fortification), at levels 1 and 2 (glibc treats 3 as 2, with a
  #    warning, as __GNUC__ is 4).
  for lvl in 1 2; do
    for emit in summary json-roundtrip; do
      if ! "$BIN" --target="$TARGET" --cc="$CC" -std=$std -D_FORTIFY_SOURCE=$lvl -D__OPTIMIZE__ --emit=$emit \
          "$WORK/elab.c" > "$WORK/out.txt" 2> "$WORK/err.txt" || [ -s "$WORK/err.txt" ]; then
        echo "FAIL [$std] --emit=$emit of the available standard headers with _FORTIFY_SOURCE=$lvl:"
        head -20 "$WORK/err.txt"; fail=1
      elif [ $emit = summary ] && ! grep -q '^function __memcpy_chk:' "$WORK/out.txt"; then
        # The wrappers are enabled: glibc's memcpy calls __memcpy_chk.
        echo "FAIL [$std] _FORTIFY_SOURCE=$lvl does not enable glibc's wrappers (no __memcpy_chk)"; fail=1
      fi
    done
  done
  echo "ok [$TARGET $std] empty TU; $n of $(echo $avail | wc -w) available headers preprocessed cleanly," \
    "parsed and round-tripped ($rt);" \
    "$clean without complex types; $m elaborated;" \
    "excluded from elaboration:${excluded:- none}; not yet elaborated: $NOT_YET_ELABORATED"
done
exit $fail
