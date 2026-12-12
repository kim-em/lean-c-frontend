#!/usr/bin/env bash
# Header smoke test (PLAN.md, Testing 10).
#
# For every dialect:
#  1. an empty translation unit elaborates without diagnostics;
#  2. a translation unit that includes every C standard header available in
#     glibc preprocesses, with the frontend's own preprocessor command line,
#     without any diagnostic;
#  3. it also lexes and parses without any diagnostic, and passes the
#     parser-level round trip.
#  4. it elaborates without any diagnostic.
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

# Exclusions, each with its reason:
#  tgmath.h  type-generic macros over real *and complex* types; this
#            frontend rejects _Complex (PLAN.md, Accepted language), and
#            glibc's <tgmath.h> requires __builtin_tgmath or __builtin_complex
#            from a newer GCC than the one this frontend presents as.
EXCLUDED="tgmath.h"
HEADERS_C11=$(for h in $HEADERS_C11; do case " $EXCLUDED " in *" $h "*) ;; *) echo "$h";; esac; done)

fail=0
: > "$WORK/empty.c"
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
  before=$fail; fail=0
  # 1. Empty translation unit.
  if ! "$BIN" -std=$std "$WORK/empty.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] empty translation unit:"; cat "$WORK/err.txt"; fail=1
  fi
  # 2. Every available standard header. A header counts as available when the
  #    frontend's preprocessor finds it (__has_include).
  hs="$HEADERS_C11"
  case $std in *23) hs="$hs $HEADERS_C23";; esac
  {
    for h in $hs; do
      printf '#if __has_include(<%s>)\n#include <%s>\n#endif\n' "$h" "$h"
    done
  } > "$WORK/all.c"
  # shellcheck disable=SC2046
  cmd=$("$BIN" -std=$std --print-cpp-command "$WORK/all.c")
  if ! eval "$cmd" > "$WORK/all.i" 2> "$WORK/err.txt" || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] preprocessing every standard header:"; cat "$WORK/err.txt"; fail=1
  fi
  n=0
  for h in $hs; do grep -q "/$h\"" "$WORK/all.i" && n=$((n+1)); done
  # 3. Parse and round-trip.
  if ! "$BIN" -std=$std --emit=parse-roundtrip "$WORK/all.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] parsing every standard header:"; head -20 "$WORK/err.txt"; fail=1
  fi
  rt=$(cat "$WORK/out.txt")
  # 4. Elaborate, without any diagnostic. Not elaborated, with the reason for
  #    each:
  #     complex.h    declares functions on _Complex types, which this frontend
  #                  rejects; it defines __STDC_NO_COMPLEX__, so by C11
  #                  6.10.8.3 it provides no complex types.
  #     stdatomic.h  needs _Atomic (milestone 9); until then the frontend
  #                  defines __STDC_NO_ATOMICS__ (C11 6.10.8.3).
  {
    for h in $hs; do
      case " complex.h stdatomic.h " in *" $h "*) continue ;; esac
      printf '#if __has_include(<%s>)\n#include <%s>\n#endif\n' "$h" "$h"
    done
  } > "$WORK/elab.c"
  if ! "$BIN" -std=$std --emit=summary "$WORK/elab.c" > "$WORK/out.txt" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] elaborating every standard header:"; head -20 "$WORK/err.txt"; fail=1
  fi
  [ $fail = 0 ] && echo "ok [$std] empty TU; $n headers preprocessed, parsed, round-tripped ($rt) and elaborated"
  [ $before = 1 ] && fail=1
done
exit $fail
