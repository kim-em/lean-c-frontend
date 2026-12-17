#!/usr/bin/env bash
# The frontend's own <float.h> and <limits.h> (LeanCFrontend/Preprocess/
# Headers.lean) correct the host compiler's, whatever the host: with a host
# whose <float.h> defines FLT_ROUNDS as (__builtin_flt_rounds()) and whose
# <limits.h> defines BITINT_MAXWIDTH as __BITINT_MAXWIDTH__ in C23 without
# defining __BITINT_MAXWIDTH__ (as Clang 15's do), FLT_ROUNDS must expand to
# 1, and BITINT_MAXWIDTH must be undefined in C23 dialects; in C11 and C17,
# where the name is not reserved, a program's own BITINT_MAXWIDTH survives.
#
# The host is simulated with the host compiler CC (default cc), so that the
# check runs without Clang: a wrapper adds a directory with those two
# headers to the front of the search list that the frontend probes (`-E
# -v`), so that the frontend searches it right after its own headers and
# before the compiler's. (tests/headers/limits.sh checks the real Clang
# headers, when Clang is installed.)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
CC="${CC:-cc}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

mkdir "$WORK/clanglike"
printf '#define FLT_ROUNDS (__builtin_flt_rounds())\n#define FLT_RADIX 2\n' \
  > "$WORK/clanglike/float.h"
printf '#if __STDC_VERSION__ > 201710L\n#define BITINT_MAXWIDTH __BITINT_MAXWIDTH__\n#endif\n#define INT_MAX 2147483647\n' \
  > "$WORK/clanglike/limits.h"
real=$(command -v "$CC")
cat > "$WORK/hostcc" <<EOF
#!/bin/sh
case " \$* " in
  *" -v "*) exec "$real" -isystem "$WORK/clanglike" "\$@";;
esac
exec "$real" "\$@"
EOF
chmod +x "$WORK/hostcc"

cat > "$WORK/t.c" <<'EOF'
#ifndef __STDC_VERSION__
#elif __STDC_VERSION__ <= 201710L
#define BITINT_MAXWIDTH own_macro
#endif
#include <float.h>
#include <limits.h>
#include <float.h>
#include <limits.h>
lcf_radix FLT_RADIX ;
lcf_int_max INT_MAX ;
lcf_rounds FLT_ROUNDS ;
#ifdef BITINT_MAXWIDTH
lcf_bitint BITINT_MAXWIDTH ;
#endif
EOF

fail=0
for std in c99 c11 c17 c23 gnu99 gnu11 gnu17 gnu23; do
  if ! "$BIN" --cc="$WORK/hostcc" -std=$std -E "$WORK/t.c" > "$WORK/t.i" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] preprocessing:"; head -5 "$WORK/err.txt"; fail=1; continue
  fi
  # The tokens after the headers, on one line (GCC may spread an expansion
  # from a system header over several lines).
  got=$(grep -v '^#' "$WORK/t.i" | tr '\n' ' ' | sed 's/^.*lcf_radix/lcf_radix/' | tr -s ' ' |
    sed 's/ $//')
  case $std in
    *23) want='lcf_radix 2 ; lcf_int_max 2147483647 ; lcf_rounds 1 ;';;
    *) want='lcf_radix 2 ; lcf_int_max 2147483647 ; lcf_rounds 1 ; lcf_bitint own_macro ;';;
  esac
  if [ "$got" != "$want" ]; then
    echo "FAIL [$std] got '$got', want '$want'"; fail=1
  else
    echo "ok [$std] FLT_ROUNDS is 1, BITINT_MAXWIDTH is $( [ "${std%23}" = "$std" ] &&
      echo "the program's own" || echo absent)"
  fi
done
exit $fail
