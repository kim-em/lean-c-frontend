#!/usr/bin/env bash
# Cross-check the predefined macros against the host GCC.
#
# Every macro this frontend predefines that the host compiler also defines
# must have the same body, except for the deliberate differences listed
# below. Macros the host defines and this frontend omits are listed for
# information only.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
CC="${CC:-cc}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
: > "$WORK/empty.c"

# Deliberate differences, with reasons:
#  __GNUC__, __GNUC_MINOR__, __GNUC_PATCHLEVEL__, __VERSION__
#      the frontend presents itself as GNU C 4.2.1 (see Preprocess/Predefined.lean);
#  __DBL_MAX__ __DBL_MIN__ __DBL_EPSILON__ __DBL_DENORM_MIN__ __DBL_NORM_MAX__
#      GCC writes ((double)VALUEL), a long double constant; the frontend writes
#      the same digits as a double constant, because it does not accept
#      long double values;
#  __GCC_IEC_559_COMPLEX
#      complex types are not supported;
#  __STDC_VERSION__
#      C23 is 202311L here; older GCCs use 202000L for -std=c2x;
#  __STDC_ISO_10646__
#      fixed here; glibc's value depends on its version;
#  __BIGGEST_ALIGNMENT__
#      16 here (the System V baseline); GCC raises it to 32 or 64 when the
#      host's default -march enables AVX or AVX-512;
#  __FLT_IS_IEC_60559__ __DBL_IS_IEC_60559__ __LDBL_IS_IEC_60559__
#      1 here (C23 5.2.5.3.3: the type has an IEC 60559 format); GCC 11 and
#      12 used 2 with a different meaning.
DIFFER=" __GNUC__ __GNUC_MINOR__ __GNUC_PATCHLEVEL__ __VERSION__ __DBL_MAX__ __DBL_MIN__ \
__DBL_EPSILON__ __DBL_DENORM_MIN__ __DBL_NORM_MAX__ __GCC_IEC_559_COMPLEX __STDC_VERSION__ \
__STDC_ISO_10646__ __BIGGEST_ALIGNMENT__ __FLT_IS_IEC_60559__ __DBL_IS_IEC_60559__ \
__LDBL_IS_IEC_60559__ "

fail=0
for std in c11 c17 gnu11 gnu17; do
  stdfail=0
  cmd=$("$BIN" -std=$std --cc="$CC" --print-cpp-command "$WORK/empty.c")
  eval "$cmd -dM" | sort > "$WORK/ours.txt"
  "$CC" -std=$std -dM -E -x c "$WORK/empty.c" | sort > "$WORK/host.txt"
  # name<TAB>body
  sed -E 's/^#define ([^ ]+) ?(.*)$/\1\t\2/' "$WORK/ours.txt" > "$WORK/ours.tsv"
  sed -E 's/^#define ([^ ]+) ?(.*)$/\1\t\2/' "$WORK/host.txt" > "$WORK/host.tsv"
  while IFS=$'\t' read -r name body; do
    hostbody=$(awk -F'\t' -v n="$name" '$1==n { sub(/^[^\t]*\t/, ""); print; found=1 } END { if (!found) print "\001" }' "$WORK/host.tsv")
    [ "$hostbody" = $'\001' ] && continue
    case "$DIFFER" in *" ${name%%(*} "*) continue;; esac
    if [ "$body" != "$hostbody" ]; then
      echo "FAIL [$std] $name: ours '$body', host '$hostbody'"; fail=1; stdfail=1
    fi
  done < "$WORK/ours.tsv"
  omitted=$(cut -f1 "$WORK/host.tsv" | sort > "$WORK/h"; cut -f1 "$WORK/ours.tsv" | sort > "$WORK/o"; comm -23 "$WORK/h" "$WORK/o" | wc -l)
  [ $stdfail = 0 ] && echo "ok [$std] $(wc -l < "$WORK/ours.tsv") macros checked; $omitted host macros deliberately not defined"
done
exit $fail
