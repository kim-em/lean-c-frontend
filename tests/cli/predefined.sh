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
#  __STDC_ISO_10646__
#      fixed here; glibc's value depends on its version;
#  __BIGGEST_ALIGNMENT__
#      16 here (the System V baseline); GCC raises it to 32 or 64 when the
#      host's default -march enables AVX or AVX-512;
#  __FLT_IS_IEC_60559__ __DBL_IS_IEC_60559__ __LDBL_IS_IEC_60559__
#      1 here (C23 5.2.5.3.3: the type has an IEC 60559 format); GCC 11 and
#      12 used 2 with a different meaning.
DIFFER=" __GNUC__ __GNUC_MINOR__ __GNUC_PATCHLEVEL__ __VERSION__ __DBL_MAX__ __DBL_MIN__ \
__DBL_EPSILON__ __DBL_DENORM_MIN__ __DBL_NORM_MAX__ __GCC_IEC_559_COMPLEX \
__STDC_ISO_10646__ __BIGGEST_ALIGNMENT__ __FLT_IS_IEC_60559__ __DBL_IS_IEC_60559__ \
__LDBL_IS_IEC_60559__ "

# __STDC_VERSION__ is checked against the standard's value in every dialect
# (below). In C23 dialects it is also exempt from the host comparison when
# the host does not accept -std=c23 (GCC 11 and 13 do not), and so is run with
# -std=c2x, for which it uses 202000L.

# Macros that must be present in the frontend's output in every dialect.
REQUIRED="__x86_64__ __linux__ __LP64__ __CHAR_BIT__ __SIZEOF_INT__ __SIZEOF_LONG__ \
__SIZEOF_POINTER__ __INT_MAX__ __LONG_MAX__ __SIZE_TYPE__ __PTRDIFF_TYPE__ __WCHAR_TYPE__ \
__STDC_NO_COMPLEX__ __STDC_NO_VLA__ __STDC_NO_ATOMICS__ __STDC_NO_THREADS__ __STDC_VERSION__ \
__GNUC__ __ORDER_LITTLE_ENDIAN__ __BYTE_ORDER__ __FLT_MANT_DIG__ __DBL_MANT_DIG__ __STDC__ \
__STDC_HOSTED__"

fail=0
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
  stdfail=0
  hoststd=$std
  case $std in
    *23) "$CC" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
  esac
  if ! cmd=$("$BIN" -std=$std --cc="$CC" --print-cpp-command "$WORK/empty.c") || [ -z "$cmd" ]; then
    echo "FAIL [$std] the frontend printed no preprocessor command"; fail=1; continue
  fi
  # The host's warning about the redefined __STDC_VERSION__ (C23 on older
  # hosts) is expected here; the frontend itself filters it out.
  if ! eval "$cmd -dM" 2> /dev/null > "$WORK/ours.unsorted"; then
    echo "FAIL [$std] the printed preprocessor command failed"; fail=1; continue
  fi
  sort "$WORK/ours.unsorted" > "$WORK/ours.txt"
  "$CC" -std=$hoststd -dM -E -x c "$WORK/empty.c" | sort > "$WORK/host.txt"
  # name<TAB>body
  sed -E 's/^#define ([^ ]+) ?(.*)$/\1\t\2/' "$WORK/ours.txt" > "$WORK/ours.tsv"
  sed -E 's/^#define ([^ ]+) ?(.*)$/\1\t\2/' "$WORK/host.txt" > "$WORK/host.tsv"
  for m in $REQUIRED; do
    if ! cut -f1 "$WORK/ours.tsv" | grep -qxF "$m"; then
      echo "FAIL [$std] required macro $m is not defined"; fail=1; stdfail=1
    fi
  done
  case $std in
    *11) want=201112L;; *17) want=201710L;; *23) want=202311L;;
  esac
  got=$(awk -F'\t' '$1=="__STDC_VERSION__" { print $2 }' "$WORK/ours.tsv")
  if [ "$got" != "$want" ]; then
    echo "FAIL [$std] __STDC_VERSION__ is '$got', not $want"; fail=1; stdfail=1
  fi
  while IFS=$'\t' read -r name body; do
    if [ "$name" = __STDC_VERSION__ ] && [ "$hoststd" != "$std" ]; then continue; fi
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
