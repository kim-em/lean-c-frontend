#!/usr/bin/env bash
# Cross-check the predefined macros against the host GCC.
#
# CFRONTEND_TARGET selects the target (--target=, default x86_64-linux), and CC the
# compiler for it: for example
#   CFRONTEND_TARGET=aarch64-linux CC=aarch64-linux-gnu-gcc tests/cli/predefined.sh
# For x86_64-linux-ldbl64 the host compiler is run with -mlong-double-64
# (Target.ccFlags), as the frontend runs it.
#
# Every macro this frontend predefines that the host compiler also defines
# (matched by identifier) must have the same definition, except for the
# deliberate differences listed below. A function-like macro must have the
# same parameter list and body up to the names of its parameters, so that
# renaming a parameter is not a difference but changing the body is.
# Macros the host defines and this frontend omits are counted for
# information only, but the macros that the standard headers need
# (tests/headers/required-macros.txt) must be present. A mutation self-check
# makes sure that the comparison detects a changed body and accepts a
# renamed parameter, and that a deleted required macro is detected.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
CC="${CC:-cc}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
HOSTFLAGS=()
case $TARGET in *-ldbl64) HOSTFLAGS=(-mlong-double-64);; esac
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
#  __STDC_ISO_10646__
#      fixed here; glibc's value depends on its version;
#  __BIGGEST_ALIGNMENT__
#      16 here (the System V baseline); GCC raises it to 32 or 64 when the
#      host's default -march enables AVX or AVX-512;
#  __FLT_IS_IEC_60559__ __DBL_IS_IEC_60559__ __LDBL_IS_IEC_60559__
#      1 here (C23 5.2.5.3.3: the type has an IEC 60559 format); GCC 11 and
#      12 used 2 with a different meaning.
DIFFER=" __GNUC__ __GNUC_MINOR__ __GNUC_PATCHLEVEL__ __VERSION__ __DBL_MAX__ __DBL_MIN__ \
__DBL_EPSILON__ __DBL_DENORM_MIN__ __DBL_NORM_MAX__ \
__STDC_ISO_10646__ __BIGGEST_ALIGNMENT__ __FLT_IS_IEC_60559__ __DBL_IS_IEC_60559__ \
__LDBL_IS_IEC_60559__ "

# __STDC_VERSION__ is checked against the standard's value in every dialect
# (below). In C23 dialects it is also exempt from the host comparison when
# the host does not accept -std=c23 (GCC 11 and 13 do not), and so is run with
# -std=c2x, for which it uses 202000L, or accepts it and still uses 202000L
# (GCC 14): the frontend implements final C23, 202311L.

# Macros that must be present in the frontend's output in every dialect:
# key target and feature macros, and (by dialect) the macros that the
# standard headers need, from tests/headers/required-macros.txt (for
# x86-64; required-macros.TARGET.txt for another target), a list
# derived from the headers alone (scripts/required-macros.sh), not from the
# frontend's own list.
REQUIRED_LIST="$ROOT/tests/headers/required-macros.txt"
[ "${TARGET%-ldbl64}" = x86_64-linux ] || REQUIRED_LIST="$ROOT/tests/headers/required-macros.$TARGET.txt"
REQUIRED="__${TARGET%%-*}__ __linux__ __LP64__ __CHAR_BIT__ __SIZEOF_INT__ __SIZEOF_LONG__ \
__SIZEOF_POINTER__ __INT_MAX__ __LONG_MAX__ __SIZE_TYPE__ __PTRDIFF_TYPE__ __WCHAR_TYPE__ \
__STDC_VERSION__ \
__GNUC__ __ORDER_LITTLE_ENDIAN__ __BYTE_ORDER__ __FLT_MANT_DIG__ __DBL_MANT_DIG__ __STDC__ \
__STDC_HOSTED__"

# Macros that must not be defined in any dialect: the opt-outs of features
# the frontend supports (milestone 9: atomics and threads; milestone 10:
# variable length arrays; milestone 14: complex types). The host comparison
# alone would not notice them, as GCC does not define them.
ABSENT="__STDC_NO_ATOMICS__ __STDC_NO_THREADS__ __STDC_NO_VLA__ __STDC_NO_COMPLEX__"

# normalise FILE: the `#define` lines of FILE as NAME<TAB>DEFINITION, where a
# function-like macro's definition is its parameter list and body with the
# parameters renamed to $1, $2, ... (a named variadic parameter `p...` is
# `$n...`), and an object-like macro's is its body.
normalise() {
  awk '
    /^#define / {
      line = substr($0, 9)
      match(line, /^[A-Za-z_][A-Za-z0-9_]*/)
      name = substr(line, 1, RLENGTH); rest = substr(line, RLENGTH + 1)
      if (substr(rest, 1, 1) != "(") { sub(/^ /, "", rest); print name "\t" rest; next }
      close_ = index(rest, ")"); plist = substr(rest, 2, close_ - 2)
      body = substr(rest, close_ + 1); sub(/^ /, "", body)
      split("", map); sig = "("
      n = (plist ~ /^ *$/) ? 0 : split(plist, ps, ",")
      for (i = 1; i <= n; i++) {
        p = ps[i]; gsub(/ /, "", p); dots = ""
        if (p == "...") { sig = sig (i > 1 ? "," : "") "..."; continue }
        if (p ~ /\.\.\.$/) { sub(/\.\.\.$/, "", p); dots = "..." }
        map[p] = "$" i; sig = sig (i > 1 ? "," : "") "$" i dots
      }
      out = ""
      while (match(body, /[A-Za-z_][A-Za-z0-9_]*/)) {
        id = substr(body, RSTART, RLENGTH)
        out = out substr(body, 1, RSTART - 1) ((id in map) ? map[id] : id)
        body = substr(body, RSTART + RLENGTH)
      }
      print name "\t" sig ") " out body
    }' "$1" | sort
}

# missing OURS.tsv STD: print each required macro that OURS.tsv does not
# define in the dialect STD.
missing() {
  # The list has no C99 columns: C99 is checked against C11's, a superset
  # of what the headers need in C99.
  local std=$2
  case $std in c99) std=c11;; gnu99) std=gnu11;; esac
  { for m in $REQUIRED; do echo "$m"; done
    awk -v std="$std" '!/^#/ { for (i = 2; i <= NF; i++) if ($i == std) print $1 }' "$REQUIRED_LIST"
  } | sort -u | while read -r m; do
    cut -f1 "$1" | grep -xF "$m" > /dev/null || echo "$m"
  done
}

# compare OURS.tsv HOST.tsv SKIPVERSION: print each macro defined in both
# with different definitions (except the deliberate differences), as
# NAME<TAB>OURS<TAB>HOST.
compare() {
  awk -F'\t' -v differ="$DIFFER" -v skipversion="$3" '
    NR == FNR { host[$1] = substr($0, length($1) + 2); next }
    ($1 in host) && index(differ, " " $1 " ") == 0 &&
      !($1 == "__STDC_VERSION__" && skipversion) {
      ours = substr($0, length($1) + 2)
      if (ours != host[$1]) print $1 "\t" ours "\t" host[$1]
    }' "$2" "$1"
}

fail=0
selfchecked=0
for std in c99 c11 c17 c23 gnu99 gnu11 gnu17 gnu23; do
  stdfail=0
  hoststd=$std
  case $std in
    *23) "$CC" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
  esac
  if ! cmd=$("$BIN" -std=$std --target="$TARGET" --cc="$CC" --print-cpp-command "$WORK/empty.c") || [ -z "$cmd" ]; then
    echo "FAIL [$std] the frontend printed no preprocessor command"; fail=1; continue
  fi
  # The host's warning about the redefined __STDC_VERSION__ (C23 on older
  # hosts) is expected here; the frontend itself filters it out.
  if ! eval "$cmd -dM" 2> /dev/null > "$WORK/ours.txt"; then
    echo "FAIL [$std] the printed preprocessor command failed"; fail=1; continue
  fi
  "$CC" "${HOSTFLAGS[@]}" -std=$hoststd -dM -E -x c "$WORK/empty.c" > "$WORK/host.txt"
  normalise "$WORK/ours.txt" > "$WORK/ours.tsv"
  normalise "$WORK/host.txt" > "$WORK/host.tsv"
  for m in $(missing "$WORK/ours.tsv" $std); do
    echo "FAIL [$std] required macro $m is not defined"; fail=1; stdfail=1
  done
  for m in $ABSENT; do
    if cut -f1 "$WORK/ours.tsv" | grep -xF "$m" > /dev/null; then
      echo "FAIL [$std] $m is defined"; fail=1; stdfail=1
    fi
  done
  case $std in
    *99) want=199901L;; *11) want=201112L;; *17) want=201710L;; *23) want=202311L;;
  esac
  got=$(awk -F'\t' '$1=="__STDC_VERSION__" { print $2 }' "$WORK/ours.tsv")
  if [ "$got" != "$want" ]; then
    echo "FAIL [$std] __STDC_VERSION__ is '$got', not $want"; fail=1; stdfail=1
  fi
  skip=""; [ "$hoststd" != "$std" ] && skip=1
  # GCC 14 accepts -std=c23 but gives the pre-standard 202000L; the
  # frontend implements final C23 (202311L, checked above).
  case $std in *23)
    [ "$(awk -F'\t' '$1=="__STDC_VERSION__" { print $2 }' "$WORK/host.tsv")" = 202000L ] && skip=1;;
  esac
  compare "$WORK/ours.tsv" "$WORK/host.tsv" "$skip" > "$WORK/diff.tsv"
  while IFS=$'\t' read -r name body hostbody; do
    echo "FAIL [$std] $name: ours '$body', host '$hostbody'"; fail=1; stdfail=1
  done < "$WORK/diff.tsv"
  # Mutation self-check, once: a changed body of a function-like macro is
  # reported, and a renamed parameter is not; and a command without
  # -D__FLT_RADIX__=2 (which <float.h> needs for FLT_RADIX) is reported as
  # missing a required macro.
  if [ $selfchecked = 0 ] && grep -q '^#define __UINTMAX_C(c) ' "$WORK/ours.txt" \
      && grep -q '^#define __UINTMAX_C(c) ' "$WORK/host.txt"; then
    selfchecked=1
    mutcmd=${cmd/ -D__FLT_RADIX__=2 / }
    if [ "$mutcmd" = "$cmd" ]; then
      echo "FAIL [$std] self-check: no -D__FLT_RADIX__=2 in the printed command"; fail=1
    else
      eval "$mutcmd -dM" 2> /dev/null | normalise /dev/stdin > "$WORK/mut.tsv"
      if ! missing "$WORK/mut.tsv" $std | grep -xF __FLT_RADIX__ > /dev/null; then
        echo "FAIL [$std] self-check: a deleted __FLT_RADIX__ is not reported"; fail=1
      fi
    fi
    sed -E 's/^#define __UINTMAX_C\(c\) .*/#define __UINTMAX_C(value) 42/' "$WORK/ours.txt" |
      normalise /dev/stdin > "$WORK/mut.tsv"
    if ! compare "$WORK/mut.tsv" "$WORK/host.tsv" "$skip" | cut -f1 | grep -xF __UINTMAX_C > /dev/null; then
      echo "FAIL [$std] self-check: a changed body of __UINTMAX_C is not detected"; fail=1
    fi
    sed -E 's/^#define __UINTMAX_C\(c\) c (.*)/#define __UINTMAX_C(value) value \1/' "$WORK/ours.txt" |
      normalise /dev/stdin > "$WORK/mut.tsv"
    if ! grep -q "^__UINTMAX_C"$'\t' "$WORK/mut.tsv" \
        || compare "$WORK/mut.tsv" "$WORK/host.tsv" "$skip" | cut -f1 | grep -xF __UINTMAX_C > /dev/null; then
      echo "FAIL [$std] self-check: a renamed parameter of __UINTMAX_C is reported"; fail=1
    fi
  fi
  omitted=$(cut -f1 "$WORK/host.tsv" | sort > "$WORK/h"; cut -f1 "$WORK/ours.tsv" | sort > "$WORK/o"; comm -23 "$WORK/h" "$WORK/o" | wc -l)
  [ $stdfail = 0 ] && echo "ok [$TARGET $std] $(wc -l < "$WORK/ours.tsv") macros checked; $omitted host macros deliberately not defined"
done
if [ $selfchecked = 0 ]; then
  echo "FAIL: the mutation self-check did not run (no __UINTMAX_C(c) on both sides)"; fail=1
fi
exit $fail
