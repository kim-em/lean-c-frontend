#!/usr/bin/env bash
# Derive the predefined macros that the standard headers need, for
# tests/headers/required-macros.txt (checked by tests/cli/predefined.sh).
#
#   scripts/required-macros.sh scan [CC]     print `NAME DIALECT` pairs for CC
#   scripts/required-macros.sh merge FILE... print the list from scan outputs
#
# CFRONTEND_TARGET selects the frontend's target (default x86_64-linux); CC must
# then be a compiler for it. The x86-64 list is
# tests/headers/required-macros.txt, the list for any other target
# tests/headers/required-macros.TARGET.txt, for example
#   CFRONTEND_TARGET=aarch64-linux scripts/required-macros.sh scan aarch64-linux-gnu-gcc
#
# The derivation looks at the host compiler and its headers only as a black
# box, through the frontend's own preprocessing command
# (`lean-cfront --print-cpp-command`). For each dialect:
#  1. a translation unit includes every standard header that the host
#     provides, then expands every macro that those headers define
#     (function-like ones applied to zeros), so that a predefined macro used
#     only in the body of a header macro (FLT_RADIX is __FLT_RADIX__) is
#     used too;
#  2. each reserved name (`_` and an upper-case letter or `_`) that the host
#     compiler predefines in its own configuration for that dialect is a
#     candidate. A candidate the frontend defines is removed (-U after the
#     frontend's definitions); one it does not define is added with the
#     host's definition (-D);
#  3. a candidate is required in that dialect if the preprocessed text
#     changes, unless it is one of the deliberate omissions below.
# The committed list is the union over the hosts it was generated on (see
# the header of the list). A required macro that the frontend does not
# define makes tests/cli/predefined.sh fail: define it, or add it to the
# omissions here with a reason.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"

# Deliberate omissions: macros that headers test but this frontend does not
# define, with the reason.
#  __BITINT_MAXWIDTH__      no _BitInt
#  __FLT16_* __FLT32_* __FLT64_* __FLT128_* __FLT32X_* __FLT64X_* __BFLT16_*
#  __SIZEOF_FLOAT80__ __SIZEOF_FLOAT128__ __HAVE_SPECULATION_SAFE_VALUE
#                           no _FloatN types (docs/PREPROCESSING.md)
#  __DEC32_* __DEC64_* __DEC128_* __DEC64X_* __DEC_EVAL_METHOD__
#  __DECIMAL_BID_FORMAT__   no decimal floating point (but __DECIMAL_DIG__,
#                           for DECIMAL_DIG of <float.h>, is a binary
#                           floating-point macro and is not omitted)
#  __OPTIMIZE__ __OPTIMIZE_SIZE__ __PIC__ __pic__ __PIE__ __pie__
#                           code generation options, which glibc uses only to
#                           select inline variants; the frontend has none
#  __GCC_ASM_FLAG_OUTPUTS__ __SEG_FS __SEG_GS
#                           not supported (docs/PREPROCESSING.md)
#  __SSP_STRONG__ __SSP__ __SSP_ALL__ __SSP_EXPLICIT__ __CET__ __SHSTK__
#  __GCC_HAVE_DWARF2_CFI_ASM __GCC_CONSTRUCTIVE_SIZE __GCC_DESTRUCTIVE_SIZE
#  __pic__ __code_model_small__ __k8 __k8__ __tune_*
#                           code generation and distribution defaults
#  __clang* __llvm__ __apple_build_version__ __STDC_EMBED_*
#                           the frontend is not Clang
#  __GNUC_WIDE_EXECUTION_CHARSET_NAME __GNUC_EXECUTION_CHARSET_NAME
#                           no execution character set names
#  __BOOL_WIDTH__ with GCC  GCC does not predefine it; Clang's <limits.h> needs
#                           it and the frontend defines it
#  __GCC_ATOMIC_* __GCC_HAVE_SYNC_COMPARE_AND_SWAP_* __GCC_ATOMIC_TEST_AND_SET_TRUEVAL
#                           defined only once atomics are supported
#                           (Features.atomics, milestone 9)
#  _STDC_PREDEF_H           the include guard of glibc's <stdc-predef.h>, which
#                           the host pre-includes and the frontend does not
#                           (its macros are predefined instead)
OMIT='^(_STDC_PREDEF_H|__BITINT_MAXWIDTH__|__B?FLT(16|32|64|128|32X|64X|128X)_.*|__SIZEOF_FLOAT(80|128)__|__HAVE_SPECULATION_SAFE_VALUE|__DEC(32|64|128|64X)_.*|__DEC_EVAL_METHOD__|__DECIMAL_BID_FORMAT__|__OPTIMIZE(_SIZE)?__|__(PIC|pic|PIE|pie)__|__GCC_ASM_FLAG_OUTPUTS__|__SEG_[FG]S|__SSP(_STRONG|_ALL|_EXPLICIT)?__|__CET__|__SHSTK__|__GCC_HAVE_DWARF2_CFI_ASM|__GCC_(CON|DE)STRUCTIVE_SIZE|__code_model_.*|__k8(__)?|__tune_.*|__clang.*|__llvm__|__apple_build_version__|__STDC_EMBED_.*|__GNUC_(WIDE_)?EXECUTION_CHARSET_NAME|__GCC_ATOMIC_.*|__GCC_HAVE_SYNC_COMPARE_AND_SWAP_.*|__CLANG_ATOMIC_.*)$'

# Every standard header (C11 and the C23 additions), in every dialect: the
# availability check below decides which ones a host provides.
HEADERS="assert.h complex.h ctype.h errno.h fenv.h float.h inttypes.h iso646.h
limits.h locale.h math.h setjmp.h signal.h stdalign.h stdarg.h stdatomic.h
stdbool.h stddef.h stdint.h stdio.h stdlib.h stdnoreturn.h string.h tgmath.h
threads.h time.h uchar.h wchar.h wctype.h stdbit.h stdckdint.h"

scan() {
  local cc=$1 work
  work=$(mktemp -d)
  # shellcheck disable=SC2064
  trap "rm -rf '$work'" RETURN
  : > "$work/empty.c"
  local for=""; [ "$TARGET" = x86_64-linux ] || for=" for $TARGET"
  echo "# host: $("$cc" --version | head -1)$for ($(sed -n 's/^PRETTY_NAME="\(.*\)"$/\1/p' /etc/os-release 2> /dev/null))"
  for std in c11 c17 c23 gnu11 gnu17 gnu23; do
    hoststd=$std
    case $std in
      *23) "$cc" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
    esac
    hs=$HEADERS
    : > "$work/inc.c"
    for h in $hs; do
      # The headers that the host itself provides, and that the frontend
      # preprocesses (<stdatomic.h> and <threads.h> need features that
      # come later).
      if printf '#include <%s>\n' "$h" | env -u CPATH -u C_INCLUDE_PATH \
          "$cc" -std=$hoststd -E -x c - -o /dev/null 2> /dev/null &&
          printf '#include <%s>\n' "$h" > "$work/one.c" &&
          "$BIN" --target="$TARGET" --cc="$cc" -std=$std -E "$work/one.c" > /dev/null 2>&1; then
        printf '#include <%s>\n' "$h" >> "$work/inc.c"
      fi
    done
    cmd=$("$BIN" --target="$TARGET" --cc="$cc" -std=$std --print-cpp-command "$work/empty.c")
    base=${cmd% "$work/empty.c"}
    eval "$base -dM $work/empty.c" 2> /dev/null > "$work/ours.dm"
    eval "$base -dM $work/inc.c" 2> /dev/null > "$work/inc.dm"
    # 1. The headers' own macros, expanded.
    cp "$work/inc.c" "$work/all.c"
    awk 'NR == FNR { if ($1 == "#define") { n = $2; sub(/\(.*/, "", n); pre[n] = 1 }; next }
      $1 == "#define" {
        n = $2; sub(/\(.*/, "", n); if (n in pre) next
        if ($2 ~ /\(/) {
          ps = $0; sub(/^#define [A-Za-z0-9_]*\(/, "", ps); sub(/\).*/, "", ps)
          k = (ps ~ /^ *$/) ? 0 : split(ps, a, ",")
          args = ""; for (i = 1; i <= k; i++) args = args (i > 1 ? "," : "") "0"
          print n "(" args ")"
        } else print n
      }' "$work/ours.dm" "$work/inc.dm" >> "$work/all.c"
    eval "$base $work/all.c" 2> /dev/null > "$work/base.i" || true
    # 2. The candidates.
    env -u CPATH -u C_INCLUDE_PATH "$cc" -std=$hoststd -dM -E -x c /dev/null |
      awk '$1 == "#define" { n = $2; sub(/\(.*/, "", n); if (n ~ /^_[A-Z_]/) print }' \
      > "$work/native.dm"
    : > "$work/found"
    while IFS= read -r line; do
      def=${line#"#define "}
      name=${def%%[ (]*}
      head=${def%%" "*}
      body=${def#"$head"}; body=${body# }
      if grep -q "^#define $name[ (]" "$work/ours.dm" || grep -q "^#define $name\$" "$work/ours.dm"; then
        opt=(-U"$name")
      else
        opt=(-D"$head=$body")
      fi
      if ! diff -q <(eval "$base \"\${opt[@]}\" $work/all.c" 2> /dev/null || true) "$work/base.i" \
          > /dev/null; then
        echo "$name $std" >> "$work/found"
      fi
    done < "$work/native.dm"
    grep -vE "${OMIT%\$} " "$work/found" || true
  done
}

merge() {
  echo "# The predefined macros that the standard headers need, by dialect:"
  echo "# NAME DIALECT... Generated by scripts/required-macros.sh (which"
  echo "# explains the derivation), as the union over these hosts:"
  grep -h '^# host: ' "$@" | sort -u | sed 's/^# host: /#   /'
  echo "# Checked by tests/cli/predefined.sh."
  grep -hv '^#' "$@" | sort -u | awk '
    { if ($1 != last) { if (last != "") print line; line = $1; last = $1 } line = line " " $2 }
    END { if (last != "") print line }'
}

case "${1:-}" in
  scan) scan "${2:-${CC:-cc}}";;
  merge) shift; merge "$@";;
  *) echo "usage: $0 scan [CC] | merge FILE..." >&2; exit 2;;
esac
