#!/usr/bin/env bash
# Elaboration profiles (--reject=; docs/INTERFACE.md, Elaboration profiles).
#  fail/*.c  each uses one rejected feature class. The first line is
#            `/* expect: profile.CLASS [-std=STD] [plain=ID] [at LINE:COL]
#            [count N] [also=CLASS,...] */`. With --reject=CLASS (and with --reject=all), under
#            both preprocessors, lean-cfront exits 1 and reports
#            [profile.CLASS] (at LINE:COL with the built-in preprocessor,
#            whose columns are exact; exactly N errors with count N), and
#            the --diagnostics=json form exits 1, has an error [profile.CLASS]
#            and validates against docs/diagnostics.schema.json. Without a profile, and with a
#            profile that rejects every other class, the file elaborates
#            without errors, or, with plain=ID, fails with ID (a class that
#            is never supported). The classes of also= are used too (a
#            mode attribute giving __int128 is int128 and mode), so they are
#            not among the other classes rejected.
#  fail/long-double*.c also on x86_64-linux-ldbl64: rejected with
#            [profile.long-double] under --reject=long-double and all, and
#            without errors with no profile (values are supported there).
#  ok/*.c    elaborate without diagnostics under --reject=all, with both
#            preprocessors and in every dialect, and on x86_64-linux-ldbl64.
#  With Clang (when installed) as the host compiler, under both
#            preprocessors: ok/*.c as above, and fail/complex-tgmath.c
#            under a profile rejecting every class but complex.
#  The standard headers: every header that tests/headers/run.sh covers (its
#            HEADERS list) and that the host compiler has, in every dialect,
#            on x86_64-linux and x86_64-linux-ldbl64 with CC (default cc)
#            and on aarch64-linux with the cross compiler AARCH64_CC
#            (default aarch64-linux-gnu-gcc; skipped when it is not
#            installed, except in CI, CI=true, where that is a failure;
#            skipped in the quick tier, CFRONTEND_QUICK=1, of scripts/test.sh):
#            together they elaborate without diagnostics under --reject=all,
#            except <complex.h> and <tgmath.h> (complex types),
#            <stdatomic.h> (atomic types) and, on aarch64-linux in the GNU
#            dialects, <signal.h> (__int128, in its register state), each of
#            which, on its own, fails under --reject=all with only the errors
#            of its class, and elaborates without diagnostics
#            under a profile rejecting every other class. The dialect gnu17
#            runs with both preprocessors, the others with the built-in one.
#  The predefined macros of each class reach both preprocessors:
#            __STDC_NO_VLA__, __STDC_NO_ATOMICS__ and __STDC_NO_COMPLEX__ are
#            defined, and __SIZEOF_INT128__ is not, exactly when the profile
#            rejects their class (and the frontend's own
#            __LEAN_C_FRONTEND_NO_LONG_DOUBLE__ for long-double, and
#            __LEAN_C_FRONTEND_NO_LIBC_BUILTINS__ for libc-builtin, with
#            __has_builtin 0 for the libc builtins then and 1 otherwise;
#            __has_builtin is 0 for the alloca builtins exactly when alloca
#            is rejected, whatever the user's -D and -U of the private flag),
#            __GCC_IEC_559_COMPLEX is 0 exactly when
#            complex types or Annex F are rejected (2 otherwise),
#            __STDC_IEC_559__ is 1 and __GCC_IEC_559 2 unless Annex F is
#            rejected (then the first is undefined and the second 0; in C23,
#            __STDC_IEC_60559_BFP__ and __STDC_IEC_60559_COMPLEX__ are never
#            defined, nor in any dialect __STDC_IEC_559_COMPLEX__, even after
#            an explicit #include <stdc-predef.h>), and
#            __STDC_NO_THREADS__ is never defined; __has_extension(c_atomic)
#            is 0 and GCC's __GCC_ATOMIC_*_LOCK_FREE,
#            __GCC_ATOMIC_TEST_AND_SET_TRUEVAL and
#            __GCC_HAVE_SYNC_COMPARE_AND_SWAP_N are undefined exactly when
#            atomics are rejected (1 and defined otherwise; __has_feature
#            (c_atomic) is always 0, and the memory orders, __ATOMIC_RELAXED
#            and the rest, are always defined), from the class alone,
#            whatever the user's -D and -U, and after an explicit #include
#            of the frontend's features header; the frontend's private flag
#            (__lean_cfront_no_atomics) is never defined in the source, even
#            after the user's -D of it, and the frontend's own -D does not
#            redefine the user's. Each preprocessor run must succeed.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
SCHEMA="python3 -I $ROOT/tests/json/schema.py"
DIR="$ROOT/tests/profile"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0
ok() { pass=$((pass+1)); }
bad() { echo "FAIL $*"; fail=1; }
ALL="stmt-expr switch vla atomics thread-local complex int128 long-double bitint memcpy asm-label
register-variable nonscalar-cast bit-field-type mode machine-constraint libc-builtin annex-f
nested-tag-body array-self-init alloca alignof-expr"

nd=0
for f in "$DIR"/fail/*.c; do
  name=$(basename "$f")
  first=$(head -1 "$f")
  id=$(echo "$first" | sed -n 's|.*expect: \(profile\.[a-z0-9-]*\).*|\1|p')
  class=${id#profile.}
  std=$(echo "$first" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  plain=$(echo "$first" | sed -n 's|.* plain=\([a-z0-9.-]*\).*|\1|p')
  at=$(echo "$first" | sed -n 's|.* at \([0-9]*:[0-9]*\).*|\1|p')
  count=$(echo "$first" | sed -n 's|.* count \([0-9]*\).*|\1|p')
  also=$(echo "$first" | sed -n 's|.* also=\([a-z0-9,-]*\).*|\1|p')
  if [ -z "$id" ]; then bad "$name: no expect line"; continue; fi
  for cpp in internal external; do
    for rej in "$class" all; do
      out=$("$BIN" -std="$std" --cpp=$cpp --reject=$rej "$f" 2>&1 >/dev/null); code=$?
      if [ $code != 1 ]; then bad "$name [--cpp=$cpp --reject=$rej]: exit $code, expected 1"; continue; fi
      if ! echo "$out" | grep -qF "[$id]"; then
        bad "$name [--cpp=$cpp --reject=$rej]: no [$id]:"; echo "$out" | head -5; continue
      fi
      if [ -n "$at" ] && [ $cpp = internal ] && ! echo "$out" | grep -qF "$f:$at: error:"; then
        bad "$name [--reject=$rej]: [$id] not at $at:"; echo "$out" | head -5; continue
      fi
      if [ -n "$count" ] && [ $rej = "$class" ]; then
        n=$(echo "$out" | grep -c ': error: ')
        if [ "$n" != "$count" ]; then bad "$name [--cpp=$cpp]: $n errors, expected $count:"; echo "$out" | head -5; continue; fi
      fi
      ok
    done
  done
  "$BIN" -std="$std" --reject="$class" --diagnostics=json "$f" > /dev/null 2> "$WORK/diag-$nd.jsonl"; code=$?
  if [ $code != 1 ]; then bad "$name [--diagnostics=json]: exit $code, expected 1"
  elif ! python3 -I -c 'import json, sys
ds = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
sys.exit(0 if any(d.get("id") == sys.argv[2] and d.get("severity") == "error" for d in ds) else 1)' \
      "$WORK/diag-$nd.jsonl" "$id"; then
    bad "$name [--diagnostics=json]: no error [$id]:"; head -c 400 "$WORK/diag-$nd.jsonl"
  else ok; fi
  nd=$((nd+1))
  # Without the profile, and with every other class rejected.
  others=$(for c in $ALL; do
    case ",$class,$also," in *",$c,"*) ;; *) printf '%s,' "$c";; esac
  done); others=${others%,}
  for opt in "" "--reject=$others"; do
    out=$("$BIN" -std="$std" $opt "$f" 2>&1 >/dev/null); code=$?
    if [ -n "$plain" ]; then
      if [ $code != 1 ] || ! echo "$out" | grep -qF "[$plain]"; then
        bad "$name [$opt]: expected [$plain], exit $code:"; echo "$out" | head -5
      else ok; fi
    elif [ $code != 0 ] || echo "$out" | grep -q ': error: '; then
      bad "$name [$opt]: does not elaborate:"; echo "$out" | head -5
    else ok; fi
  done
done
if $SCHEMA --lines "$ROOT/docs/diagnostics.schema.json" "$WORK"/diag-*.jsonl; then ok; else fail=1; fi

# The long-double class applies on every target: also on
# x86_64-linux-ldbl64, where long double values are supported, so that
# without the profile each long-double file elaborates without errors.
for f in "$DIR"/fail/long-double*.c; do
  name=$(basename "$f")
  for cpp in internal external; do
    for rej in long-double all; do
      out=$("$BIN" --target=x86_64-linux-ldbl64 --cpp=$cpp --reject=$rej "$f" 2>&1 >/dev/null); code=$?
      if [ $code != 1 ] || ! echo "$out" | grep -qF "[profile.long-double]"; then
        bad "$name [ldbl64 --cpp=$cpp --reject=$rej]: exit $code, no [profile.long-double]:"; echo "$out" | head -5
      else ok; fi
    done
  done
  out=$("$BIN" --target=x86_64-linux-ldbl64 "$f" 2>&1 >/dev/null); code=$?
  if [ $code != 0 ] || echo "$out" | grep -q ': error: '; then
    bad "$name [ldbl64]: does not elaborate:"; echo "$out" | head -5
  else ok; fi
done

for f in "$DIR"/ok/*.c; do
  for std in gnu17 c11 gnu23; do
    for cpp in internal external; do
      # Plain C dialects do not have case ranges.
      if [ "$std" = c11 ] && grep -q '\.\.\.' "$f"; then continue; fi
      out=$("$BIN" -std=$std --cpp=$cpp --reject=all "$f" 2>&1 >/dev/null); code=$?
      if [ $code != 0 ] || [ -n "$out" ]; then
        bad "$(basename "$f") [-std=$std --cpp=$cpp --reject=all]: exit $code:"; echo "$out" | head -5
      else ok; fi
    done
  done
  for cpp in internal external; do
    out=$("$BIN" --target=x86_64-linux-ldbl64 --cpp=$cpp --reject=all "$f" 2>&1 >/dev/null); code=$?
    if [ $code != 0 ] || [ -n "$out" ]; then
      bad "$(basename "$f") [ldbl64 --cpp=$cpp --reject=all]: exit $code:"; echo "$out" | head -5
    else ok; fi
  done
done

# With Clang as the host compiler (when it is installed), under both
# preprocessors: Clang's -E does not mark a system header's macro expanded
# in the program as system (line-marker flag 3), so the frontend's own
# headers must not spell long double there under the profile (#119).
CLANG=""
for c in clang clang-22 clang-21 clang-20 clang-19 clang-18 clang-17 clang-16 clang-15 clang-14; do
  if command -v "$c" > /dev/null 2>&1; then CLANG=$c; break; fi
done
if [ -n "$CLANG" ]; then
  noncomplex=$(for c in $ALL; do [ "$c" = complex ] || printf '%s,' "$c"; done); noncomplex=${noncomplex%,}
  for cpp in internal external; do
    for f in "$DIR"/ok/*.c; do
      out=$("$BIN" --cc="$CLANG" --cpp=$cpp --reject=all "$f" 2>&1 >/dev/null); code=$?
      if [ $code != 0 ] || [ -n "$out" ]; then
        bad "$(basename "$f") [--cc=$CLANG --cpp=$cpp --reject=all]: exit $code:"; echo "$out" | head -5
      else ok; fi
    done
    f="$DIR/fail/complex-tgmath.c"
    out=$("$BIN" --cc="$CLANG" --cpp=$cpp --reject="$noncomplex" "$f" 2>&1 >/dev/null); code=$?
    if [ $code != 0 ] || echo "$out" | grep -q ': error: '; then
      bad "$(basename "$f") [--cc=$CLANG --cpp=$cpp]: does not elaborate:"; echo "$out" | head -5
    else ok; fi
  done
else
  echo "skipped: the profile with Clang (clang is not installed)"
fi

# The standard headers under --reject=all, on every target.
HEADERS=$(sed -n '/^HEADERS="/,/"$/p' "$ROOT/tests/headers/run.sh" | tr -d '"' | sed 's/^HEADERS=//')
[ -n "$HEADERS" ] || bad "no HEADERS list in tests/headers/run.sh"
profile_headers() {  # profile_headers TARGET CC
  local target=$1 cc=$2 std hoststd h avail rest code out cls others n cpps cpp
  for std in c99 c11 c17 c23 gnu99 gnu11 gnu17 gnu23; do
    hoststd=$std
    case $std in
      *23) "$cc" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
    esac
    avail=""
    for h in $HEADERS; do
      if printf '#include <%s>\n' "$h" | env -u CPATH -u C_INCLUDE_PATH \
          "$cc" -std=$hoststd -E -x c - -o /dev/null 2> /dev/null; then avail="$avail $h"; fi
    done
    if [ -z "$avail" ]; then bad "headers [$target -std=$std]: the compiler $cc finds no standard header"; continue; fi
    cpps=internal; [ $std = gnu17 ] && cpps="internal external"
    # On aarch64-linux in the GNU dialects, glibc's <signal.h> includes
    # <sys/ucontext.h> and <sys/user.h>, whose register state has
    # __uint128_t members (the kernel's struct fpsimd_context), so it needs
    # __int128.
    sigcls=""
    case $target:$std in aarch64-linux:gnu*) sigcls=int128;; esac
    rest=""
    for h in $avail; do
      case $h in
        complex.h|tgmath.h|stdatomic.h) ;;
        signal.h) [ -n "$sigcls" ] || rest="$rest $h";;
        *) rest="$rest $h";;
      esac
    done
    for h in $rest; do printf '#include <%s>\n' "$h"; done > "$WORK/headers.c"
    for cpp in $cpps; do
      out=$("$BIN" --target=$target --cc="$cc" --cpp=$cpp -std=$std --reject=all "$WORK/headers.c" 2>&1 >/dev/null); code=$?
      if [ $code != 0 ] || [ -n "$out" ]; then
        bad "headers [$target -std=$std --cpp=$cpp --reject=all]:$rest: exit $code:"; echo "$out" | head -5
      else ok; fi
    done
    for h in $avail; do
      case $h in
        complex.h|tgmath.h) cls=complex;;
        stdatomic.h) cls=atomics;;
        signal.h) [ -n "$sigcls" ] || continue; cls=$sigcls;;
        *) continue;;
      esac
      printf '#include <%s>\n' "$h" > "$WORK/header.c"
      others=$(for c in $ALL; do [ "$c" = "$cls" ] || printf '%s,' "$c"; done); others=${others%,}
      for cpp in $cpps; do
        out=$("$BIN" --target=$target --cc="$cc" --cpp=$cpp -std=$std --reject=all "$WORK/header.c" 2>&1 >/dev/null); code=$?
        n=$(echo "$out" | grep ': error: ' | grep -vcF "[profile.$cls]")
        if [ $code != 1 ] || ! grep -qF -- "[profile.$cls]" <<< "$out" || [ "$n" != 0 ]; then
          bad "<$h> [$target -std=$std --cpp=$cpp --reject=all]: exit $code, expected only [profile.$cls]:"; echo "$out" | head -5
        else ok; fi
        out=$("$BIN" --target=$target --cc="$cc" --cpp=$cpp -std=$std --reject=$others "$WORK/header.c" 2>&1 >/dev/null); code=$?
        if [ $code != 0 ] || [ -n "$out" ]; then
          bad "<$h> [$target -std=$std --cpp=$cpp] with every class but $cls rejected: exit $code:"; echo "$out" | head -5
        else ok; fi
      done
    done
  done
}
profile_headers x86_64-linux "${CC:-cc}"
profile_headers x86_64-linux-ldbl64 "${CC:-cc}"
CROSS="${AARCH64_CC:-aarch64-linux-gnu-gcc}"
if [ "${CFRONTEND_QUICK:-}" = 1 ]; then
  echo "skipped: the headers on aarch64-linux (the quick tier; scripts/test.sh runs them in the full one)"
elif command -v "$CROSS" > /dev/null 2>&1; then
  profile_headers aarch64-linux "$CROSS"
elif [ "${CI:-}" = true ]; then
  bad "$CROSS is not installed: the headers are not checked on aarch64-linux"
else
  echo "skipped: the headers on aarch64-linux ($CROSS is not installed)"
  # Recorded for scripts/test.sh, whose full tier requires them.
  if [ -n "${CFRONTEND_SKIP_LOG:-}" ]; then echo "$CROSS is not installed (the aarch64-linux headers)" >> "$CFRONTEND_SKIP_LOG"; fi
fi

# The predefined macros.
cat > "$WORK/macros.c" <<'EOF'
#ifdef __STDC_NO_VLA__
no_vla __STDC_NO_VLA__
#endif
#ifdef __STDC_NO_ATOMICS__
no_atomics __STDC_NO_ATOMICS__
#endif
#ifdef __STDC_NO_COMPLEX__
no_complex __STDC_NO_COMPLEX__
#endif
#ifdef __STDC_NO_THREADS__
no_threads __STDC_NO_THREADS__
#endif
#ifndef __SIZEOF_INT128__
no_int128
#endif
#ifdef __LEAN_C_FRONTEND_NO_LONG_DOUBLE__
no_long_double __LEAN_C_FRONTEND_NO_LONG_DOUBLE__
#endif
#ifdef __LEAN_C_FRONTEND_NO_LIBC_BUILTINS__
no_libc_builtins __LEAN_C_FRONTEND_NO_LIBC_BUILTINS__
#endif
#if __has_builtin(__builtin_strlen) != !defined __LEAN_C_FRONTEND_NO_LIBC_BUILTINS__ || __has_builtin(__builtin___memcpy_chk) != !defined __LEAN_C_FRONTEND_NO_LIBC_BUILTINS__ || !__has_builtin(__builtin_memcpy)
has_builtin_wrong
#endif
#if __GCC_IEC_559_COMPLEX != 2
iec_559_complex __GCC_IEC_559_COMPLEX
#endif
#if __has_extension(c_atomic) == defined __STDC_NO_ATOMICS__ || __has_feature(c_atomic)
c_atomic_wrong
#endif
#if defined __GCC_ATOMIC_BOOL_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_CHAR_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_CHAR16_T_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_CHAR32_T_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_WCHAR_T_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_SHORT_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_INT_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_LONG_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_LLONG_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_POINTER_LOCK_FREE == defined __STDC_NO_ATOMICS__ || defined __GCC_ATOMIC_TEST_AND_SET_TRUEVAL == defined __STDC_NO_ATOMICS__
gcc_atomic_wrong
#endif
#if defined __GCC_HAVE_SYNC_COMPARE_AND_SWAP_1 == defined __STDC_NO_ATOMICS__ || defined __GCC_HAVE_SYNC_COMPARE_AND_SWAP_2 == defined __STDC_NO_ATOMICS__ || defined __GCC_HAVE_SYNC_COMPARE_AND_SWAP_4 == defined __STDC_NO_ATOMICS__ || defined __GCC_HAVE_SYNC_COMPARE_AND_SWAP_8 == defined __STDC_NO_ATOMICS__ || (defined __STDC_NO_ATOMICS__ && defined __GCC_HAVE_SYNC_COMPARE_AND_SWAP_16)
gcc_sync_wrong
#endif
#if !defined __ATOMIC_RELAXED || !defined __ATOMIC_SEQ_CST
no_memory_orders
#endif
#ifndef __STDC_IEC_559__
no_iec_559
#elif __STDC_IEC_559__ != 1
iec_559 __STDC_IEC_559__
#endif
#if __GCC_IEC_559 != 2
gcc_iec_559 __GCC_IEC_559
#endif
#if defined __STDC_IEC_559_COMPLEX__ || defined __STDC_IEC_60559_BFP__ || defined __STDC_IEC_60559_COMPLEX__
iec_559_complex_or_bfp
#endif
EOF
expect_macros() {  # expect_macros CLASSES EXPECTED [STD] [FILE]
  local cpp got opt="" std=${3:-gnu17} file=${4:-$WORK/macros.c}
  [ -n "$1" ] && opt="--reject=$1"
  for cpp in internal external; do
    if ! "$BIN" --cpp=$cpp -std=$std $opt -E "$file" > "$WORK/macros.i" 2> "$WORK/macros.err"; then
      bad "macros [--cpp=$cpp -std=$std $opt]: the preprocessor failed:"; head -5 "$WORK/macros.err"; continue
    fi
    got=$(grep -v '^#' "$WORK/macros.i" | tr -s ' \n' ' ' | sed 's/^ //; s/ $//')
    if [ "$got" != "$2" ]; then bad "macros [--cpp=$cpp -std=$std $opt]: got '$got', expected '$2'"; else ok; fi
  done
}
expect_macros "" ""
expect_macros vla "no_vla 1"
expect_macros atomics "no_atomics 1"
expect_macros complex "no_complex 1 iec_559_complex 0"
expect_macros int128 "no_int128"
expect_macros thread-local ""
expect_macros stmt-expr,switch,bitint,memcpy,asm-label,register-variable,nonscalar-cast,bit-field-type,mode,machine-constraint ""
expect_macros libc-builtin "no_libc_builtins 1"
expect_macros long-double "no_long_double 1"
expect_macros annex-f "iec_559_complex 0 no_iec_559 gcc_iec_559 0"
expect_macros all "no_vla 1 no_atomics 1 no_complex 1 no_int128 no_long_double 1 no_libc_builtins 1 iec_559_complex 0 no_iec_559 gcc_iec_559 0"
for std in c11 gnu23 c23; do
  expect_macros "" "" $std
  expect_macros annex-f "iec_559_complex 0 no_iec_559 gcc_iec_559 0" $std
done
# glibc's stdc-predef.h, included explicitly, follows __GCC_IEC_559 and
# __GCC_IEC_559_COMPLEX: it defines no Annex F or G macro under annex-f.
if [ -f /usr/include/stdc-predef.h ]; then
  { echo '#include <stdc-predef.h>'; cat "$WORK/macros.c"; } > "$WORK/predef.c"
  expect_macros annex-f "iec_559_complex 0 no_iec_559 gcc_iec_559 0" gnu17 "$WORK/predef.c"
  expect_macros annex-f "iec_559_complex 0 no_iec_559 gcc_iec_559 0" c23 "$WORK/predef.c"
fi
# The user's -U and -D still apply after the profile's macros.
for cpp in internal external; do
  if ! "$BIN" --cpp=$cpp --reject=vla -U__STDC_NO_VLA__ -E "$WORK/macros.c" > "$WORK/macros.i" 2> "$WORK/macros.err"; then
    bad "-U__STDC_NO_VLA__ after --reject=vla [--cpp=$cpp]: the preprocessor failed:"; head -5 "$WORK/macros.err"; continue
  fi
  got=$(grep -v '^#' "$WORK/macros.i" | tr -s ' \n' ' ' | sed 's/^ //; s/ $//')
  [ "$got" = "" ] && ok || bad "-U__STDC_NO_VLA__ after --reject=vla [--cpp=$cpp]: got '$got'"
done
# __has_builtin follows the libc-builtin class, not its macro, which the
# user may undefine: 0 for the libc builtins with both preprocessors.
printf '#if __has_builtin(__builtin_strlen)\nhas_strlen\n#endif\n' > "$WORK/hb.c"
for cpp in internal external; do
  got=$("$BIN" --cpp=$cpp --reject=libc-builtin -U__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__ -E "$WORK/hb.c" 2>&1 | grep -v '^#' | tr -d ' \n')
  [ "$got" = "" ] && ok || bad "-U__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__ after --reject=libc-builtin [--cpp=$cpp]: got '$got'"
  got=$("$BIN" --cpp=$cpp -E "$WORK/hb.c" 2>&1 | grep -v '^#' | tr -d ' \n')
  [ "$got" = "has_strlen" ] && ok || bad "__has_builtin(__builtin_strlen) without a profile [--cpp=$cpp]: got '$got'"
done
# __has_builtin follows the alloca class (#365) for the three alloca
# builtins, whatever the user's -D and -U of the private flag, with both
# preprocessors; the flag is never in the source's macro table.
printf '#if __has_builtin(__builtin_alloca)\nha\n#endif\n#if __has_builtin(__builtin_alloca_with_align)\nhw\n#endif\n#if __has_builtin(__builtin_alloca_with_align_and_max)\nhm\n#endif\n#ifdef __lean_cfront_no_alloca\nflag_seen\n#endif\n' > "$WORK/hal.c"
for cpp in internal external; do
  for opt in "" --reject=alloca --reject=all; do
    want=hahwhm; [ -n "$opt" ] && want=""
    for user in "" -D__lean_cfront_no_alloca -U__lean_cfront_no_alloca; do
      got=$("$BIN" --cpp=$cpp $opt $user -E "$WORK/hal.c" 2>&1 | grep -v '^#' | tr -d ' \n')
      [ "$got" = "$want" ] && ok || bad "__has_builtin of the alloca builtins ${opt:-without a profile} $user [--cpp=$cpp]: got '$got', expected '$want'"
    done
  done
done
# __has_extension(c_atomic) follows the atomics class alone (#330), not
# __STDC_NO_ATOMICS__ nor the features header's macros, which the user may
# define or undefine: 0 under the profile and 1 without it, with both
# preprocessors.
# The frontend's private flag is never in the source's macro table, and
# the frontend's own -D of it does not redefine the user's (no warning).
# An explicit #include of the features header keeps the answers.
printf '#if __has_extension(c_atomic)\nhas_c_atomic\n#endif\n#ifdef __lean_cfront_no_atomics\nflag_seen\n#endif\n' > "$WORK/he.c"
{ echo '#include <__lean_cfront_features.h>'; cat "$WORK/he.c"; } > "$WORK/he-inc.c"
for cpp in internal external; do
  got=$("$BIN" --cpp=$cpp --reject=atomics -U__STDC_NO_ATOMICS__ -U__lean_cfront_no_atomics \
    -D__lean_cfront_has_extension_c_atomic=1 -E "$WORK/he.c" 2>&1 | grep -v '^#' | grep -v 'warning: .*undefining' | tr -d ' \n')
  [ "$got" = "" ] && ok || bad "__has_extension(c_atomic) with --reject=atomics and the user's -D and -U [--cpp=$cpp]: got '$got'"
  got=$("$BIN" --cpp=$cpp -D__lean_cfront_no_atomics -D__STDC_NO_ATOMICS__ -E "$WORK/he.c" 2>&1 | grep -v '^#' | tr -d ' \n')
  [ "$got" = "has_c_atomic" ] && ok || bad "__has_extension(c_atomic) without a profile [--cpp=$cpp]: got '$got'"
  for opt in "" --reject=atomics; do
    got=$("$BIN" --cpp=$cpp $opt -D__lean_cfront_no_atomics=0 -E "$WORK/he.c" 2>&1 | grep -v '^#' | tr -d ' \n')
    want=has_c_atomic; [ -n "$opt" ] && want=""
    [ "$got" = "$want" ] && ok || bad "-D__lean_cfront_no_atomics=0 ${opt:-without a profile} [--cpp=$cpp]: got '$got', expected '$want'"
    got=$("$BIN" --cpp=$cpp $opt -E "$WORK/he-inc.c" 2>&1 | grep -v '^#' | tr -d ' \n')
    [ "$got" = "$want" ] && ok || bad "#include <__lean_cfront_features.h> ${opt:-without a profile} [--cpp=$cpp]: got '$got', expected '$want'"
  done
done
# An unknown class is a usage error.
if "$BIN" --reject=vla,bogus "$WORK/macros.c" > /dev/null 2>&1; then bad "--reject=bogus accepted"; else ok; fi

echo "profiles: $pass checks passed"
exit $fail
