#!/usr/bin/env bash
# Elaboration profiles (--reject=; docs/INTERFACE.md, Elaboration profiles).
#  fail/*.c  each uses one rejected feature class. The first line is
#            `/* expect: profile.CLASS [-std=STD] [plain=ID] [at LINE:COL]
#            [count N] */`. With --reject=CLASS (and with --reject=all), under
#            both preprocessors, lean-cfront exits 1 and reports
#            [profile.CLASS] (at LINE:COL with the built-in preprocessor,
#            whose columns are exact; exactly N errors with count N), and
#            the --diagnostics=json form exits 1, has an error [profile.CLASS]
#            and validates against docs/diagnostics.schema.json. Without a profile, and with a
#            profile that rejects every other class, the file elaborates
#            without errors, or, with plain=ID, fails with ID (a class that
#            is never supported).
#  fail/long-double*.c also on x86_64-linux-ldbl64: rejected with
#            [profile.long-double] under --reject=long-double and all, and
#            without errors with no profile (values are supported there).
#  ok/*.c    elaborate without diagnostics under --reject=all, with both
#            preprocessors and in every dialect, and on x86_64-linux-ldbl64.
#  The predefined macros of each class reach both preprocessors:
#            __STDC_NO_VLA__, __STDC_NO_ATOMICS__ and __STDC_NO_COMPLEX__ are
#            defined, and __SIZEOF_INT128__ is not, exactly when the profile
#            rejects their class (and the frontend's own
#            __LEAN_C_FRONTEND_NO_LONG_DOUBLE__ for long-double), __GCC_IEC_559_COMPLEX is 0 exactly when
#            complex types or Annex F are rejected (2 otherwise),
#            __STDC_IEC_559__ is 1 and __GCC_IEC_559 2 unless Annex F is
#            rejected (then the first is undefined and the second 0; in C23,
#            __STDC_IEC_60559_BFP__ and __STDC_IEC_60559_COMPLEX__ are never
#            defined, nor in any dialect __STDC_IEC_559_COMPLEX__, even after
#            an explicit #include <stdc-predef.h>), and
#            __STDC_NO_THREADS__ is never defined. Each preprocessor run must
#            succeed.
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
ALL="stmt-expr switch vla atomics thread-local complex int128 long-double bitint memcpy annex-f"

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
  others=$(for c in $ALL; do [ "$c" = "$class" ] || printf '%s,' "$c"; done); others=${others%,}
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
#if __GCC_IEC_559_COMPLEX != 2
iec_559_complex __GCC_IEC_559_COMPLEX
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
expect_macros stmt-expr,switch,bitint,memcpy ""
expect_macros long-double "no_long_double 1"
expect_macros annex-f "iec_559_complex 0 no_iec_559 gcc_iec_559 0"
expect_macros all "no_vla 1 no_atomics 1 no_complex 1 no_int128 no_long_double 1 iec_559_complex 0 no_iec_559 gcc_iec_559 0"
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
# An unknown class is a usage error.
if "$BIN" --reject=vla,bogus "$WORK/macros.c" > /dev/null 2>&1; then bad "--reject=bogus accepted"; else ok; fi

echo "profiles: $pass checks passed"
exit $fail
