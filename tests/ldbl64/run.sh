#!/usr/bin/env bash
# The 64-bit long double target, x86_64-linux-ldbl64 (GCC's
# -mlong-double-64 on x86-64; docs/INTERFACE.md, Targets), against
# `gcc -mlong-double-64`:
#   - the option: -mlong-double-64 selects the target, as --target does;
#     it is rejected for aarch64-linux, where GCC has no such option; and
#     without it long double is the x87 format of x86_64-linux;
#   - the programs progs/*.c (arithmetic, conversions, literals, layout,
#     <float.h>, _Generic, calls): through the interpreter, GCC's output
#     must be among the observations (tests/interp/compare.py); their
#     --emit=c output, compiled by gcc -mlong-double-64, must behave as the
#     original, and compiled without the option must be refused (its
#     static assertion); their JSON encoding must round trip, validate
#     against docs/ast.schema.json and decode to the same program;
#   - the layout and static data cross-checks (tests/layout/crosscheck.py,
#     tests/staticdata/crosscheck.py) on progs/*.c, against
#     gcc -mlong-double-64;
#   - the minimal <math.h> (--minimal-math, #296): isnan and signbit on
#     the binary64 long double, NaNs too, against gcc -mlong-double-64;
#   - the bytes of NaNs whose payloads C fixes (tests/interp/progs/nan_bytes.c)
#     through the interpreter, against gcc -mlong-double-64;
#   - the must-fail programs fail/*.c (first line `/* expect: ID */`):
#     long double _Complex values, however they arise, are rejected with ID;
#   - the external preprocessor with GCC itself (no wrapper): the probes and
#     the preprocessing command get -mlong-double-64 from the target, and the
#     programs run the same with --cpp=external;
#   - with GCC behind a wrapper that adds -mlong-double-64: the predefined
#     macros (tests/cli/predefined.sh), the header macro values and feature
#     queries (tests/headers/limits.sh), the layout cross-checks
#     (tests/layout/run.sh) and the static data cross-checks
#     (tests/staticdata/run.sh).
# GCC names the compiler (default gcc).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
CMP=(python3 -I "$ROOT/tests/interp/compare.py")
RUNPROG=(python3 -I "$ROOT/tests/interp/runprog.py")
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0
ok() { pass=$((pass+1)); }
bad() { echo "FAIL $*"; fail=1; }
"$GCC" --version | head -1

# The option.
p="$ROOT/tests/ldbl64/progs/arith.c"
"$BIN" -mlong-double-64 --cc="$GCC" --emit=json -o "$WORK/a.json" "$p" 2> "$WORK/err" || bad "-mlong-double-64: $(head -1 "$WORK/err")"
"$BIN" --target=x86_64-linux-ldbl64 --cc="$GCC" --emit=json -o "$WORK/b.json" "$p" 2> "$WORK/err" || bad "--target=x86_64-linux-ldbl64: $(head -1 "$WORK/err")"
if cmp -s "$WORK/a.json" "$WORK/b.json" && grep -q '"target":"x86_64-linux-ldbl64"' "$WORK/a.json"; then ok
else bad "-mlong-double-64 and --target=x86_64-linux-ldbl64 differ"; fi
if "$BIN" --target=aarch64-linux -mlong-double-64 "$p" > /dev/null 2> "$WORK/err"; then
  bad "-mlong-double-64 accepted for aarch64-linux"
elif grep -q "not supported for the target .aarch64-linux." "$WORK/err"; then ok; else bad "aarch64-linux -mlong-double-64: $(head -1 "$WORK/err")"; fi
printf 'long double x = 1.0L;\n_Static_assert(sizeof x == 16 && __LDBL_MANT_DIG__ == 64, "x87");\n' > "$WORK/x87.c"
if "$BIN" --cc="$GCC" --emit=json -o "$WORK/c.json" "$WORK/x87.c" 2> "$WORK/err" &&
    grep -q '"target":"x86_64-linux"' "$WORK/c.json" && grep -q '"float80"' "$WORK/c.json"; then ok
else bad "without -mlong-double-64: not the x87 long double: $(head -1 "$WORK/err")"; fi

# GCC behind a wrapper that adds -mlong-double-64, and the frontend for the
# target, for the cross-check scripts.
printf '#!/bin/sh\nexec %s -mlong-double-64 "$@"\n' "$GCC" > "$WORK/gcc"; chmod +x "$WORK/gcc"
printf '#!/bin/sh\nexec "%s" --target=x86_64-linux-ldbl64 --cc="%s" -w "$@"\n' "$BIN" "$GCC" > "$WORK/fe"
chmod +x "$WORK/fe"

# The C library's long double rounding functions, which on x86-64 glibc
# take and return the x87 format whatever -mlong-double-64 says.
X87_ROUNDINGS="roundl floorl ceill truncl rintl nearbyintl roundevenl lrintl llrintl lroundl llroundl fabsl copysignl"
# x87_calls OBJ: the undefined symbols of OBJ among them (comma-separated,
# ELF version suffixes stripped); fails if nm cannot read OBJ.
x87_calls() {
  local syms
  syms=$(nm -u "$1") || return 1
  awk '{ print $NF }' <<< "$syms" | sed 's/@.*//' | sort -u |
    { grep -Fxf <(tr ' ' '\n' <<< "$X87_ROUNDINGS") || true; } | paste -sd, -
}

# The roundings (#230): GCC lowers __builtin_roundl (and GCC 15 floorl,
# ceill and truncl) to the C library's x87 functions, so GCC's output is
# no reference: each program checks its results against known values and
# exits 43 when all hold (roundl.c: 3 * 10 + 13; each.c checks every
# rounding on its own). The interpreter and the --emit=c output must exit
# 43, the --emit=c output must call no C library rounding function (it
# uses the double ones), and it must normalise to the original's
# declarations.
for p in "$ROOT"/tests/ldbl64/roundings/*.c; do
  n=$(basename "$p")
  "$BIN" -mlong-double-64 --cc="$GCC" -w --run "$p" > "$WORK/run.out" 2> "$WORK/run.err"
  if grep -qx "observation 1: exit 43" "$WORK/run.out" && grep -q "^run: 1 observation" "$WORK/run.out"; then ok
  else bad "$n: interpreter: $(sed -n 3p "$WORK/run.out")"; fi
  if ! "$BIN" -mlong-double-64 --cc="$GCC" -w --emit=c -o "$WORK/r.c" "$p" 2> "$WORK/err"; then
    bad "$n: --emit=c: $(head -1 "$WORK/err")"; continue
  fi
  if ! "$GCC" -mlong-double-64 -O0 -w -o "$WORK/r" "$WORK/r.c" -lm 2> "$WORK/err"; then
    bad "$n: gcc -mlong-double-64 rejects the --emit=c output: $(head -1 "$WORK/err")"; continue
  fi
  "$GCC" -mlong-double-64 -O0 -w -c -o "$WORK/r.o" "$WORK/r.c"
  if ! l=$(x87_calls "$WORK/r.o"); then bad "$n: nm cannot read the --emit=c output's object"
  elif [ -n "$l" ]; then bad "$n: the --emit=c output calls $l"
  else ok; fi
  "$WORK/r"; est=$?
  if [ "$est" = 43 ]; then ok; else bad "$n: the --emit=c output exits $est, not 43"; fi
  "$BIN" -mlong-double-64 --cc="$GCC" -w --emit=decls "$p" > "$WORK/d1" 2> /dev/null
  "$BIN" -mlong-double-64 --cc="$GCC" -w --emit=decls "$WORK/r.c" > "$WORK/d2" 2> /dev/null
  if [ -s "$WORK/d1" ] && cmp -s "$WORK/d1" "$WORK/d2"; then ok
  else bad "$n: the --emit=c output normalises differently"; fi
done

# The programs.
fe() { "$BIN" -mlong-double-64 --cc="$GCC" -w "$@"; }
for p in "$ROOT"/tests/ldbl64/progs/*.c; do
  n=$(basename "$p")
  if ! "$GCC" -mlong-double-64 -O0 -w -o "$WORK/p" "$p" -lm 2> "$WORK/err"; then
    bad "$n: gcc -mlong-double-64 rejects it: $(head -1 "$WORK/err")"; continue
  fi
  # GCC's output is the reference only if it calls none of the C library's
  # long double math functions, which take the x87 format (see roundings/).
  # (A fresh object for each program; if it cannot be made or read, the
  # program is no reference either.)
  o="$WORK/${n%.c}.o"
  if ! "$GCC" -mlong-double-64 -O0 -w -c -o "$o" "$p" 2> "$WORK/err"; then
    bad "$n: gcc -mlong-double-64 -c fails: $(head -1 "$WORK/err")"; continue
  fi
  if ! l=$(x87_calls "$o"); then bad "$n: nm cannot read GCC's object"; continue; fi
  if [ -n "$l" ]; then
    bad "$n: GCC calls the C library's x87 $l, so its output is no reference (see roundings/)"
    continue
  fi
  st=$("${RUNPROG[@]}" "$WORK/p" "$WORK/gcc.out")
  for cpp in internal external; do
    timeout 300 "$BIN" -mlong-double-64 --cc="$GCC" --cpp=$cpp -w --run "$p" > "$WORK/run.out" 2> "$WORK/run.err"
    if d=$("${CMP[@]}" prog "$WORK/run.out" "$WORK/gcc.out" "$st"); then ok
    else bad "$n: interpreter (--cpp=$cpp): $d"; head -3 "$WORK/run.err"; fi
  done
  if GCC="$WORK/gcc" python3 "$ROOT/tests/layout/crosscheck.py" "$WORK/fe" "$WORK/gcc" gnu17 "$p" > "$WORK/err" 2>&1
  then ok; else bad "$n: the layout cross-check fails:"; tail -5 "$WORK/err"; fi
  if CFRONTEND_TARGET=x86_64-linux-ldbl64 GCC="$WORK/gcc" CFRONTEND_CORPUS=1 \
      python3 "$ROOT/tests/staticdata/crosscheck.py" "$BIN" gnu17 "$p" > "$WORK/err" 2>&1
  then ok; else bad "$n: the static data cross-check fails:"; tail -5 "$WORK/err"; fi
  if ! fe --emit=c -o "$WORK/e.c" "$p" 2> "$WORK/err"; then bad "$n: --emit=c: $(head -1 "$WORK/err")"; continue; fi
  if ! "$GCC" -mlong-double-64 -O0 -w -o "$WORK/e" "$WORK/e.c" -lm 2> "$WORK/err"; then
    bad "$n: gcc -mlong-double-64 rejects the --emit=c output: $(head -1 "$WORK/err")"
  else
    est=$("${RUNPROG[@]}" "$WORK/e" "$WORK/e.out")
    if [ "$est" = "$st" ] && cmp -s "$WORK/gcc.out" "$WORK/e.out"; then ok
    else bad "$n: the --emit=c round trip gives $est, the original $st (or stdout differs)"; fi
  fi
  if "$GCC" -O0 -w -c -o "$WORK/x.o" "$WORK/e.c" 2> "$WORK/err"; then
    bad "$n: the --emit=c output compiles without -mlong-double-64"
  elif grep -q "compile with -mlong-double-64" "$WORK/err"; then ok
  else bad "$n: the --emit=c output without -mlong-double-64: $(head -1 "$WORK/err")"; fi
  if fe --emit=json-roundtrip "$p" > /dev/null 2> "$WORK/err"; then ok
  else bad "$n: --emit=json-roundtrip: $(head -1 "$WORK/err")"; fi
  # Fresh files for each program, and each emit's status checked.
  rm -f "$WORK/p.json" "$WORK/q.json"
  if ! fe --emit=json -o "$WORK/p.json" "$p" 2> "$WORK/err"; then
    bad "$n: --emit=json: $(head -1 "$WORK/err")"; continue
  fi
  if python3 -I "$ROOT/tests/json/schema.py" "$ROOT/docs/ast.schema.json" "$WORK/p.json" > "$WORK/err" 2>&1; then ok
  else bad "$n: the JSON does not validate: $(head -1 "$WORK/err")"; fi
  if "$BIN" --decode-json "$WORK/p.json" --emit=json -o "$WORK/q.json" 2> "$WORK/err" \
      && cmp -s "$WORK/p.json" "$WORK/q.json"; then ok
  else bad "$n: --decode-json does not reproduce the JSON: $(head -1 "$WORK/err")"; fi
done

# The must-fail programs.
for p in "$ROOT"/tests/ldbl64/fail/*.c; do
  n=$(basename "$p")
  id=$(head -1 "$p" | sed -n 's|^/\* expect: \([a-z0-9.-]*\) \*/$|\1|p')
  if fe "$p" > /dev/null 2> "$WORK/err"; then bad "fail/$n: accepted"
  elif grep -q "\[$id\]" "$WORK/err" && ! grep -q "internal" "$WORK/err"; then ok
  else bad "fail/$n: not $id: $(head -1 "$WORK/err")"; fi
done

# The minimal <math.h> (#296) on the binary64 long double, against
# gcc -mlong-double-64's builtins (glibc's macros): isnan and signbit of
# NaNs (tests/emitc/progs/minimal_math_nan.c) and of the other values
# (tests/interp/progs/minimal_math.c), through the --emit=c output and the
# interpreter. The output defines the header's binary64 long double
# functions, so it used the minimal header.
for p in "$ROOT"/tests/emitc/progs/minimal_math_nan.c "$ROOT"/tests/interp/progs/minimal_math.c; do
  n=$(basename "$p")
  if ! "$GCC" -mlong-double-64 -O0 -w -o "$WORK/mo" "$p" 2> "$WORK/err"; then
    bad "$n: gcc -mlong-double-64 rejects it: $(head -1 "$WORK/err")"; continue
  fi
  st=$("${RUNPROG[@]}" "$WORK/mo" "$WORK/mo.out")
  if ! fe --minimal-math --emit=c -o "$WORK/me.c" "$p" 2> "$WORK/err"; then
    bad "$n: --minimal-math --emit=c: $(head -1 "$WORK/err")"; continue
  fi
  if grep -q '__lean_cfront_isnanl' "$WORK/me.c" && grep -q '__lean_cfront_signbitl' "$WORK/me.c" &&
      ! grep -q 'FENV' "$WORK/me.c"; then ok
  else bad "$n: the --emit=c output lacks the minimal header's long double functions"; fi
  if ! "$GCC" -mlong-double-64 -O0 -w -o "$WORK/me" "$WORK/me.c" 2> "$WORK/err"; then
    bad "$n: gcc -mlong-double-64 rejects the --emit=c output: $(head -1 "$WORK/err")"; continue
  fi
  est=$("${RUNPROG[@]}" "$WORK/me" "$WORK/me.out")
  if [ "$est" = "$st" ] && cmp -s "$WORK/mo.out" "$WORK/me.out"; then ok
  else bad "$n: the --emit=c output gives $est, GCC $st (or stdout differs)"; diff "$WORK/mo.out" "$WORK/me.out" | head -5; fi
  timeout 300 "$BIN" -mlong-double-64 --cc="$GCC" -w --minimal-math --run "$p" > "$WORK/run.out" 2> "$WORK/run.err"
  if d=$("${CMP[@]}" prog "$WORK/run.out" "$WORK/mo.out" "$st"); then ok
  else bad "$n: interpreter: $d"; head -3 "$WORK/run.err"; fi
done

# The bytes of NaNs whose payloads C fixes, binary64 long double ones
# among them (docs/INTERP.md, Floating point), through the interpreter.
p="$ROOT/tests/interp/progs/nan_bytes.c"
if "$GCC" -mlong-double-64 -O0 -w -o "$WORK/nb" "$p" -lm 2> "$WORK/err"; then
  st=$("${RUNPROG[@]}" "$WORK/nb" "$WORK/nb.out")
  timeout 300 "$BIN" -mlong-double-64 --cc="$GCC" -w --run "$p" > "$WORK/run.out" 2> "$WORK/run.err"
  if d=$("${CMP[@]}" prog "$WORK/run.out" "$WORK/nb.out" "$st"); then ok
  else bad "nan_bytes.c: interpreter: $d"; head -3 "$WORK/run.err"; fi
else bad "nan_bytes.c: gcc -mlong-double-64 rejects it: $(head -1 "$WORK/err")"; fi

# The external preprocessor with GCC itself: the target's -mlong-double-64
# reaches the probes (which would otherwise refuse GCC's __LDBL_MANT_DIG__
# 64, cpp.target) and the preprocessing command.
p="$ROOT/tests/ldbl64/progs/macros.c"
if cmd=$("$BIN" -mlong-double-64 --cc="$GCC" --print-cpp-command "$p" 2> "$WORK/err") &&
    grep -q -- " -mlong-double-64 " <<< " $cmd "; then ok
else bad "the external preprocessing command has no -mlong-double-64: $cmd $(head -1 "$WORK/err")"; fi
if "$BIN" -mlong-double-64 --cc="$GCC" --cpp=external -E -o "$WORK/m.i" "$p" 2> "$WORK/err" && [ -s "$WORK/m.i" ]
then ok; else bad "--cpp=external with $GCC: $(head -1 "$WORK/err")"; fi
if "$BIN" --cc="$WORK/gcc" --cpp=external -E "$p" > /dev/null 2> "$WORK/err"; then
  bad "x86_64-linux accepted a compiler with -mlong-double-64"
elif grep -q "cpp.target" "$WORK/err"; then ok
else bad "x86_64-linux with a -mlong-double-64 compiler: $(head -1 "$WORK/err")"; fi

# The cross-checks, with GCC behind the wrapper that adds -mlong-double-64.
for check in tests/cli/predefined.sh tests/headers/limits.sh tests/layout/run.sh tests/staticdata/run.sh; do
  if CFRONTEND_TARGET=x86_64-linux-ldbl64 CC="$WORK/gcc" GCC="$WORK/gcc" "$ROOT/$check" > "$WORK/out" 2>&1; then
    ok; tail -1 "$WORK/out"
  else bad "$check for x86_64-linux-ldbl64:"; grep FAIL "$WORK/out" | head -10; fi
done

if [ $fail = 0 ]; then echo "x86_64-linux-ldbl64: $pass checks passed"; else echo "x86_64-linux-ldbl64: FAILED"; fi
exit $fail
