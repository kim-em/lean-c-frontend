#!/usr/bin/env bash
# The 64-bit long double target, x86_64-linux-ldbl64 (GCC's
# -mlong-double-64 on x86-64; docs/INTERFACE.md, Targets), against
# `gcc -mlong-double-64`:
#   - the option: -mlong-double-64 selects the target, as --target does;
#     it is rejected for aarch64-linux, where GCC has no such option; and
#     without it long double values stay unsupported;
#   - the programs progs/*.c (arithmetic, conversions, literals, layout,
#     <float.h>, _Generic, calls): through the interpreter, GCC's output
#     must be among the observations (tests/interp/compare.py); their
#     --emit=c output, compiled by gcc -mlong-double-64, must behave as the
#     original, and compiled without the option must be refused (its
#     static assertion); their JSON encoding must round trip, validate
#     against docs/ast.schema.json and decode to the same program;
#   - with GCC behind a wrapper that adds -mlong-double-64: the predefined
#     macros (tests/cli/predefined.sh), the header macro values
#     (tests/headers/limits.sh), the layout cross-checks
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
if "$BIN" --cc="$GCC" "$p" > /dev/null 2> "$WORK/err"; then bad "long double values accepted without -mlong-double-64"
elif grep -q "unsupported.long-double" "$WORK/err"; then ok; else bad "without -mlong-double-64: $(head -1 "$WORK/err")"; fi

# The programs.
fe() { "$BIN" -mlong-double-64 --cc="$GCC" -w "$@"; }
for p in "$ROOT"/tests/ldbl64/progs/*.c; do
  n=$(basename "$p")
  if ! "$GCC" -mlong-double-64 -O0 -w -o "$WORK/p" "$p" -lm 2> "$WORK/err"; then
    bad "$n: gcc -mlong-double-64 rejects it: $(head -1 "$WORK/err")"; continue
  fi
  st=$("${RUNPROG[@]}" "$WORK/p" "$WORK/gcc.out")
  timeout 300 "$BIN" -mlong-double-64 --cc="$GCC" -w --run "$p" > "$WORK/run.out" 2> "$WORK/run.err"
  if d=$("${CMP[@]}" prog "$WORK/run.out" "$WORK/gcc.out" "$st"); then ok
  else bad "$n: interpreter: $d"; head -3 "$WORK/run.err"; fi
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
  fe --emit=json -o "$WORK/p.json" "$p" 2> /dev/null
  if python3 -I "$ROOT/tests/json/schema.py" "$ROOT/docs/ast.schema.json" "$WORK/p.json" > "$WORK/err" 2>&1; then ok
  else bad "$n: the JSON does not validate: $(head -1 "$WORK/err")"; fi
  if "$BIN" --decode-json "$WORK/p.json" --emit=json -o "$WORK/q.json" 2> "$WORK/err" \
      && cmp -s "$WORK/p.json" "$WORK/q.json"; then ok
  else bad "$n: --decode-json does not reproduce the JSON: $(head -1 "$WORK/err")"; fi
done

# The cross-checks, with GCC behind a wrapper that adds -mlong-double-64.
printf '#!/bin/sh\nexec %s -mlong-double-64 "$@"\n' "$GCC" > "$WORK/gcc"; chmod +x "$WORK/gcc"
for check in tests/cli/predefined.sh tests/headers/limits.sh tests/layout/run.sh tests/staticdata/run.sh; do
  if CFRONTEND_TARGET=x86_64-linux-ldbl64 CC="$WORK/gcc" GCC="$WORK/gcc" "$ROOT/$check" > "$WORK/out" 2>&1; then
    ok; tail -1 "$WORK/out"
  else bad "$check for x86_64-linux-ldbl64:"; grep FAIL "$WORK/out" | head -10; fi
done

if [ $fail = 0 ]; then echo "x86_64-linux-ldbl64: $pass checks passed"; else echo "x86_64-linux-ldbl64: FAILED"; fi
exit $fail
