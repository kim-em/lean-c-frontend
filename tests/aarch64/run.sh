#!/usr/bin/env bash
# The second target (PLAN.md, Testing 13): the checks that compare the
# frontend with GCC, run for Target.aarch64_linux against the cross compiler
# aarch64-linux-gnu-gcc. Generated probes are run under qemu-aarch64 (user
# mode); the static data check only inspects object files.
#
#   - the pinned CI preprocessing environment (tests/cli/ci-env.sh);
#   - the predefined macros, in every dialect (tests/cli/predefined.sh);
#   - the header smoke test, also with no `cc` to fall back on
#     (tests/headers/run.sh, cc-selection.sh), and the values of the
#     <limits.h>, <stdint.h>, <float.h> and <stdbool.h> macros
#     (tests/headers/limits.sh);
#   - the layout and enum cross-checks (tests/layout/run.sh);
#   - the static data cross-check (tests/staticdata/run.sh);
#   - the agreement of the built-in preprocessor with the external one
#     (tests/cpp/agree.sh): corpus, headers, real code and header tests;
#   - asm statements: AArch64 programs with asm, compiled by the cross
#     compiler, against their --emit=c round trip, under qemu-aarch64, and
#     the AArch64 constraint and clobber diagnostics (tests/asm/run.sh);
#   - the --emit=c round trip of the corpus and of the cross-translation-unit
#     programs (tests/emitc/run.sh), compiled by the cross compiler and run
#     under qemu-aarch64 through tests/aarch64/runguest.py, with the layout
#     and static data cross-checks on every program and output;
#   - a cross compiler configured for -fshort-enums is rejected;
#   - complex arithmetic, the floating-point environment and the bytes of
#     NaNs through the interpreter, against the cross compiler;
#   - the interpreter's programs (tests/interp/progs), which tests/emitc/run.sh
#     compiles but does not run, run under qemu-aarch64 against their
#     --emit=c round trip and their expect files (tests/aarch64/roundtrip.sh);
#   - the integration fixtures (tests/integration/run.sh);
#   - Clang's elementwise builtins (tests/elementwise/run.sh), but its parts
#     that use the pinned Clang and lean.h, which are native only.
#
# AARCH64_CC names the cross compiler (default aarch64-linux-gnu-gcc), its
# readelf and objcopy are TRIPLE-readelf and TRIPLE-objcopy for the triple
# it reports (-dumpmachine) unless AARCH64_READELF and AARCH64_OBJCOPY name
# them, and
# QEMU_LD_PREFIX its target libraries for qemu-aarch64 (default
# /usr/aarch64-linux-gnu). Without the cross compiler or qemu-aarch64 the
# checks are skipped, except in CI (CI=true), where that is a failure. On
# Ubuntu: apt-get install gcc-aarch64-linux-gnu libc6-dev-arm64-cross
# binutils-aarch64-linux-gnu qemu-user.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
CROSS="${AARCH64_CC:-aarch64-linux-gnu-gcc}"
# A skip is recorded in $CFRONTEND_SKIP_LOG when scripts/test.sh sets it.
missing() {
  if [ "${CI:-}" = true ]; then echo "FAIL: $1 is not installed"; exit 1; fi
  echo "skipped: $1 is not installed (see tests/aarch64/run.sh)"
  if [ -n "${CFRONTEND_SKIP_LOG:-}" ]; then echo "$1 is not installed" >> "$CFRONTEND_SKIP_LOG"; fi
  exit 0
}
command -v "$CROSS" > /dev/null 2>&1 || missing "$CROSS"
# The cross binutils are named after the compiler's target triple, whatever
# the compiler's own file name (aarch64-linux-gnu-gcc-15, a wrapper).
TRIPLE="$("$CROSS" -dumpmachine)"
READELF="${AARCH64_READELF:-$TRIPLE-readelf}"
OBJCOPY="${AARCH64_OBJCOPY:-$TRIPLE-objcopy}"
for tool in "$READELF" "$OBJCOPY" "$TRIPLE-nm" qemu-aarch64; do
  command -v "$tool" > /dev/null 2>&1 || missing "$tool"
done
export CFRONTEND_TARGET=aarch64-linux
LIBS="${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}"
RUN="qemu-aarch64 -L $LIBS"
"$CROSS" --version | head -1
failed=()
run() {  # run <name> <command...>
  echo "-- $1"
  if ! "${@:2}"; then failed+=("$1"); fi
}
run "CI preprocessing environment" env CC="$CROSS" "$ROOT/tests/cli/ci-env.sh"
run "predefined macros" env CC="$CROSS" "$ROOT/tests/cli/predefined.sh"
run "headers" env CC="$CROSS" "$ROOT/tests/headers/run.sh"
run "headers use CC on both sides" env CC="$CROSS" "$ROOT/tests/headers/cc-selection.sh"
run "header macro values" env CC="$CROSS" CFRONTEND_RUN="$RUN" "$ROOT/tests/headers/limits.sh"
run "layout cross-checks" env GCC="$CROSS" CFRONTEND_RUN="$RUN" "$ROOT/tests/layout/run.sh"
run "static data cross-checks" env GCC="$CROSS" READELF="$READELF" \
  OBJCOPY="$OBJCOPY" "$ROOT/tests/staticdata/run.sh"
# A cross compiler configured for short enums (-fshort-enums: one-byte
# enumerations, __ARM_SIZEOF_MINIMAL_ENUM 1) does not use the AAPCS64
# layout, so the frontend rejects it rather than lay enums out at 4 bytes.
short_enums() {
  local w; w="$(mktemp -d)"
  printf '#!/bin/sh\nexec %s -fshort-enums "$@"\n' "$CROSS" > "$w/cc"; chmod +x "$w/cc"
  printf 'enum Color { red, blue } c;\n' > "$w/e.c"
  local out; out=$("$ROOT/.lake/build/bin/lean-cfront" --target=aarch64-linux --cc="$w/cc" "$w/e.c" 2>&1)
  local code=$?; rm -rf "$w"
  if [ $code = 1 ] && grep -q "__ARM_SIZEOF_MINIMAL_ENUM" <<< "$out"; then
    echo "ok -fshort-enums compiler rejected"
  else echo "FAIL -fshort-enums compiler accepted (exit $code): $out" | head -3; return 1; fi
}
run "short enums rejected" short_enums
run "asm statements" env GCC="$CROSS" CFRONTEND_RUN="$RUN" "$ROOT/tests/asm/run.sh"
run "--emit=c round trips" env GCC="$CROSS" NM="$TRIPLE-nm" READELF="$READELF" OBJCOPY="$OBJCOPY" \
  CFRONTEND_RUN="$RUN" "$ROOT/tests/emitc/run.sh"
run "preprocessor agreement" env CC="$CROSS" CFRONTEND_RUN="$RUN" "$ROOT/tests/cpp/agree.sh"
# Complex arithmetic, whose double division GCC computes with fused
# multiply-adds on AArch64 (docs/INTERP.md): the interpreter's observations
# for the target include the cross-compiled program's, run under qemu (an
# interpreter run out of fuel is skipped, as in tests/interp/run.sh), and the
# program's --emit=c output for the target, cross-compiled, behaves as the
# original. Likewise the programs of the floating-point environment
# (fenv_*.c, compiled with their `gcc-flags`), whose complex products and
# quotients, and conversions, GCC computes with its run-time library. And
# the programs that read the bytes of NaNs (nan_bytes.c, and isnan of the
# minimal <math.h>, with `--minimal-math` on one of their first two
# lines), binary128 long double ones among them (docs/INTERP.md, Floating
# point).
complex_interp() {
  local w f n ok=0 bad=0 skip=0 eok=0 st est r d needs major mm
  w="$(mktemp -d)"
  major=$("$CROSS" -dumpversion | cut -d. -f1)
  for f in "$ROOT"/tests/interp/progs/complex_*.c "$ROOT"/tests/interp/progs/fenv_*.c \
      "$ROOT"/tests/interp/progs/nan_bytes.c "$ROOT"/tests/interp/progs/minimal_math.c \
      "$ROOT"/tests/emitc/progs/minimal_math_nan.c; do
    n=$(basename "$f")
    mm=(); if head -2 "$f" | grep -q -- '--minimal-math'; then mm=(--minimal-math); fi
    needs=$(head -2 "$f" | sed -n 's|.*needs-gcc: \([0-9]*\).*|\1|p')
    if [ -n "$needs" ] && [ "$major" -lt "$needs" ]; then skip=$((skip+1)); continue; fi
    # `gcc-flags: FLAGS` on the first two lines (tests/interp/run.sh).
    gflags=$(head -2 "$f" | sed -n 's|.*gcc-flags: \([^*]*[^* ]\) *\*/.*|\1|p')
    # shellcheck disable=SC2086
    if ! "$CROSS" -O0 $gflags -w -o "$w/p" "$f" -lm -latomic 2> "$w/err"; then
      echo "FAIL $n: the cross compiler rejects it"; head -3 "$w/err"; bad=$((bad+1)); continue
    fi
    $RUN "$w/p" > "$w/gcc.out"; st="exit $?"
    timeout 300 "$ROOT/.lake/build/bin/lean-cfront" --target=aarch64-linux --cc="$CROSS" "${mm[@]}" -w --run "$f" \
      > "$w/run.out" 2> "$w/run.err"
    d=$(python3 -I "$ROOT/tests/interp/compare.py" prog "$w/run.out" "$w/gcc.out" "$st"); r=$?
    case $r in
      0) ok=$((ok+1)) ;;
      2) skip=$((skip+1)); echo "SKIP $n: $d" ;;
      *) echo "FAIL $n: $d" | head -3; bad=$((bad+1)) ;;
    esac
    # The round trip through --emit=c for the target.
    if ! "$ROOT/.lake/build/bin/lean-cfront" --target=aarch64-linux --cc="$CROSS" "${mm[@]}" -w --emit=c "$f" \
        > "$w/e.c" 2> "$w/e.err"; then
      echo "FAIL $n: --emit=c failed"; head -3 "$w/e.err"; bad=$((bad+1)); continue
    fi
    if ! "$CROSS" -O0 -w -o "$w/e" "$w/e.c" -lm -latomic 2> "$w/err"; then
      echo "FAIL $n: the cross compiler rejects the --emit=c output"; head -3 "$w/err"; bad=$((bad+1)); continue
    fi
    $RUN "$w/e" > "$w/e.out"; est="exit $?"
    if [ "$est" != "$st" ] || ! cmp -s "$w/gcc.out" "$w/e.out"; then
      echo "FAIL $n: the --emit=c round trip gives $est, the original $st (or stdout differs)"
      bad=$((bad+1))
    else eok=$((eok+1)); fi
  done
  rm -rf "$w"
  echo "complex, fenv and NaN byte programs on aarch64-linux: $ok agree with the cross compiler ($eok round trips), $skip skipped, $bad fail"
  [ $bad = 0 ]
}
run "complex arithmetic, the floating-point environment and NaN bytes through the interpreter" complex_interp
run "the interpreter's programs under qemu" env GCC="$CROSS" CFRONTEND_RUN="$RUN" "$ROOT/tests/aarch64/roundtrip.sh"
run "integration fixtures" env GCC="$CROSS" CFRONTEND_RUN="$RUN" "$ROOT/tests/integration/run.sh"
run "Clang's elementwise builtins" env GCC="$CROSS" NM="$TRIPLE-nm" READELF="$READELF" OBJCOPY="$OBJCOPY" CFRONTEND_RUN="$RUN" "$ROOT/tests/elementwise/run.sh"
if [ ${#failed[@]} -ne 0 ]; then
  echo "-- aarch64 FAILED: ${failed[*]}"; exit 1
fi
echo "-- aarch64-linux: all cross-checks passed"
