#!/usr/bin/env bash
# The test suite, in two tiers (PLAN.md, Ground rules: CI):
#   scripts/test.sh          the full suite: every group. The nightly
#                            workflow runs it, and so does every local run
#                            before a merge.
#   scripts/test.sh --quick  the quick tier, which per-push CI runs: the
#                            groups marked `run` below, with CFRONTEND_QUICK=1
#                            exported, which the suites read to trim
#                            themselves (tests/json/run.sh checks a smaller
#                            corpus, and tests/profile/run.sh skips the
#                            aarch64-linux headers, as quick CI does not
#                            install the cross toolchain). The groups marked
#                            `full` (the second target under qemu, the
#                            corpora, real code, performance) are skipped.
#   scripts/test.sh [--quick] --list  print the groups that tier runs.
# The quick tier also unsets NIGHTLY, so its ranges stay the fixed ones.
# In the full tier a check skipped because a prerequisite is missing (the
# aarch64 cross toolchain or qemu-aarch64, tclsh for Valkey's Tcl tests,
# the real-code cache; the suites record it in $CFRONTEND_SKIP_LOG) fails
# the run, with a `SKIPPED required:` summary: the full tier must check
# everything. --allow-skips reports those skips but does not fail on them,
# for a machine that lacks the prerequisites (such as a host without the
# cross toolchain, whose aarch64 groups then run in the lcf-aarch64 image).
# In CI (CI=true) the suites fail on a missing prerequisite themselves.
# Every group runs even when an earlier one fails, so one run shows every
# failure.
set -uo pipefail
cd "$(dirname "$0")/.."
quick=0; list=0; allow_skips=0
for a in "$@"; do
  case $a in
    --quick) quick=1 ;;
    --list) list=1 ;;
    --allow-skips) allow_skips=1 ;;
    *) echo "usage: scripts/test.sh [--quick] [--allow-skips] [--list]" >&2; exit 2 ;;
  esac
done
if [ $quick = 1 ]; then
  export CFRONTEND_QUICK=1; unset NIGHTLY CFRONTEND_SKIP_LOG
else
  unset CFRONTEND_QUICK
  CFRONTEND_SKIP_LOG="$(mktemp)"; export CFRONTEND_SKIP_LOG
  trap 'rm -f "$CFRONTEND_SKIP_LOG"' EXIT
fi
if [ $list = 0 ]; then lake build && lake build fuzz cpp-agree || exit 1; fi
failed=(); skipped=()
run() {  # run <name> <command...>: in both tiers
  if [ $list = 1 ]; then echo "$1"; return; fi
  echo "== $1"
  if [ -n "${CFRONTEND_SKIP_LOG:-}" ]; then : > "$CFRONTEND_SKIP_LOG"; fi
  if ! "${@:2}"; then failed+=("$1"); fi
  if [ -s "${CFRONTEND_SKIP_LOG:-/dev/null}" ]; then
    skipped+=("$1 ($(sort -u "$CFRONTEND_SKIP_LOG" | paste -sd ';' - | sed 's/;/; /g'))")
  fi
}
full() {  # full <name> <command...>: in the full tier only
  if [ $quick = 1 ]; then return; fi
  run "$@"
}
run "unit tests" lake test
run "diagnostic coverage" python3 -I scripts/diag-coverage.py
run "CI preprocessing environment" tests/cli/ci-env.sh
run "predefined macros" tests/cli/predefined.sh
run "CLI" tests/cli/run.sh
run "audit needs git" tests/cli/audit-git.sh
run "audit cache keys" tests/cli/audit-cache.sh
run "audit cache on real artifacts" tests/cli/audit-cache-real.sh
run "real-code fetch retries" tests/realcode/fetch-retry.sh
run "headers" tests/headers/run.sh
run "headers use CC on both sides" tests/headers/cc-selection.sh
run "tgmath.h" tests/headers/tgmath.sh
run "own float.h and limits.h" tests/headers/own-headers.sh
run "own stdarg.h and stddef.h" tests/headers/stdarg-stddef.sh
run "own math.h" tests/headers/math.sh
run "minimal math.h" tests/headers/minimal-math.sh
run "header macro values" tests/headers/limits.sh
run "<stdatomic.h> operations" tests/headers/stdatomic.sh
run "parser" tests/parse/run.sh
run "elaborator" tests/elab/run.sh
run "floating literals against strtof and strtod" tests/floatlit/run.sh
run "elaboration profiles" tests/profile/run.sh
full "reconstruction (source fidelity)" tests/reconstruct/run.sh
full "--emit=c round trips" tests/emitc/run.sh
run "--emit=c under the sanitizers" tests/emitc/ubsan.sh
run "may_alias through --emit=c against GCC's alias analysis" tests/emitc/may-alias.sh
run "interpreter" tests/interp/run.sh
run "host floating-point environment" tests/interp/host-fenv.sh
run "exact operations on NaNs against GCC" tests/interp/exact-nan.sh
run "integration fixtures" tests/integration/run.sh
run "asm statements" tests/asm/run.sh
run "layout cross-checks" tests/layout/run.sh
run "static data cross-checks" tests/staticdata/run.sh
run "64-bit long double (x86_64-linux-ldbl64)" tests/ldbl64/run.sh
full "binary128 long double (aarch64-linux)" tests/ldbl128/run.sh
run "JSON interface" tests/json/run.sh
full "erasing enumerated types" tests/eraseenums/run.sh
run "staged elaboration against the pre-split oracle" tests/staged/run.sh
run "staged oracle re-recording" tests/staged/rerecord.sh
run "staged oracle script self-test" tests/staged/selftest.sh
run "Clang's elementwise builtins" tests/elementwise/run.sh
full "real code" tests/realcode/run.sh
full "musl and libc-test" tests/realcode/musl.sh
full "Valkey" tests/realcode/valkey.sh
# After the real-code groups, which fill the cache that its preprocessor
# agreement check (tests/cpp/agree.sh) reads.
full "second target (aarch64-linux)" tests/aarch64/run.sh
full "preprocessor agreement" tests/cpp/agree.sh
full "performance" tests/perf/run.sh
run "determinism" tests/determinism/run.sh
full "embedding C in Lean (include_c)" tests/embed/run.sh
run "fuzzing" tests/robustness/fuzz.sh
run "adversarial inputs" tests/robustness/adversarial.sh
run "generators" tests/generators/smoke.sh
run "generated programs through the interpreter" tests/generators/interp.sh
[ $list = 1 ] && exit 0
tier=full; [ $quick = 1 ] && tier=quick
status=0
if [ ${#skipped[@]} -ne 0 ]; then
  if [ $allow_skips = 1 ]; then
    echo "== SKIPPED required (allowed by --allow-skips):"
  else
    echo "== SKIPPED required (the full tier fails; --allow-skips to accept):"; status=1
  fi
  printf '   %s\n' "${skipped[@]}"
fi
if [ ${#failed[@]} -ne 0 ]; then
  echo "== FAILED ($tier tier): ${failed[*]}"; exit 1
fi
if [ $status = 0 ]; then echo "== all tests passed ($tier tier)"; fi
exit $status
