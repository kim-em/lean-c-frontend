#!/usr/bin/env bash
# The whole test suite. CI runs exactly this. Every group runs even when an
# earlier one fails, so one run shows every failure.
set -uo pipefail
cd "$(dirname "$0")/.."
lake build && lake build fuzz cpp-agree || exit 1
failed=()
run() {  # run <name> <command...>
  echo "== $1"
  if ! "${@:2}"; then failed+=("$1"); fi
}
run "unit tests" lake test
run "diagnostic coverage" python3 -I scripts/diag-coverage.py
run "CI preprocessing environment" tests/cli/ci-env.sh
run "predefined macros" tests/cli/predefined.sh
run "CLI" tests/cli/run.sh
run "audit needs git" tests/cli/audit-git.sh
run "headers" tests/headers/run.sh
run "headers use CC on both sides" tests/headers/cc-selection.sh
run "tgmath.h" tests/headers/tgmath.sh
run "own float.h and limits.h" tests/headers/own-headers.sh
run "own stdarg.h and stddef.h" tests/headers/stdarg-stddef.sh
run "own math.h" tests/headers/math.sh
run "header macro values" tests/headers/limits.sh
run "<stdatomic.h> operations" tests/headers/stdatomic.sh
run "parser" tests/parse/run.sh
run "elaborator" tests/elab/run.sh
run "floating literals against strtof and strtod" tests/floatlit/run.sh
run "elaboration profiles" tests/profile/run.sh
run "--emit=c round trips" tests/emitc/run.sh
run "interpreter" tests/interp/run.sh
run "integration fixtures" tests/integration/run.sh
run "asm statements" tests/asm/run.sh
run "layout cross-checks" tests/layout/run.sh
run "static data cross-checks" tests/staticdata/run.sh
run "second target (aarch64-linux)" tests/aarch64/run.sh
run "64-bit long double (x86_64-linux-ldbl64)" tests/ldbl64/run.sh
run "binary128 long double (aarch64-linux)" tests/ldbl128/run.sh
run "JSON interface" tests/json/run.sh
run "real code" tests/realcode/run.sh
run "musl and libc-test" tests/realcode/musl.sh
run "Valkey" tests/realcode/valkey.sh
run "preprocessor agreement" tests/cpp/agree.sh
run "performance" tests/perf/run.sh
run "determinism" tests/determinism/run.sh
run "fuzzing" tests/robustness/fuzz.sh
run "adversarial inputs" tests/robustness/adversarial.sh
run "generators" tests/generators/smoke.sh
run "generated programs through the interpreter" tests/generators/interp.sh
if [ ${#failed[@]} -ne 0 ]; then
  echo "== FAILED: ${failed[*]}"; exit 1
fi
echo "== all tests passed"
