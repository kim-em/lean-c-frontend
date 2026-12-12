#!/usr/bin/env bash
# The pinned preprocessing environment of CI (PLAN.md, Preprocessing: "Pin
# and record the preprocessing environment").
#
# CI runs on ubuntu-latest, whose compiler and headers change when GitHub
# moves that label. This check makes such a change fail loudly: the probed
# environment (compiler, its full version line, family, major version,
# triple, sysroot, builtin header directory and system include directories,
# from --print-cpp-env) must equal tests/ci/cpp-env.expected. After a deliberate change of
# runner, update that file (and docs/PREPROCESSING.md) in the same commit.
#
# It runs only when CI=true (as GitHub Actions sets it); elsewhere the host
# environment is the developer's own.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
EXPECTED="$ROOT/tests/ci/cpp-env.expected"
if [ "${CI:-}" != true ]; then
  echo "skipped: CI is not 'true' (this check pins the CI runner's environment)"
  exit 0
fi
if ! env_out=$("$BIN" --print-cpp-env); then
  echo "FAIL: lean-cfront --print-cpp-env failed"; exit 1
fi
got=$(printf '%s\n' "$env_out" |
  grep -E '^(compiler|version|family|major-version|triple|sysroot|builtin-include-dir|system-include-dir):')
if [ "$got" != "$(cat "$EXPECTED")" ]; then
  echo "FAIL: the preprocessing environment differs from tests/ci/cpp-env.expected:"
  diff <(cat "$EXPECTED") <(printf '%s\n' "$got") | sed 's/^/  /'
  echo "If the runner changed deliberately, update tests/ci/cpp-env.expected."
  exit 1
fi
echo "ok: the preprocessing environment matches tests/ci/cpp-env.expected"
