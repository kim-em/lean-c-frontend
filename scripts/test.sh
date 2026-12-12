#!/usr/bin/env bash
# The whole test suite. CI runs exactly this.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
echo "== unit tests"; lake test
echo "== predefined macros"; tests/cli/predefined.sh
echo "== CLI"; tests/cli/run.sh
echo "== headers"; tests/headers/run.sh
echo "== generators"; tests/generators/smoke.sh
echo "== all tests passed"
