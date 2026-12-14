#!/usr/bin/env bash
# Performance and scaling (PLAN.md, Testing 11). The sqlite3.c time and
# memory budget is checked by tests/realcode/run.sh, which fetches it.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
python3 -I "$ROOT/tests/perf/scaling.py" --self-test
# The machine, for reading the measurements (and a baseline taken from them).
echo "machine: $(grep -m1 'model name' /proc/cpuinfo 2> /dev/null | sed 's/.*: //'), $(nproc) processors"
python3 -I "$ROOT/tests/perf/scaling.py" "$BIN" "$ROOT/tests/perf/baseline.json"
