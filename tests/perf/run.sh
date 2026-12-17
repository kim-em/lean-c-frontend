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
# Preprocessing only (`-E`) keeps no provenance: 500000 lines of `int a;`
# take about 55 MB; recording the provenance as well took about 140 MB.
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 -I -c "import sys; open(sys.argv[1], 'w').write('int a;\n' * 500000)" "$work/many.c"
echo -n "-E without provenance: "
python3 -I "$ROOT/tests/perf/budget.py" 10 90 "$BIN" --cpp=internal -E -o /dev/null "$work/many.c"
