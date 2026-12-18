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
# --emit=data's defined-bit mask (one byte per byte of an initialized
# object, #262): built for an object of 2^24 bytes (a 32 MiB line), refused
# above (unsupported.data-size).
printf 'char s[1 << 24] = "abc";\n' > "$work/mask-max.c"
echo -n "data mask at 2^24 bytes: "
python3 -I "$ROOT/tests/perf/budget.py" 20 2048 "$BIN" --emit=data -o /dev/null "$work/mask-max.c"
printf 'char s[(1 << 24) + 1] = "abc";\n' > "$work/mask-over.c"
# Capture the output before grepping it: under `pipefail`, `grep -q` exiting at
# its first match can kill the frontend with SIGPIPE, and the frontend's own
# exit status 1 (it refuses the program) would fail the pipeline anyway.
over="$("$BIN" --emit=data -o /dev/null "$work/mask-over.c" 2>&1 || true)"
if grep -q 'unsupported.data-size' <<< "$over"; then
  echo "data mask above 2^24 bytes: refused"
else echo "FAIL data mask above 2^24 bytes: not refused"; exit 1; fi
# A chain of 16000 typedefs of arrays of 2^62 elements over a GNU empty
# structure: every level has size zero, so the declarator's object-size
# check never bounds the product of the lengths, which the elaborator's
# memo of array chains caps (`TypeMemo.chainMultCap`). Kept exact, the
# products took 1.1 GB (one word longer at each level); about 75 MB and
# 0.35 s on an AMD EPYC 9R14 host (9.7 s on 38562b9, which walked each
# chain at each typedef, issue #239).
python3 -I -c "
import sys
n = 16000
out = ['struct E {};', 'typedef struct E A0[4611686018427387904L];']
out += ['typedef A%d A%d[4611686018427387904L];' % (i - 1, i) for i in range(1, n)]
out.append('A%d x;' % (n - 1))
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')" "$work/empty-chain.c"
echo -n "zero-size array chain: "
python3 -I "$ROOT/tests/perf/budget.py" 3 256 "$BIN" "$work/empty-chain.c"
