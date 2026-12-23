#!/usr/bin/env bash
# Performance and scaling (PLAN.md, Testing 11). The sqlite3.c time (in
# calibration units, decision 92) and memory budget is checked by
# tests/realcode/run.sh, which fetches it.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
python3 -I "$ROOT/tests/perf/scaling.py" --self-test
python3 -I "$ROOT/tests/perf/budget.py" --self-test
# The machine, for reading the measurements (and a baseline taken from them).
echo "machine: $(grep -m1 'model name' /proc/cpuinfo 2> /dev/null | sed 's/.*: //'), $(nproc) processors"
# Unbuffered (-u): scaling.py prints each shape's times as it measures it,
# so that a run cut short (a CI job's timeout) shows how far it got.
python3 -I -u "$ROOT/tests/perf/scaling.py" "$BIN" "$ROOT/tests/perf/baseline.json"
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
# The output is captured before it is searched: under `pipefail`, `grep -q`
# exiting at its first match can kill the frontend with SIGPIPE. The refusal
# must exit with status 1.
rc=0; over="$("$BIN" --emit=data -o /dev/null "$work/mask-over.c" 2>&1)" || rc=$?
if [ "$rc" = 1 ] && grep -qF '[unsupported.data-size]' <<< "$over"; then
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
# Statement expressions nested 200 deep, each the folded lvalue (`({ 0 ?
# ({ ...; INNER; }) : x; })`) of the one around it, with 500 statements
# each: whether each is an lvalue looks for compound literals in its final
# expression outside the statement expressions in it
# (`Elab.noOwnCompoundLit`), which must not walk their bodies. Walking
# them, every level walked the levels below it: 3.65 s (elaboration 3.3 s
# at 128 deep), against 0.8 s, on an AMD EPYC 9R14 host (Codex review of
# the restore of #392 and #412).
python3 -I -c "
import sys
body = ' '.join('y = y + %d;' % i for i in range(500))
e = 'x'
for i in range(200):
    e = '({ 0 ? ({ %s %s; }) : x; })' % (body, e)
open(sys.argv[1], 'w').write('int main(void) { int x = 0, y = 0;\n  %s = 1;\n  return x - 1;\n}\n' % e)" "$work/stmt-expr-lvalues.c"
echo -n "nested lvalue statement expressions: "
python3 -I "$ROOT/tests/perf/budget.py" 2 512 "$BIN" "$work/stmt-expr-lvalues.c"
# --emit=c of a chain of 4000 block-scope typedefs, each a pointer to a
# function of two of the one before, over `int (*)[n]` (tests/json/temps.c,
# #445): the parameters' bounds are `[*]`, which a file-scope typedef may
# spell, so each type of more than 256 nodes is printed by a generated
# name and the output is linear in the chain. Printed in full, a type of
# the chain doubled at each link, and 60 links did not finish in 120 s;
# about 0.23 s and 64 MB on an AMD EPYC 9R14 host.
python3 -I -c "
import sys
n = 4000
out = ['int shared(int n) {', '  typedef int (*P0)[n];']
out += ['  typedef void (*P%d)(P%d, P%d);' % (i, i - 1, i - 1) for i in range(1, n + 1)]
out += ['  P%d p = (P%d)0;' % (n, n), '  return p != 0;', '}']
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')" "$work/vm-param-chain.c"
echo -n "--emit=c of a chain over a variably modified parameter: "
python3 -I "$ROOT/tests/perf/budget.py" 3 256 "$BIN" --emit=c -o /dev/null "$work/vm-param-chain.c"
# Static initialisers whose pointer conditionals nest 200 deep in their
# conditions, each converting a pointer to an integer and back
# (`((int *)(long)X ? &g : 0)`), 4 of each kind: the fold evaluates each
# node once, also through the integer (`foldPtrConds.addrSumV`), and the
# constant evaluator does not lower the pointer constant an address
# converted to an integer is of (`TypedSource.Expr.toAstConst`). Folding
# each round trip with `addrSum` and then again took time cubic in the
# depth: 6.3 s against 0.12 s on an AMD EPYC 9R14 host (elaborate
# instructions 1582M, 9612M, 65401M at 50, 100, 200 deep, against 64M,
# 126M, 249M; issue #406).
python3 -I -c "
import sys
e = '&g'
for _ in range(200):
    e = '((int*)(long)%s ? &g : 0)' % e
out = ['int g;']
for k in range(4):
    out += ['int x%d = %s != 0;' % (k, e), '_Bool b%d = %s;' % (k, e), 'int *p%d = %s;' % (k, e),
            'long y%d = (long)%s;' % (k, e)]
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')" "$work/round-trip-conditions.c"
echo -n "nested round-trip pointer conditions: "
python3 -I "$ROOT/tests/perf/budget.py" 1 256 "$BIN" "$work/round-trip-conditions.c"
# A sum of 4096 addresses converted to integers, under 600 conversions
# between integers, converted back to a pointer once 4095 of the addresses
# cancel out: the conversions an address passes through are recorded
# (`AddrSum.replaced`, #451) as chunks its trail shares with the others',
# not copied into each (copied, the peak was 124 MB against 72 MB, about
# that of main without the record, on an AMD EPYC 9R14 host; 1.4 s).
python3 -I -c "
import sys
def bal(xs):
    if len(xs) == 1: return xs[0]
    m = len(xs) // 2
    return '(%s + %s)' % (bal(xs[:m]), bal(xs[m:]))
n = 4096
out = ['int g%d;' % i for i in range(n)]
s = '(long)(unsigned long)' * 300 + bal(['(long)&g%d' % i for i in range(n)])
out.append('int *p = (int *)((%s) - %s);' % (s, bal(['(long)&g%d' % i for i in range(1, n)])))
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')" "$work/round-trip-trail.c"
echo -n "a round trip's conversions around a wide sum: "
python3 -I "$ROOT/tests/perf/budget.py" 4 112 "$BIN" "$work/round-trip-trail.c"
# 16000 functions, each with a `static` object declared in the operand of
# `__builtin_constant_p`, which `State.discarding` moves to the source-only
# storage: it erases the object's entries from the tables by index and the
# names linked to it (`State.linkedObjects`), not by filtering every table
# of the translation unit, and the uses `discarded` keeps are computed
# before it, so that no table is shared while it updates them: 9.5 s
# against 0.94 s on an AMD EPYC 9R14 host (elaborate instructions 1157M,
# 4130M, 15531M from 2000 to 8000 functions, against 228M, 457M, 914M;
# issue #408).
python3 -I -c "
import sys
n = 16000
out = ['int f%d(void) { return __builtin_constant_p(({ static int s; s; })); }' % i for i in range(n)]
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')" "$work/discarded-statics.c"
echo -n "statics in discarded operands: "
python3 -I "$ROOT/tests/perf/budget.py" 3 512 "$BIN" "$work/discarded-statics.c"
# A chain of 32000 `__typeof__(*x)` declarations, each one pointer level
# shallower than the one before (scaling.py's typeof-derefs, a JSON-only
# shape, whose elaboration the scaling check does not measure): the check
# for hidden bounds of a `typeof` operand walked the whole type at each
# declaration, quadratic; it asks `isVMM`, which decides each type node
# once, first. About 1.1 s and 227 MB on an AMD EPYC 9R14 host, against
# 7.7 s before (issues #485, #539).
python3 -I -c "
import sys
n = 32000
out = ['typedef int %sT;' % ('*' * n), 'T x0;']
out += ['__typeof__(*x%d) x%d;' % (i - 1, i) for i in range(1, n)]
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')" "$work/typeof-derefs.c"
echo -n "typeof-derefs chain: "
python3 -I "$ROOT/tests/perf/budget.py" 4 384 "$BIN" --emit=json -o /dev/null "$work/typeof-derefs.c"
# Two chains of 2000 typedefs of function types, each taking and returning
# the one before twice, one built from an aligned typedef (`A`) and the
# other from `int`, so that each is exponentially larger as a tree than in
# memory, and an object and a function declared with each, both orders,
# with internal and external linkage: the merge of a redeclaration's
# aligned types (`Elab.gccMerge`, #550) walks the pairs of nodes through a
# memo (`gccMergeQM`). Without it, 200 levels exhausted 8 GB in under 7 s;
# with it, 2000 levels take about 0.2 s and 61 MB on an AMD EPYC 9R14 host
# (Codex review of #550).
python3 -I -c "
import sys
n = 2000
out = ['typedef int __attribute__((aligned(8))) A;', 'typedef A *P0;', 'typedef int *Q0;']
for i in range(1, n):
    out.append('typedef P%d (*P%d)(P%d, P%d);' % (i - 1, i, i - 1, i - 1))
    out.append('typedef Q%d (*Q%d)(Q%d, Q%d);' % (i - 1, i, i - 1, i - 1))
m = n - 1
out += ['static P%d x; static Q%d x;' % (m, m), 'static Q%d y; static P%d y;' % (m, m),
        'P%d e; Q%d e;' % (m, m), 'static P%d f(void); static Q%d f(void);' % (m, m),
        'Q%d g(void); P%d g(void);' % (m, m),
        'int k = sizeof x + sizeof y + sizeof e + sizeof f() + sizeof g();']
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')" "$work/aligned-redecl-dag.c"
echo -n "aligned redeclaration DAG chain: "
python3 -I "$ROOT/tests/perf/budget.py" 3 256 "$BIN" "$work/aligned-redecl-dag.c"
