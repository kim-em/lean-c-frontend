# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Performance and scaling tests (PLAN.md, Testing 11).

For each input shape, generate inputs of doubling size, run
`lean-cfront --time-phases` on each (best of several runs) and check the
following. Each input is run twice: with the default `--emit=summary`,
measuring every phase, and with `--emit=json`, measuring the `serialise`
phase only (the JSON encoder), as the shape `NAME [json]`; a shape of
TYPED_JSON is also run with `--emit=typed-json`, measuring the
`serialise` phase only (the typed source tree's encoder), as the shape
`NAME [typed-json]`. A shape of
LINKED is of several translation units, linked and run (`--run` with each
unit's file): its generator gives the source of each, and it is measured
in its `link` phase only.

  * scaling: no phase's time grows by more than 2.5 per doubling of the
    input at every pair of adjacent sizes whose times are long enough to
    measure (decision 75: a knee in the caches makes one pair exceed it,
    superlinear work every pair); every shape has three sizes at least;
  * baseline: at the largest size, no phase long enough to measure is more
    than 25% slower than the stored baseline (enforced in CI, where the
    baseline is measured), and a shape with such a phase has a baseline.
    Every phase is recorded, the short ones too, so that a phase short on
    the machine that measured the baseline is compared on a slower one. Times
    are divided by the time of a fixed calibration workload (`lean-cfront
    --calibrate=N`, shaped like the frontend's own work), so the baseline
    does not depend on the speed of the machine.
    The baseline is CI's `measured:` line (printed by every run: the
    times the verdict used, after any re-measuring), taken
    over several runs (the largest value of each phase).

Noise. The thresholds are PLAN.md's; what keeps a shared CI runner's noise
from failing them is how the times are measured:

  * every time is the minimum over RUNS runs (5: a burst of load that
    slows a third of the runs leaves the minimum of 5 slowed one time in
    250, of 3 one time in 27);
  * the runs are in rounds: each round runs every size of a shape once,
    smallest first, and then the calibration workload (`measure_rounds`).
    So the sizes whose times a doubling compares are measured seconds
    apart, under the same load, not one size's runs after the other's; and
    the largest size, the one compared with the baseline, is normalised by
    a calibration measured with it (the calibration's minimum varies by up
    to 6% over a run of this script on a CI runner);
  * a doubling is taken round by round: the median over the rounds of the
    factor between the times one round measured (`scaling_failures`), so
    that one fast reading at the smaller size cannot fail a linear phase;
  * a failure must persist: a shape that fails the baseline has its
    largest size measured again (RUNS runs, with the calibration), keeping
    the lower normalised time of each phase, and one that fails scaling (a
    phase over the limit at every pair, or a phase it is for long enough
    to measure at too few sizes, "not checked") has every size measured
    again, each measurement replacing the last; up to REMEASURE times, and
    it fails only if every measurement fails (`remeasure_scaling`). Only
    a missing baseline, which measuring cannot clear, is not measured
    again; so a run measures each failing shape at most REMEASURE more
    times;
  * the step where the program outgrows the processor's caches is not
    noise, and measuring again does not clear it: a phase fails only if
    every pair of sizes exceeds the limit, and the sizes of each shape
    include a pair past the step (see SHAPES; on some runners the step
    spans two doublings; an instruction count, `perf stat -e
    instructions:u`, tells such a step from superlinear work).

Baselines per machine. The calibration does not make memory-bound phases
comparable across processors (on AMD EPYC 9V45 runners, checking `jumps`
takes 1.4 times as many calibration units as on Intel Xeon 6975P-C and AMD
EPYC 9V74 runners, for the same instructions), so BASELINE has one baseline
per processor model, the `model name` of /proc/cpuinfo (MACHINE overrides
it), each taken from the runs on that model only:

    {"machines": {"MODEL": {SHAPE: {PHASE: VALUE}}}, "default": {...}}

A shape in this machine's baseline is compared with it. A shape that is
not (a new model, or a new shape not yet measured on this model) is
compared with "default", the largest value of each phase over every
model's, and its slowdowns are reported but not enforced: other models'
values do not fit this one (AMD EPYC 7763 runners, compared with the
default, took 1.3 to 1.4 times its calibration units for phases nobody
changed). A shape with no baseline at all fails. The `machine:` line of
tests/perf/run.sh names the model, so that its baseline can be added from
the CI log (--from-logs).

Usage: scaling.py EXE BASELINE [--update] [--self-test] [--shape=NAME]...
       scaling.py --from-logs BASELINE [--shape=NAME]... LOG...
  --update     write the measured values to this machine's baseline (and
               raise "default" to them) instead of comparing
  --shape=NAME (with EXE) measure the shape NAME only (and NAME [json]),
               not every shape (the shapes of OPT_IN are measured only
               this way); with --update, not allowed
  --self-test  check that a quadratic phase and a slowed phase are caught
  --from-logs  write to BASELINE, for each machine model, the largest value
               of each phase over the `measured:` lines of the LOGs run on
               it (CI logs, `gh run view --log`: the model is the `machine:`
               line before them), and "default" from all of them; with
               --shape=NAME, only the shapes NAME and NAME [json]
               (repeatable), keeping BASELINE's values for the others.
               Each `measured:` line records the size of each shape's
               times, and a log whose size for a shape is not its largest
               size now (or that records no sizes) is refused; with
               --shape=NAME, only for the shapes taken.
"""
import json
import math
import os
import statistics
import subprocess
import sys
import tempfile

RUNS = 5
# How many times a failing shape is measured again before it fails.
REMEASURE = 3
# Smaller times are too noisy for the checks. Small inputs also fit in the
# processor's caches, which makes the step to inputs that do not look
# superlinear; the sizes below are chosen so that most measured points are
# past it.
MIN_MS = 40.0
DOUBLING_LIMIT = 2.5
# The fewest sizes a shape may have: a knee in the caches makes one pair of
# sizes exceed DOUBLING_LIMIT, superlinear work every pair
# (`scaling_failures`).
MIN_SIZES = 3
BASELINE_LIMIT = 1.25
CALIBRATION_N = 100000
# The phases `--time-phases` reports, in order: every successful run must
# report each of them exactly once, and no other. The preprocessing phase is the built-in
# preprocessor's, except for shapes run with `--cpp=external`, where it is
# the host's and not ours to measure; it includes the host probe, which takes
# the same time at every size. A shape run with `--no-check` (EMIT) reports
# every phase but check.
PHASES = ["preprocess", "lex", "parse", "elaborate", "check", "serialise"]
# The phases of `--emit=reconstruct` (the reconstruction test, PLAN.md,
# *Source fidelity*), which stops after parsing; ORDER lists every phase.
RECONSTRUCT_PHASES = ["preprocess", "lex", "parse", "reconstruct"]
# The phases of a run of several translation units (`--run`, LINKED,
# with `--no-check`): each unit's elaboration, the link and the run.
LINK_PHASES = ["elaborate", "link", "run"]
ORDER = PHASES + ["reconstruct", "link", "run"]
UNMEASURED = set()


def gen_functions(n):
    """Ordinary code: functions with locals, loops, calls and expressions."""
    out = ["struct point { int x, y; double w; };",
           "static int table[16] = {1, 2, 3, 4};"]
    for i in range(n):
        out.append(f"""
static int f{i}(struct point *p, int k) {{
  int s = 0;
  for (int j = 0; j < k; j++) {{
    s += p->x * j + (p->y << 2) - table[j & 15];
    if (s > 1000) s = s % 97; else s ^= j;
  }}
  switch (k) {{ case 1: s++; break; case 2: s--; break; default: s *= 3; }}
  p->w = p->w * 0.5 + (double)s / 3.0;
  return s{f" + f{i-1}(p, k - 1)" if i else ""};
}}""")
    return "\n".join(out) + "\n"


def gen_typedef_shadowing(n):
    """Deep typedef shadowing: nested blocks, n deep, that alternately
    declare T as a typedef and as an object. The parser's nesting limit
    (1024 levels) bounds the depth, so each input repeats the nest in 64
    functions."""
    out = ["typedef int T;"]
    for k in range(64):
        out += [f"int f{k}(void) {{", "  int acc = 0;"]
        for i in range(n):
            if i % 2 == 0:
                out.append(f"  {{ typedef long T; T v{i} = {i}; acc += (int)v{i} + (int)sizeof(T);")
            else:
                out.append(f"  {{ int T = {i}; acc += T;")
        out.append("  " + "}" * n)
        out.append("  return acc;\n}")
    return "\n".join(out) + "\n"


def gen_sparse_init(n):
    """Large sparse initialisers: n designators spread over an array 64 times
    as long, plus a sparse array of structures."""
    out = ["struct s { int a; char b[6]; double c; };"]
    out.append(f"int big[{64 * n}] = {{")
    out.append(",\n".join(f"  [{64 * i + i % 64}] = {i + 1}" for i in range(n)))
    out.append("};")
    out.append(f"struct s recs[{16 * n}] = {{")
    out.append(",\n".join(f"  [{16 * i}] = {{ .c = {i}.5, .b = \"x{i % 10}\" }}"
                          for i in range(n)))
    out.append("};")
    return "\n".join(out) + "\n"


def gen_declarations(n):
    """Many file-scope declarations: typedefs, structures, enums, objects."""
    out = []
    for i in range(n):
        out.append(f"typedef struct r{i} {{ int a; unsigned b : 3; struct r{i} *next; }} r{i}_t;")
        out.append(f"enum e{i} {{ E{i}_A = {i}, E{i}_B, E{i}_C = E{i}_A * 2 }};")
        out.append(f"extern r{i}_t g{i}; r{i}_t g{i} = {{ {i}, 1, &g{i} }};")
    return "\n".join(out) + "\n"


def gen_switch(n):
    """One switch with n cases and a few GNU case ranges."""
    out = ["int f(int x) {", "  switch (x) {"]
    out += [f"  case {i}: return {i % 7};" for i in range(n)]
    out += [f"  case {n + 10 * k} ... {n + 10 * k + 5}: return {k};" for k in range(8)]
    out += ["  default: return -1;", "  }", "}"]
    return "\n".join(out) + "\n"


def gen_case_ranges(n):
    """One switch with n disjoint GNU case ranges, between single cases."""
    out = ["int f(int x) {", "  switch (x) {"]
    for i in range(n):
        out.append(f"  case {10 * i} ... {10 * i + 5}: return {i % 7};")
        out.append(f"  case {10 * i + 7}: return {i % 5};")
    out += ["  default: return -1;", "  }", "}"]
    return "\n".join(out) + "\n"


def gen_member_init(n):
    """A structure of n members, initialised with one value per member,
    statically and automatically."""
    members = " ".join(f"int m{i};" for i in range(n))
    values = ", ".join(str(i % 100) for i in range(n))
    return (f"struct big {{ {members} }};\nstruct big g = {{ {values} }};\n"
            f"int f(void) {{ struct big l = {{ {values} }}; return l.m0; }}\n")


def gen_jumps(n):
    """A function of n initialised objects, each followed by a forward goto
    to the next statement."""
    out = ["int f(void) {", "  int s = 0;"]
    for i in range(n):
        out.append(f"  int v{i} = {i}; goto L{i}; L{i}: s += v{i};")
    out += ["  return s;", "}"]
    return "\n".join(out) + "\n"


def gen_shared_types(n):
    """A chain of n unions, each with two members of the one before (so each
    is reached along 2^i paths, at a constant size), and const objects of
    them: qualifier queries visit each union once."""
    # No part is volatile, so a query must visit every union.
    out = ["union s0 { int v; float w; };"]
    for i in range(1, n):
        out.append(f"union s{i} {{ union s{i - 1} a, b; }};")
    out += [f"static const union s{n - 1 - k} c{k} = {{}};" for k in range(16)]
    return "\n".join(out) + "\n"


def gen_typedef_chain(n):
    """log2(n) typedefs, each naming a pointer to a function from the one
    before to the one before (so the last is exponentially larger as a tree
    than in memory), and n objects of the last: the JSON encoder interns
    each type, and the checker checks it, in time proportional to its size
    in memory (issue #19)."""
    d = max(1, int(math.log2(n)))
    out = ["typedef int T0;"]
    for i in range(1, d + 1):
        out.append(f"typedef T{i - 1} (*T{i})(T{i - 1});")
    out += [f"T{d} g{k};" for k in range(n)]
    return "\n".join(out) + "\n"


def gen_typedef_exprs(n):
    """log2(n) typedefs chained as in `typedef-chain`, n expression
    statements on objects of the last (assignments, comparisons,
    conditionals, calls, variadic and unprototyped calls, stores through a
    pointer, `sizeof`), and n/4 static initialisers of pointers to it: the
    elaborator's compatibility and composite types and the checker's type
    comparisons (of the default argument promotions and of static
    initialisers too) take time proportional to the type's size in memory,
    not as a tree (issue #19)."""
    d = max(1, int(math.log2(n)))
    t = f"T{d}"
    out = ["typedef int T0;"]
    for i in range(1, d + 1):
        out.append(f"typedef T{i - 1} (*T{i})(T{i - 1});")
    out += [f"{t} a, b; int c;", f"{t} h({t} x, {t} *y);", "int vf(int, ...);", "int uf();"]
    out += [f"{t} *gp{i} = &a;" for i in range(n // 4)]
    out += ["void f(void) {", f"  {t} *p = &a;"]
    stmts = ["a = b;", "c = a == b;", "a = c ? a : b;", "*p = b;", "a = h(a, p);",
             f"c = sizeof a + _Alignof({t});", "vf(0, a);", "uf(a);"]
    out += ["  " + stmts[i % len(stmts)] for i in range(n)]
    out.append("}")
    return "\n".join(out) + "\n"


def gen_late_definition(n):
    """A function declared, then n objects, then the function defined:
    the identifiers' scopes were found from their offsets taken by
    declaration (`Frontend.scopeTable`, before typing gave them, #305),
    the objects' a sorted run and the function's after it, smaller.
    `Array.qsort` took time quadratic in n to sort that (issue #309: 0.08,
    0.2 and 0.6 s elaborating at 16000, 32000 and 64000)."""
    out = ["int f(void);"] + [f"int g{i};" for i in range(n)] + ["int f(void) { return 0; }"]
    return "\n".join(out) + "\n"


def gen_pointer_conditions(n):
    """Static initialisers of each kind (an integer, a `_Bool` and a
    pointer object, and an integer computed from an address) whose
    pointer-valued conditionals nest n deep in their conditions
    (`((&g ? &g : 0) ? &g : 0) != 0`), 48 of each (16 until perf-baselines
    run 50503609767: then its elaboration took 30 ms at 250 on an AMD EPYC
    9R14 host, too short to measure at three sizes, and the parser's
    nesting limit keeps n at 1000 or less). The folder evaluates
    each step of a pointer constant once (`Elab.ptrEval`); evaluating its
    value and the validity of its arithmetic in separate passes, each
    evaluating the conditions again, took time exponential in n (more than
    5 s for n = 24, the review of #332 to #334)."""
    e = "&g"
    for _ in range(n):
        e = f"({e} ? &g : 0)"
    out = ["int g;"]
    for k in range(48):
        out += [f"int x{k} = {e} != 0;", f"_Bool b{k} = {e};", f"int *p{k} = {e};",
                f"int y{k} = (long){e} != 0;"]
    return "\n".join(out) + "\n"


def gen_composite_chains(n):
    """Pointers n deep to an enumerated type and to its compatible integer
    type, and conditionals between them: compatibility and the composite
    type are one walk down the two types, not one per level; and the JSON
    encoder interns each pointer type of the chains once, and finds the
    type of each expression without comparing the two chains (issue
    #81)."""
    stars = "*" * n
    out = ["enum E { X };", f"enum E {stars}p; unsigned {stars}q; int c;", "void f(void) {"]
    out += ["  p = c ? p : q;"] * 200
    out.append("}")
    return "\n".join(out) + "\n"


def gen_pointer_arrays(n):
    """n objects of distinct types that agree in their first levels
    (pointers to pointers to arrays of distinct lengths): the checker's
    cache of object types must not compare each with all the others."""
    return "\n".join(f"extern int (****g{i})[{i + 1}];" for i in range(n)) + "\n"


def gen_typedef_pointers(n):
    """n typedefs, each a pointer to the one before, and an object of each:
    the JSON encoder finds each type's pointee, met before, in the cache of
    types, and the elaborator and the checker find it among the types they
    know are not variably modified, or well formed (none of them walks down
    the n levels of each again)."""
    out = ["typedef int *T1;"] + [f"typedef T{i - 1} *T{i};" for i in range(2, n + 1)]
    out += [f"T{i} g{i};" for i in range(1, n + 1)]
    return "\n".join(out) + "\n"


def gen_reversed_typedef_pointers(n):
    """n typedefs, each a pointer to the next, the deepest named first (the
    order of the program's typedefs is by name), and an object of the
    first: the JSON encoder walks down the chain once, and finds each later
    typedef's type among the pointer types below the ones asked for
    (`EncState.spineCache`), with its length (`spineInfo`) through its memo
    by address (`infoOf`), without walking down it again (issue #259: 0.28,
    1.1 and 4.9 s at 1000, 2000 and 4000)."""
    out = [f"typedef int *Z{n - 1:06d};"]
    out += [f"typedef Z{i + 1:06d} *Z{i:06d};" for i in range(n - 2, -1, -1)]
    out.append("Z000000 g;")
    return "\n".join(out) + "\n"


def gen_typeof_derefs(n):
    """A typedef of a pointer type n deep, an object of it, and n objects
    each of the type of the one before dereferenced (`__typeof__(*x)`), each
    one level shallower: the types of the later objects are below the first
    one's, which the JSON encoder finds without walking down to them again
    (quadratic before the fix for issue #259: 0.6, 2.4 and 9.8 s at 1000,
    2000 and 4000)."""
    out = [f"typedef int {'*' * n}T;", "T x0;"]
    out += [f"__typeof__(*x{i - 1}) x{i};" for i in range(1, n)]
    return "\n".join(out) + "\n"


def gen_chain_ends(n):
    """Two pointer chains n deep that differ only in their innermost
    pointer's qualifier: the JSON encoder compares the second chain's levels
    with the first's of the same length (EncState.spineCache), and the
    comparison's memo keeps the difference of a sampled pair of levels
    (TypeMemo.memoEq), so the chains are walked down once, not once per
    level compared (quadratic in the Codex review of the fix for issue #259:
    40, 167 and 632 ms at 4000, 8000 and 16000)."""
    stars = "*" * (n - 1)
    return f"int *const {stars}a;\nint *{stars}b;\n"


def gen_wide_function_arrays(n):
    """A typedef F of a function type with n parameters and n objects of
    arrays of pointers to it of distinct lengths (`F *a0[1];`): a chain
    this short has no use for its `spineInfo`, whose end would hash F's
    parameters, so the JSON encoder does not compute it (`chainAtLeast`;
    quadratic in the Codex review of the fix for issue #259: 39, 117 and
    379 ms at 4000, 8000 and 16000)."""
    out = ["typedef void F(" + ", ".join(["int"] * n) + ");"]
    out += [f"F *a{i}[{i + 1}];" for i in range(n)]
    return "\n".join(out) + "\n"


def gen_compound_scalar_inits(n):
    """n structure definitions, then n scalar objects each initialised by a
    compound literal of its type, which GNU C takes as the braced list
    (`compoundAsList?`): whether the literal's type name declared anything
    is told in constant time, not by comparing the composite table (#344
    review: 105 ms against 1016 ms at 8000 with the comparison)."""
    out = [f"struct s{i} {{ int a; }};" for i in range(n)]
    out.append("int f(void) {")
    out.append("  int acc = 0;")
    for i in range(n):
        out.append(f"  int v{i} = (int){{ {i} }}; acc += v{i};")
    out.append("  return acc;")
    out.append("}")
    return "\n".join(out) + "\n"


def gen_nested_array_inits(n):
    """About n arrays of unknown size, in n / d functions each with a chain
    d deep (d the number of bits of n, so that both grow): each array's
    initialiser is a statement expression declaring the next, then a
    designator. Each list is typed once, against an unbounded array, and its
    length read from the result (`unboundedFor?`), not typed a second time
    to size it (#347 review: 99 ms at 13 levels against under 1 ms, doubling
    with each); it costs what arrays of fixed length do. (One function per
    chain: a function holding all n / d chains grows by 2.6 to 3 per
    doubling with fixed lengths too, a cost of large functions of statement
    expressions that this shape does not measure.)"""
    d = max(1, n.bit_length())
    def nest(k):
        if k == 0:
            return "1"
        return f"({{ int a{k}[] = {{ {nest(k - 1)}, [0] = 1 }}; a{k}[0]; }})"
    return "".join(f"int f{i}(void) {{ int a[] = {{ {nest(d - 1)}, [0] = 1 }}; return a[0]; }}\n"
                   for i in range(max(1, n // d)))


def gen_function_array_inits(n):
    """About n arrays in one function: n / 6 chains 6 deep, each array's
    initialiser a statement expression declaring the next, with a
    designator that overrides either the statement expression (whose
    objects are then dropped, `declareDropped`) or the element before it
    (whose objects the tree then holds, `ITree.held`). Typing an outermost
    list held the function's objects and names (`localCount`), and the
    objects the tree holds were collected into arrays as long as the
    function's objects (`TypedSource.Collected`), so that each list took
    time in the size of the function (#370: 2.6 to 3.5 per doubling,
    one chain per function grows linearly, `nested-array-inits`)."""
    def nest(k, j):
        if k == 0:
            return "1"
        x = nest(k - 1, j)
        if (j + k) % 2:
            return f"({{ int a{k}[1] = {{ {x}, [0] = 1 }}; a{k}[0]; }})"
        return f"({{ int a{k}[1] = {{ 1, [0] = {x} }}; a{k}[0]; }})"
    out = ["int f(void) {", "  int acc = 0;"]
    out += [f"  {{ int a[1] = {{ {nest(6, j)} }}; acc += a[0]; }}" for j in range(max(1, n // 6))]
    out += ["  return acc;", "}"]
    return "\n".join(out) + "\n"


def gen_discarded_operands(n):
    """One function with n operands that are typed but not evaluated, each
    a statement expression declaring an object: an automatic one under
    `__builtin_constant_p`, a static one under `sizeof`, and a static one
    under `__builtin_constant_p`, which is moved to the source-only
    storage (`State.discarding`). The declarations each operand drops were
    collected into arrays as long as the function's objects and scopes
    (`TypedSource.Collected`), and the state's tables of written parts and
    source-only objects were held while the operand was typed
    (`keptCounts`), and so copied (#454: 0.9, 3.1 and 11.6 G elaborate
    instructions at 4000, 8000 and 16000 operands of the first kind)."""
    kinds = ["  x += __builtin_constant_p(({{ int s = {i}; s; }}));",
             "  x += sizeof(({{ static int s = {i}; s; }}));",
             "  x += __builtin_constant_p(({{ static int s = {i}; s; }}));"]
    out = ["int f(void) {", "  int x = 0;"]
    out += [kinds[i % 3].format(i=i) for i in range(n)]
    out += ["  return x;", "}"]
    return "\n".join(out) + "\n"


def gen_deep_typedef(n):
    """One typedef of a pointer type n deep, and n objects of it: the JSON
    encoder, the elaborator and the checker find the type of each in a
    bounded number of steps (they do not hash, compare or walk the n levels
    of each)."""
    return f"typedef int {'*' * n}T;\n" + "".join(f"T g{i};\n" for i in range(n))


def gen_function_typedefs(n):
    """log2(n) - 4 typedefs of function types, each taking and returning a
    pointer to the one before (so the last is exponentially larger as a
    tree than in memory), and n prototypes with four parameters of the
    last, adjusted to pointers: the elaborator records each typedef, and
    the summary looks each parameter up among the adjusted typedef names
    (`adjustedNames`), comparing the pointee by its address and not
    hashing it (the full hash took time proportional to the tree, issue
    #234)."""
    d = max(1, int(math.log2(n)) - 4)
    out = ["typedef int T0;"]
    for i in range(1, d + 1):
        out += [f"typedef T{i - 1} F{i}(T{i - 1});", f"typedef F{i} *T{i};"]
    ps = ", ".join(f"F{d} p{j}" for j in range(4))
    out += [f"void f{k}({ps});" for k in range(n)]
    return "\n".join(out) + "\n"


def gen_sibling_typedefs(n):
    """n functions, each declaring the typedef A of an array type whose
    bound five levels down is its own: the elaborator records each A's
    element type among the adjusted typedef names (`adjustedNames`) in
    constant time, without comparing it with those of the other blocks
    (a hash of the first three levels sent them all to one bucket, which
    each insertion scanned, the review of issue #234)."""
    return "".join(f"void f{k}(void) {{ typedef int A[1][1][1][1][{k + 1}]; A a; (void)a; }}\n"
                   for k in range(n))


def gen_array_typedefs(n):
    """A chain of n typedefs of array types, each an array of the one
    before, and an object of the last: the elaborator's layout of each
    (`typeLayout`) and its check of `restrict` (`checkRestrict`) must not
    walk the chain at each typedef (quadratic in n: 8.4 s at 8000, issue
    #239)."""
    out = ["typedef int A0[1];"] + [f"typedef A{i - 1} A{i}[1];" for i in range(1, n + 1)]
    out.append(f"A{n} x;")
    return "\n".join(out) + "\n"


def gen_qualified_array_typedefs(n):
    """A chain of n typedefs of array types, each an array of the one
    before qualified (`typedef const A0 A1[1];`), and an object of the last:
    the qualifier, which applies to the element type below the arrays, is
    already there, so the elaborator keeps the type as it is
    (`qualifyShared`) rather than copying the chain at each typedef, and
    the program's types stay linear in n (quadratic before the fix for
    issue #260: 0.17, 0.64 and 2.5 s to elaborate at 1000, 2000 and 4000,
    as long to check, and 1.4 GB at 4000)."""
    out = ["typedef int A0[1];"] + [f"typedef const A{i - 1} A{i}[1];" for i in range(1, n + 1)]
    out.append(f"A{n} x;")
    return "\n".join(out) + "\n"


def gen_wide_prototypes(n):
    """One typedef F of a function type with n parameters, and n/16
    prototypes that each take 64 parameters of type F (adjusted to pointers
    to it): the checker must decide F's type once, not once per prototype
    (each from a memo of its own), and the JSON encoder must not compare
    F's parameters, nor count them, each time it looks up a prototype's
    parameter type (quadratic in n, issue #245)."""
    out = ["typedef void F(" + ", ".join(["int"] * n) + ");"]
    ps = ", ".join(f"F f{j}" for j in range(64))
    out += [f"void g{k}({ps});" for k in range(n // 16)]
    return "\n".join(out) + "\n"


def gen_typeof_arities(n):
    """12 objects of pointers to function types with n/8 to n/8 + 11
    parameters, all of type int, and n objects declared with
    `__typeof__` of them in turn: the JSON encoder's cache of types must
    tell the 12 types apart by their number of parameters (otherwise they
    share one entry, which keeps at most 8 types, and each lookup compares
    long parameter lists: quadratic in n), and must count each list once,
    not at each lookup (the review of the fix for issue #245)."""
    w = n // 8
    out = [f"void (*c{a})(" + ", ".join(["int"] * (w + a)) + ");" for a in range(12)]
    out += [f"__typeof__(c{k % 12}) x{k};" for k in range(n)]
    return "\n".join(out) + "\n"


def block_chain(d):
    """The lines of a block-scope chain of d typedefs, each a pointer to a
    function taking and returning the one before (`typedef-chain`)."""
    return ["  typedef int T0;"] + [f"  typedef T{i - 1} (*T{i})(T{i - 1});" for i in range(1, d + 1)]


def gen_block_chains(n):
    """n functions, each building the same chain of 24 typedefs of function
    pointer types (`block_chain`) and declaring an object of the last: the
    types of different blocks are equal but built separately, so the
    elaborator's memo of the types it has decided variably modified or not
    must not compare them structurally (exponential in the depth of the
    chain: the review of PR #93), nor the JSON encoder's type table compare
    the pairs of their nodes more than once each (issue #98)."""
    out = []
    for k in range(n):
        out += [f"void f{k}(void) {{", *block_chain(24), "  T24 x; (void)x;", "}"]
    return "\n".join(out) + "\n"


def gen_pointer_function_chain(n):
    """A chain of n typedefs, each a pointer to a function taking and
    returning the one before (`typedef-chain`, but n deep, so that the k-th
    is about 2^k nodes as a tree), and an object of each: --emit=c and
    --emit=decls print each type of more than `TypeNames.limit` nodes by a
    generated name, defined once from the names of its components, so their
    output and time are linear in n (issue #258: printed in full, exponential
    from about 30)."""
    out = ["typedef int T0;"] + [f"typedef T{i - 1} (*T{i})(T{i - 1});" for i in range(1, n + 1)]
    out += [f"T{i} g{i};" for i in range(1, n + 1)]
    return "\n".join(out) + "\n"


def gen_separate_chains(n):
    """Two chains of n typedefs declared separately, each a pointer to a
    function taking and returning the one before (`pointer-function-chain`,
    twice: T and U, equal types sharing no node), from `TI *` and `UI *`
    (both `int *`, spelt differently), two function pointer types with n
    parameters of the chains' last types, the redeclarations of an object
    and of two functions with the two, and 64 functions each comparing them
    in a cast, assignments, a call, a conditional, an equality and two
    generic selections: the elaborator's compatibility and composite types,
    the checker's compatibility and type identity compare each pair of
    nodes once (issue #329: exponential in n, 2.7 s to elaborate and 5.4 s
    to check one cast at 27). The composite of `TI *` and `UI *` is the
    first's node, so that the composite of the chains shares it at every
    level and the checker's memos find it (on efdc753, a new node there
    made checking one conditional 263 ms at 22 deep), and each comparison of
    the wide types threads one memo through its parameters (on efdc753, one
    per parameter: one generic selection took 17 and 283 ms to elaborate at
    250 and 1000)."""
    out = ["typedef int TI;", "typedef int UI;"]
    for c in "TU":
        out += [f"typedef {c}I *{c}0;"] + [f"typedef {c}{i - 1} (*{c}{i})({c}{i - 1});" for i in range(1, n + 1)]
    m = n - 1
    ps = {c: ", ".join([f"{c}{n}"] * n) for c in "TU"}
    out += [f"typedef void (*TW)({ps['T']});", f"typedef void (*UW)({ps['U']});",
            f"void w({ps['T']});", f"void w({ps['U']});",
            f"static T{m} g(T{m} x) {{ (void)x; return 0; }}",
            f"extern T{n} v;", f"extern U{n} v;", f"T{n} v;",
            f"T{n} f(T{n});", f"U{n} f(U{n});", f"T{n} f(T{n} x) {{ return x; }}"]
    for k in range(64):
        out += [f"int h{k}(int c) {{",
                f"  T{n} pt = g; U{n} pu = (U{n})g; T{m} a = 0; TW tw = w;",
                "  pu = pt; pt = pu; pu(a); (c ? pt : pu)(a);",
                "  if (pt != pu || !_Generic(tw, UW: 1, default: 0)) return 1;",
                f"  return _Generic(pt, U{n}: 1, default: 0);", "}"]
    return "\n".join(out) + "\n"


def gen_block_statics(n):
    """n functions, each building the chain of `block-chains` and declaring
    static objects of pointers to its last type: the checker's memos of the
    types of the objects (which include the lifted static ones) must not
    compare the types of different blocks structurally either (the review
    of PR #93)."""
    out = []
    for k in range(n):
        out += [f"void f{k}(void) {{", *block_chain(24),
                "  static T24 *a; static T24 **b; (void)a; (void)b;", "}"]
    return "\n".join(out) + "\n"


def gen_block_deep_chains(n):
    """32 functions, each building the chain of `block_chain` n deep (the
    depth grows, not the number of blocks): the JSON encoder compares each
    block's last type with the one before it, equal but built separately,
    which must take time linear in the depth (exponential when each pair of
    nodes is compared once per path to it, issue #98)."""
    out = []
    for k in range(32):
        out += [f"void f{k}(void) {{", *block_chain(n), f"  T{n} x; (void)x;", "}"]
    return "\n".join(out) + "\n"


def gen_block_pointer_locals(n):
    """A typedef of a pointer type n deep and a function with n automatic
    objects of it: lowering tells the declarations of variably modified
    objects from typing's classification (`LocalDecl.vmScope`), without
    walking down the n levels of each object's type (quadratic when it did,
    the review of milestone 18: 56 ms to 1.6 s elaborating at 16000)."""
    out = [f"typedef int {'*' * n}T;", "void f(void) {"]
    out += [f"  T x{i};" for i in range(n)]
    out.append("}")
    return "\n".join(out) + "\n"


def gen_block_wide_params(n):
    """Two functions, each declaring a typedef of a pointer to a function
    with n parameters, each a pointer to a distinct function type: the JSON
    encoder's comparison of the two (equal, built separately) must pass its
    memo on linearly (quadratic when each insertion copies it, the review
    of PR #137)."""
    ps = ", ".join(f"int (*)(char (*)[{i + 1}])" for i in range(n))
    out = []
    for k in range(2):
        out += [f"void f{k}(void) {{", f"  typedef void (*W)({ps});", "  W x; (void)x;", "}"]
    return "\n".join(out) + "\n"


def gen_block_shared_chain(n):
    """Two functions, each declaring a typedef P of a pointer type n deep and
    a typedef of a pointer to a function with n/256 parameters of type P:
    the JSON encoder's comparison of the two function types (equal, built
    separately) must walk P's chain once, not once per parameter
    (quadratic, the review of PR #137). The parameters are n/256 and not n,
    as the checker took time proportional to their number times the depth
    (issue #151, now block-chain-params)."""
    ps = ", ".join(["P"] * max(1, n // 256))
    out = []
    for k in range(2):
        out += [f"void f{k}(void) {{", f"  typedef int {'*' * n}P;", f"  typedef void (*F)({ps});",
                "  F x; (void)x;", "}"]
    return "\n".join(out) + "\n"


def gen_block_chain_params(n):
    """32 functions, each declaring a typedef P of a pointer type n/32 deep,
    a typedef F of a pointer to a function with n/32 parameters of type P,
    and an object of type F: the checker must decide P's chain once, not
    once per parameter (quadratic in the parameters times P's depth, for
    the object and for each expression of its type, issue #151)."""
    d = n // 32
    ps = ", ".join(["P"] * d)
    out = []
    for k in range(32):
        out += [f"void f{k}(void) {{", f"  typedef int {'*' * d}P;", f"  typedef void (*F)({ps});",
                "  F x; (void)x;", "}"]
    return "\n".join(out) + "\n"


def gen_def_chain_params(n):
    """32 function definitions, each with n/32 parameters of a typedef P of
    a pointer type n/32 deep (its own), half of them prototyped and half
    K&R: the elaborator must decide P's chain once, not once per parameter
    (quadratic in the parameters times P's depth, issue #206: whether the
    parameter is variably modified, has a `[*]` and which bounds it has,
    and the summary's variably modified parameters; a K&R declaration list
    also looked each name up in the identifier list)."""
    d = n // 32
    out = []
    for k in range(32):
        names = [f"p{i}" for i in range(d)]
        out.append(f"typedef int {'*' * d}P{k};")
        if k % 2 == 0:
            out.append(f"void f{k}(" + ", ".join(f"P{k} {x}" for x in names) + ") {}")
        else:
            out.append(f"void f{k}(" + ", ".join(names) + f") P{k} " + ", ".join(names) + "; {}")
    return "\n".join(out) + "\n"


def gen_typeof_params(n):
    """32 definitions, each with n/32 pairs of parameters, `__typeof__
    (p[m()]) qI` (an evaluated operand whose type the parameter's, `int
    *`, does not contain) and `int (*rI)[n]`, printed with --emit=c: the
    search for the declarator that prints each operand (#207) must not
    scan every parameter and bound for each (cubic, the review of #207),
    and a declarator must not share the map of the parameters' dimensions,
    which each later insertion then copied (quadratic)."""
    k = n // 32
    out = ["int m(void);"]
    for j in range(32):
        ps = ["int n", "int (*p)[n]"]
        for i in range(k):
            ps += [f"__typeof__(p[m()]) q{i}", f"int (*r{i})[n]"]
        out.append(f"void f{j}(" + ", ".join(ps) + ") {}")
    return "\n".join(out) + "\n"


def gen_knr_params(n):
    """32 K&R definitions, each with n/32 `int` parameters, printed with
    --emit=c: the prototype printed for each must decide once whether the
    definition is printed in K&R form, not once per parameter (quadratic,
    the review of #216)."""
    k = n // 32
    out = []
    for j in range(32):
        names = [f"a{i}" for i in range(k)]
        out.append(f"int f{j}(" + ", ".join(names) + ") int " + ", ".join(names) + "; { return a0; }")
    return "\n".join(out) + "\n"


def gen_knr_wide(n):
    """4 K&R definitions, each with n/4 `int` parameters, typed only
    (--no-check: the checker's work on them is emit-c-knr-params's;
    issue #593). The elaborator's work is linear in n, but once a
    definition has tens of thousands of parameters, each pass over all of
    them misses in the caches at each parameter, and so does each table
    of their names, at each lookup and each time it is rehashed as it
    grows: the elaborator must not take more such passes, or build more
    such tables, than it needs (before the fix, about twice as many, 1.6
    to 1.8 times as slow)."""
    k = n // 4
    out = []
    for j in range(4):
        names = [f"a{i}" for i in range(k)]
        out.append(f"int f{j}(" + ", ".join(names) + ") int " + ", ".join(names) + "; { return a0; }")
    return "\n".join(out) + "\n"


def gen_global_refs(n):
    """An object of a pointer type n/64 deep at file scope, and a function
    that refers to it n times: the checker must find its type in the memo
    of the program's types, not walk it, nor build a memo of it, at each
    reference (quadratic, the review of the fix for issue #151)."""
    return (f"int {'*' * (n // 64)}g;\nvoid f(void) {{\n" + "  (void)g;\n" * n + "}\n")


def gen_block_vla_sizeof(n):
    """32 functions without parameters, each declaring n/32 typedefs of
    variable length arrays and taking sizeof the first n/32 times: the
    checker must not scan the body for the bounds that the entry sets,
    which only a parameter with a variable outermost bound looks up
    (quadratic in the typedefs, the review of the fix for issue #151)."""
    k = n // 32
    out = ["extern int m;"]
    for j in range(32):
        out.append(f"void f{j}(void) {{")
        out += [f"  typedef int T{i}[m];" for i in range(k)]
        out += ["  (void)sizeof(T0);"] * k
        out.append("}")
    return "\n".join(out) + "\n"


def gen_shared_tails(n):
    """Two functions, each declaring a typedef P of a pointer type n deep, a
    typedef A of _Atomic(P), an object of type A (the first function's) and
    n objects of types A (**)[j] for distinct j: the JSON encoder compares
    each object's type in the second function with the one of the same j
    in the first (equal, built separately), and must find the pair of P's
    chains, met before from another root, within a few levels, not walk
    them again for each object (quadratic when the memo records no pair of
    a chain above a function type, the review of PR #199). The checker
    took time proportional to the number of objects times P's depth here
    too (issue #151): hence the sizes."""
    stars = "*" * n
    out = []
    for k in range(2):
        out += [f"void f{k}(void) {{", f"  typedef int {stars}P;", "  typedef _Atomic(P) A;"]
        if k == 0:
            out.append("  A a; (void)a;")
        out += [f"  A (**x{j})[{j + 1}]; (void)x{j};" for j in range(n)]
        out.append("}")
    return "\n".join(out) + "\n"


def gen_callback_globals(n):
    """Eight objects of pointers to distinct unary function types, then n
    objects of pointers to functions taking one type n deep, each object's
    function type built separately: the checker's memo of the types of the
    objects must find the deep parameter type decided once, however many
    types agree with the objects' in their first levels (the review of PR
    #93)."""
    out = [f"struct s{i};" for i in range(8)] + [f"void (*u{i})(struct s{i} *);" for i in range(8)]
    out.append(f"typedef int {'*' * n}P;")
    out += [f"void (*o{i})(P);" for i in range(n)]
    return "\n".join(out) + "\n"


def gen_array_lengths(n):
    """n arrays of distinct pointer types, each of length 16 times its
    element type's index in the JSON type table (4 + 3i, after the three
    types every program has): the type table's hash map must not let the
    two fields of its keys cancel out (which put all of these in one
    bucket)."""
    return "".join(f"extern struct s{i} *a{i}[{16 * (4 + 3 * i)}];\n" for i in range(n))


def gen_callback_params(n):
    """A prototype with n callback parameters, each taking a pointer to a
    distinct struct: the checker's memo of function types must not compare
    each with all the others. (Sized for its check phase, #546: at 500 to
    4000 it took 3 ms at most, and nothing was over MIN_MS at three sizes.)"""
    out = [f"struct s{i} {{ int v; }};" for i in range(n)]
    params = ", ".join(f"void (*cb{i})(struct s{i} *)" for i in range(n))
    out.append(f"void f({params});")
    return "\n".join(out) + "\n"


def gen_callback_bounds(n):
    """A definition with n callback parameters, each taking an array of
    the first parameter's length (`void (*p)(int[n])`): the parameters in
    scope at each callback's bound are listed once, in the record of the
    definition's parameters (`TypedSource.WrittenPart.prototypeParams`),
    not at each bound, which took time and space quadratic in n (#546: 0.6
    and 2.4 s elaborating at 4000 and 8000)."""
    params = ", ".join(f"void (*p{i})(int[n])" for i in range(n))
    return f"void f(int n, {params}) {{}}\n"


def gen_pointer_cond_inits(n):
    """n objects, each initialised by a pointer conditional on an address
    (`int *q = &g ? &g : 0;`): the checker asks whether the address may be
    null of the set of undefined weak symbols built once for the program,
    not of the program's objects and functions for each initialiser, which
    took time quadratic in n (#553: 0.85 and 3.3 s checking at 20000 and
    40000)."""
    return "int g;\n" + "".join(f"int *q{i} = &g ? &g : 0;\n" for i in range(n))


def gen_const_chain(n):
    """A chain of n unions, each containing the one before by value, with
    a const member at the leaf and an object of the outermost: the
    composites with a const part are found in one pass."""
    out = ["union u0 { const int v; float w; };"]
    for i in range(1, n):
        out.append(f"union u{i} {{ union u{i - 1} a; int b; }};")
    out.append(f"union u{n - 1} g;")
    return "\n".join(out) + "\n"


def gen_arith_chains(n):
    """Static initialisers that are long left-associated chains of integer
    operators (the parser's nesting limit, 1024, bounds the length); one
    chain has floating comparisons as operands."""
    out = []
    for k in range(128):
        terms = " + ".join("(1.5 < 2.0)" if k == 0 and i % 3 == 0 else str(i % 9) for i in range(n))
        out.append(f"int chain{k} = {terms};")
    return "\n".join(out) + "\n"


def gen_float_chains(n):
    """Static initialisers that are long chains of floating operators,
    complex ones and pointer conditionals on floating conditions: folding
    them, which records the first free floating operation
    (`GlobalInit.freeFloat`), visits each operation once."""
    out = ["static int a, b;"]
    for k in range(32):
        terms = " + ".join(f"{i % 9}.5 * 0.25" for i in range(n))
        out.append(f"double fchain{k} = {terms};")
        out.append(f"double _Complex cchain{k} = __builtin_complex(1.0, 2.0) * ({terms});")
        out.append(f"int *pchain{k} = ({terms} > 1.0) ? &a : &b;")
    return "\n".join(out) + "\n"


def gen_strings(n):
    """Long string literals: a pointer to one and an array initialised by
    one, each 8n bytes."""
    lit = "abcdefgh" * n
    return f'const char *s = "{lit}";\nchar a[] = "{lit}";\n'


def gen_expressions(n):
    """Deep and long expressions: n statements, each a parenthesised
    expression 64 deep."""
    out = ["int f(int a, int b) {", "  int r = 0;"]
    for i in range(n):
        out.append("  r += " + "(" * 64 + f"a * {i} + b" + ")" * 64 + ";")
    out += ["  return r;", "}"]
    return "\n".join(out) + "\n"


def gen_nested_builtins(n):
    """n statements, each a call of `__builtin_expect` 32 deep in its first
    argument, and one of `__builtin_strchr` 32 deep in its first: the typed
    source tree stores each argument once (an argument stored again in the
    builtin's value doubled the work at each level)."""
    out = ["char *f(long a, char *s) {", "  long r = 0;"]
    for i in range(n):
        e = f"a + {i}"
        p = "s"
        for _ in range(32):
            e = f"__builtin_expect({e}, 1)"
            p = f"__builtin_strchr({p}, {i % 100})"
        out.append(f"  r += {e}; s = {p};")
    out += ["  return s + r;", "}"]
    return "\n".join(out) + "\n"


def gen_split_range(n):
    """An automatic array of n elements initialised by a GNU range with a
    value of n/4 arguments that has a side effect, split into n/2 pieces by the
    designators of every other element after it: the value is stored once
    (at its first piece), not once per piece."""
    value = "g(" + ", ".join(f"a[{i % 7}]" for i in range(n // 4)) + ")"
    over = ", ".join(f"[{i}] = {i}" for i in range(1, n, 2))
    return (f"int g(int, ...);\nint f(int *a) {{ int b[{n}] = {{ [0 ... {n - 1}] = {value}, {over} }}; "
            f"return b[0] + b[{n - 2}]; }}\n")


def gen_constant_p_splits(n):
    """n small functions, each with one initialiser under
    `__builtin_constant_p` (`discarded`) that splits the read of a compound
    literal with a volatile part (`splitAlong`) by a later designator: the
    sets an initialiser keeps (`State.initMultiReads`) are its own, not the
    translation unit's, which a state held across the operand copied at each
    insertion (#380, Codex's review: 24.8 to 29.2 G instructions at 16000).
    A declaration in the operand of `__builtin_constant_p` cost time in the
    size of the translation unit (#397; elaborate instructions 2.46, 2.74,
    3.09 per doubling from 4000 to 32000 on main at a555bb92), until #411
    (2.72 to 2.00 per doubling); measured only when named (OPT_IN) until
    then."""
    out = ["struct S { volatile int a, b; };", "struct O { struct S s; int c; };"]
    out += [f"int f{i}(int v) {{ return __builtin_constant_p(({{ struct O o = "
            f"{{ .s = (struct S){{ v, {i} }}, .s.a = 3 }}; o.c; }})); }}" for i in range(n)]
    return "\n".join(out) + "\n"


def gen_overridden_compound(n):
    """An automatic array of n elements, each initialised first by a read
    from a compound literal of 32 x 32 elements written with two GNU ranges,
    then again: an overridden initialiser is not lowered, so the literals'
    1024 stores each are not made."""
    lit = "((int[32][32]){ [0 ... 31] = { [0 ... 31] = 1 } })[1][2]"
    items = ", ".join(f"[{i}] = {lit}, [{i}] = {i}" for i in range(n))
    return f"int f(void) {{ int b[{n}] = {{ {items} }}; return b[0]; }}\n"


def gen_macro_chain(n):
    """A chain of n object-like macros, each expanding to the next name, so
    that the replacement contexts are n deep when the last is replaced."""
    out = [f"#define M{i} M{i + 1}" for i in range(n)]
    out += [f"#define M{n} 1", "int x = M0;"]
    return "\n".join(out) + "\n"


def gen_macro_argument(n):
    """One macro invocation whose argument holds n macro invocations, each
    giving a token (an empty statement) with its own expansion record."""
    out = ["#define ID(x) x", "#define A ;", "void f(void) { ID(" + " A" * n + ") }"]
    return "\n".join(out) + "\n"

def gen_reconstruct_directives(n):
    """n null directives, then one declaration: the reconstruction test's
    index of where directives start (each file's, built once)."""
    return "#\n" * n + "int x;\n"

def gen_reconstruct_declarations(n):
    """n declarations of distinct names: the reconstruction test re-parses
    each one, with the names bound before it (read, not copied)."""
    return "".join(f"int v{i};\n" for i in range(n))

def gen_reconstruct_attributes(n):
    """One attribute specifier of n attributes: the reconstruction test
    checks the specifier once, and finds it for each attribute."""
    return "int __attribute__((" + ",".join(["unused"] * n) + ")) a;\n"

def gen_flat_struct(n):
    """A structure of n members (ordinary and bit-fields), printed with
    --emit=c: the layout attributes and the static assertions."""
    members = " ".join(f"int m{i};" if i % 3 else f"unsigned b{i} : 3;" for i in range(n))
    return f"struct big {{ {members} }};\nstruct big g;\n"


def gen_fenv_constants(n):
    """n definitions in the scope of `#pragma STDC FENV_ACCESS ON`, each
    dividing by a distinct constant, printed with --emit=c: each constant
    is a file-scope `static const volatile` object the output creates
    (`fenvConst?`), whose name must not be searched for from the first,
    and whose array must not be copied at each definition (issue #202)."""
    out = ["#pragma STDC FENV_ACCESS ON"]
    out += [f"double f{i}(double x) {{ return x / {i}.5; }}" for i in range(n)]
    return "\n".join(out) + "\n"


def gen_nested_subscripts(n):
    """512 functions, each returning n subscripts as the sum of two chains
    of n/2 nested subscripts `a[a[...a[x]...]]`: each subscript's lvalue
    conversion asks whether its operand is a named constant, which must
    look at the operand's root only, not lower the whole operand again
    (`Elab.namedConstantT`; the milestone 18 review). (With 40 functions
    of one chain n deep, the elaboration took 1.7 to 11.6 ms and the JSON
    encoding 6.6 to 50.5 ms at 60 to 480 on an Intel Xeon 6973P-C CI
    runner: neither was measured at two sizes. With 512 such functions,
    until perf-baselines run 51273216484, the elaboration took 20.8, 38.0,
    71.5 and 143.7 ms there, measured at two sizes only.) Two chains, not
    one twice as deep: past about 510 subscripts the parser refuses the
    expression, each subscript taking two of its 1024 levels of nesting.
    And n counts both, not the functions doubled: the largest size, 960,
    is not the 480 of the logs of one chain, so that `--from-logs` refuses
    their baselines (`merge_measured`)."""
    out = []
    for k in range(512):
        e = "x"
        for _ in range(n // 2):
            e = f"a[{e}]"
        out.append(f"int f{k}(int *a, int x) {{ return {e} + {e}; }}")
    return "\n".join(out) + "\n"


def gen_stmt_expr_vla_chain(n):
    """512 functions, each taking sizeof the array that a statement
    expression n deep returns a pointer to, which the innermost declares:
    its hidden bound is an object of the outermost scope, through every
    statement expression's (`TypedSource.Collected.keeps`, recorded once
    for each; finding it again from each enclosing scope was quadratic in
    the depth, the review of milestone 18 part 2b)."""
    out = []
    for k in range(512):
        e = "({ int (*p)[m] = 0; p; })"
        for _ in range(n):
            e = f"({{ {e}; }})"
        out.append(f"int f{k}(int m) {{ return sizeof *{e}; }}")
    return "\n".join(out) + "\n"


def gen_int_pointer_conditions(n):
    """n static initialisers, each a conditional 24 deep in the conditions
    of conditionals, each condition the conditional before converted from
    an integer to a pointer (`((int *)E ? (long)&g : 0)`, from `E =
    (long)&g`). Constant evaluation (`evalArith`) of each level fails at
    its arm, an address, after evaluating the condition, a pointer
    converted from the level below, which the sum of addresses
    (`addrSum`) then evaluates again; the parts of the integers converted
    to pointers are memoised (`Elab.IntPtrMemo`). Evaluating each again
    took time exponential in the depth: on main at c0927135, 2.8, 36 and
    563 ms for one initialiser 8, 12 and 16 deep on an AMD EPYC 9R14 host,
    and one that fails, `((int *)(long)X ? 1 : 0)` 16 deep from `X = 1`,
    37 s (#607). Now linear in the depth: a key of the memo is found by
    its address first (`withPtrEq`)."""
    e = "(long)&g"
    for _ in range(24):
        e = f"((int *){e} ? (long)&g : 0)"
    return "\n".join(["int g;"] + [f"long x{k} = {e};" for k in range(n)]) + "\n"


def gen_nested_folds(n):
    """Static initialisers in which a fold of GCC's identities (`x & 0`,
    `x * 0`, `x % 1`, `x | -1`) nests n deep, each in a sum of addresses
    (`((E & 0) + (long)&x + 1)`, from `E = (long)&x`), 16 of each. Each
    fold checks that the operand it drops is defined for every value
    (`Elab.anyVal`), through the sum of addresses (`addrSum`), which
    evaluates each node as an arithmetic constant (`evalArith`) before it
    takes it apart: each node evaluated again for each one above it, about
    n^3 to n^4 (#648: 1.5 s for one `& 0` initialiser 64 deep, 3.9 s for
    one `* 0` 128 deep). Each node's evaluations are memoised
    (`Elab.IntPtrMemo.nodes`). The parser's nesting limit keeps n at 250
    or less."""
    out = ["int x;"]
    for j, op in enumerate(["& 0", "* 0", "% 1", "| -1"]):
        e = "(long)&x"
        for _ in range(n):
            e = f"(({e} {op}) + (long)&x + 1)"
        out += [f"long q{j}_{k} = {e};" for k in range(16)]
    return "\n".join(out) + "\n"


def gen_fold_chains(n):
    """Static initialisers that are chains of n operations that GCC's
    identities fold (#638), 12 of each kind: differences and sums of an
    address (`(long)&x - (long)&x + (long)&x ...`, which `addrSum` folds,
    comparing the operands of each `-`), `^` of an address with itself,
    and a product by 0 of differences of unsigned objects, whose check
    that it is defined for every value (`Elab.anyVal`) walks the chain.
    `addrSum` evaluated every node as an arithmetic constant before taking
    it apart, quadratic (#648: 196 ms for one chain of 1000 differences of
    an address, 0.9 s for one of 1000 `^`). The parser's nesting limit
    keeps n at 1000 or less."""
    diff = " ".join(["(long)&x"] + [("- (long)&x" if i % 2 == 0 else "+ (long)&x") for i in range(n)])
    xor = " ".join(["(long)&x"] + ["^ (long)&x"] * n)
    objs = " ".join(["g"] + [("- h" if i % 2 == 0 else "- g") for i in range(n)])
    out = ["int x;", "unsigned g, h;"]
    for k in range(12):
        out += [f"long d{k} = {diff};", f"long e{k} = {xor};", f"unsigned u{k} = 0 * ({objs});"]
    return "\n".join(out) + "\n"


def gen_typeof_pointer_chain(n):
    """A chain of n objects, each a pointer to a function taking and
    returning the type of the one before (`__typeof__(f0) (*f1)(__typeof__(f0));`),
    without typedef names: the k-th type is about 2^k nodes as a tree. The
    summary prints each type of more than `TypeNames.limit` nodes by
    generated names (`Elab.summaryType`); printed in full, its output was
    exponential in n (142 MB at 22 links, #526)."""
    out = ["int (*f0)(int);"]
    out += [f"__typeof__(f{i - 1}) (*f{i})(__typeof__(f{i - 1}));" for i in range(1, n)]
    return "\n".join(out) + "\n"


def gen_atomic_compound_chains(n):
    """256 functions, each an atomic compound assignment n deep in the
    operand of another (`a += (a += (... 1))`), a quarter of each kind: a
    lock-free `_Atomic int` (a native read-modify-write), an `_Atomic long
    double`, which is not (a compare-exchange loop through `libatomic`),
    a static local one (which `resolveSymbols` renames) and an `_Atomic
    double` in the scope of `#pragma STDC FENV_ACCESS ON` (which `TFenv.mark`
    flags). The node holds its operands as written, and its lowering holds
    them again (`TypedSource.Reuse`): each pass that walked both, renaming
    the symbols, marking, renumbering, unfolding and the queries of names,
    took time and built trees doubling at each level (#658: 3.8 s for one
    assignment 24 deep). The parser's nesting limit keeps n under 512."""
    out = ["_Atomic int a;", "_Atomic long double ld;", "_Atomic double d;"]
    for k in range(256):
        v, pre = [("a", ""), ("ld", ""), ("s", "static _Atomic int s; "),
                  ("d", "\n#pragma STDC FENV_ACCESS ON\n")][k % 4]
        e = "1"
        for _ in range(n):
            e = f"{v} += ({e})"
        out.append(f"void f{k}(void) {{ {pre}{e}; }}")
    return "\n".join(out) + "\n"


def gen_linked_chains(n):
    """Two translation units, linked (`--run`): each with the chain of n
    typedefs of `pointer-function-chain` (the k-th about 2^k nodes as a
    tree), over a pointer to a function of an enumerated type returning a
    pointer to a structure, a structure with a member of the chain's last
    type, and a function of it, defined in one unit and declared in the
    other; the second unit has a structure and an enumeration of its own
    first, so that the link renumbers the other unit's. The link compares
    the units' structures (`Link.crossCompat`) and the types of the
    function's declarations (`Link.enumPairs`) through the chain, and
    renumbers the second unit's types (`Link.mapQT`), each node once: on
    d52be3b9, all three followed the tree, and two units with a chain 18
    deep took 1.5 s to link (issue #620)."""
    chain = ["enum E { E0 };", "struct B { int v; };", "typedef struct B *(*T0)(enum E);"]
    chain += [f"typedef T{i - 1} (*T{i})(T{i - 1});" for i in range(1, n + 1)]
    chain.append(f"struct S {{ T{n} m; struct S *next; }};")
    a = chain + ["struct S s;", f"T{n} f(T{n} x) {{ return x; }}",
                 "int main(void) { return s.m != 0 || f(0) != 0; }"]
    b = ["enum Y { Y0 };", "struct X { char c; };"] + chain + [
        "extern struct S s;", f"T{n} f(T{n});", "struct S *ps = &s;"]
    return ["\n".join(a) + "\n", "\n".join(b) + "\n"]


def gen_linked_struct_chains(n):
    """Two translation units, linked (`--run`): each with a chain of n
    typedefs of function types, the k-th taking the one before twice and
    returning a pointer to a structure of its own, under a structure with a
    member of the last, declared first, so that its comparison
    (`Link.crossCompat`) is the first to reach the n pairs of structures,
    each not yet known; a function of the chain's last type is defined in
    one unit and declared in the other, and the second unit has a
    structure of its own first, so that the link renumbers the other
    unit's. The pairs that the chain reaches below each level make a tree
    whose subtrees are the memo's, shared, which the check visits once
    each: on 0af23db2 each memoised level kept its own set of them,
    quadratic in time and memory (8000 deep: 2.7 s and 1.7 GB to link),
    and the memo of the pairs already settled copied its set at each
    comparison, quadratic in the structures (issue #636)."""
    chain = ["struct Top;", "struct S0 { int v; };", "typedef struct S0 *(*T0)(void);"]
    for i in range(1, n + 1):
        chain.append(f"struct S{i} {{ int v; }};")
        chain.append(f"typedef struct S{i} *(*T{i})(T{i - 1}, T{i - 1});")
    chain.append(f"struct Top {{ T{n} m; struct Top *next; }};")
    a = chain + ["struct Top top;", f"T{n} f(T{n} x) {{ return x; }}",
                 "int main(void) { return top.m != 0 || f(0) != 0; }"]
    b = ["struct X { char c; };"] + chain + [
        "extern struct Top top;", f"T{n} f(T{n});", "struct Top *pt = &top;"]
    return ["\n".join(a) + "\n", "\n".join(b) + "\n"]


def gen_linked_wide_members(n):
    """Two translation units, linked (`--run`): each with n structures, a
    typedef F of a pointer to a function of n parameters, a pointer to each
    structure, under a structure with n members of type F, declared first,
    so that its comparison (`Link.crossCompat`) is the first to reach the n
    pairs of structures, each not yet known; a structure U with n members of
    type G, a pointer to a function without a prototype in the first unit
    and F's type in the second (compatible, 6.7.6.3p15); and a function of n
    parameters of type F, defined in one unit and declared in the other
    (`Link.enumPairs`). The second unit has a structure of its own first, so
    that the link renumbers the other unit's (`Link.mapQT`). F's function
    type, whose components are flat (`FunType.isFlatParts`), is compared
    and renumbered once, through the walks' memos, and its tree of pairs is
    visited once: on 782beec5 each walk followed it again at each member
    and parameter, and the comparisons of G's two types, and of the linked
    table's (`Link.pruneLinkedCompatible`, of each member's copy of G's
    type without a prototype), checked F's parameters at each member,
    quadratic in n in time, and the renumbered copies quadratic in memory
    (4000: 15.8 s to link, and 11.4 GB; issue #639 and its Codex
    review)."""
    common = ["struct Top;", "struct U;"] + [f"struct A{i} {{ int v; }};" for i in range(n)]
    params = ", ".join(f"struct A{i} *" for i in range(n))
    common.append("typedef void (*F)(" + params + ");")
    common.append("struct Top { " + " ".join(f"F m{k};" for k in range(n)) + " struct Top *next; };")
    u = "struct U { " + " ".join(f"G u{k};" for k in range(n)) + " struct U *next; };"
    g = "void g(" + ", ".join(f"F p{k}" for k in range(n)) + ")"
    a = common + ["typedef void (*G)();", u, "struct Top top;", "struct U uu;", g + " { }",
                  "int main(void) { return top.m0 != 0 || uu.u0 != 0; }"]
    b = ["struct X { char c; };"] + common + ["typedef void (*G)(" + params + ");", u,
        "extern struct Top top;", "extern struct U uu;", g + ";", "struct Top *pt = &top;",
        "struct U *pu = &uu;"]
    return ["\n".join(a) + "\n", "\n".join(b) + "\n"]


def gen_linked_wide_structs(n):
    """Two translation units, linked (`--run`): each with n structures A0
    to A(n-1), a typedef F of a pointer to a function of n parameters, a
    pointer to each A, and n structures S0 to S(n-1), each with a member of
    type F, each the type of an object defined in one unit and declared in
    the other. The second unit has a structure of its own first, so that
    the link renumbers the other unit's. Each pair of S is a comparison of
    its own (`Link.crossCompat`, from `Link.linkTables`), which reaches F's
    pair of function types, wide and so through the memo (`linkDirect`):
    on 4a5b6cd2 each comparison started with a memo of its own and
    compared F's n parameters again, and visited its n pairs of A again,
    quadratic in n (2000 and 4000: 0.45 and 1.85 s to link; issue
    #645)."""
    common = [f"struct A{i} {{ int v; }};" for i in range(n)]
    common.append("typedef void (*F)(" + ", ".join(f"struct A{i} *" for i in range(n)) + ");")
    common += [f"struct S{k} {{ F m; int k; }};" for k in range(n)]
    a = common + [f"struct S{k} s{k};" for k in range(n)] + [
        "int main(void) { return s0.m != 0; }"]
    b = ["struct X { char c; };"] + common + [f"extern struct S{k} s{k};" for k in range(n)] + [
        f"struct S{k} *p{k} = &s{k};" for k in range(n)]
    return ["\n".join(a) + "\n", "\n".join(b) + "\n"]


# Shapes of several translation units, whose generators give the source of
# each (`gen_linked_chains`, `gen_linked_struct_chains`,
# `gen_linked_wide_members`, `gen_linked_wide_structs`), measured in the
# link phase only, with --run (EMIT): the elaboration of each unit is the
# single-unit shapes', and the interpreter's run is not for these shapes to
# measure.
LINKED = {"linked-chains", "linked-struct-chains", "linked-wide-members", "linked-wide-structs"}

# Shapes measured with an option other than the default emit, by name (or
# with the default emit only, without a [json] variant: block-chain-params,
# whose types block-shared-chain [json] tests the JSON encoder on,
# global-refs and block-vla-sizeof, which test the checker, and
# def-chain-params, sibling-typedefs, array-typedefs, late-definition and
# pointer-conditions, which test the elaborator, separate-chains, which
# tests the elaborator and the checker, and
# function-typedefs, which tests the elaborator and the summary;
# knr-wide-definitions and callback-bounds with `--no-check`, which test the
# elaborator only; int-pointer-conditions, nested-folds and fold-chains,
# which test the elaborator; and
# typeof-pointer-chain with `--no-check`, which tests the summary, its check
# growing by 2.5 to 2.8 per doubling from 8000 to 64000 on an AMD EPYC 9R14
# host for exactly twice the checker's instructions, the step of the
# caches; its JSON encoding is typeof-pointer-links [json]'s).
EMIT = {"emit-c-members": ["--emit=c"], "emit-c-functions": ["--emit=c"],
        "emit-c-fenv": ["--emit=c"], "block-chain-params": [], "global-refs": [],
        "block-vla-sizeof": [], "def-chain-params": [], "emit-c-typeof-params": ["--emit=c"],
        "emit-c-knr-params": ["--emit=c"], "reconstruct-directives": ["--emit=reconstruct"],
        "reconstruct-declarations": ["--emit=reconstruct"],
        "reconstruct-attributes": ["--emit=reconstruct"], "function-typedefs": [],
        "sibling-typedefs": [], "array-typedefs": [], "late-definition": [],
        "separate-chains": [], "pointer-conditions": [], "knr-wide-definitions": ["--no-check"],
        "function-array-inits": ["--no-check"], "discarded-operands": ["--no-check"],
        "callback-bounds": ["--no-check"], "int-pointer-conditions": [],
        "nested-folds": [], "fold-chains": [],
        "typeof-pointer-chain": ["--no-check"], "linked-chains": ["--run", "--no-check"],
        "linked-struct-chains": ["--run", "--no-check"],
        "linked-wide-members": ["--run", "--no-check"],
        "linked-wide-structs": ["--run", "--no-check"]}
# --emit=c and --emit=decls on chains of types exponentially larger as trees
# than in memory, and on long chains of pointers (issue #258: each type of
# more than 256 nodes is printed by a generated name), by the shape whose
# generator they use.
TYPE_NAME_SHAPES = {"pointer-function-chain": gen_pointer_function_chain, "block-chains": gen_block_chains,
                    "composite-chains": gen_composite_chains, "typedef-pointers": gen_typedef_pointers,
                    "deep-typedef": gen_deep_typedef}
for _shape in TYPE_NAME_SHAPES:
    EMIT[f"emit-c-{_shape}"] = ["--emit=c"]
    EMIT[f"decls-{_shape}"] = ["--emit=decls"]
# The phases of the shapes run with --emit=reconstruct.
RECONSTRUCT = {"reconstruct-directives", "reconstruct-declarations", "reconstruct-attributes"}

SHAPES = [
    # name, generator, sizes (doubling)
    # perf-baselines run 50488425876 (the first under decision 75; 4
    # models, 6 runners) moved these up by a size, for a phase too short
    # to measure at three sizes on the fastest runners, or one judged on a
    # single pair (or every pair) in the step of the caches; each with
    # exactly twice the instructions per doubling (`perf stat -e
    # instructions:u`, on an AMD EPYC 9R14 host, the checker's alone from a
    # run with --no-check subtracted): shared-types, late-definition, array-typedefs, wide-prototypes, typeof-arities,
    # block-chains (from 1000), block-pointer-locals, block-wide-params,
    # shared-tails, block-chain-params, global-refs, emit-c-typeof-params,
    # reconstruct-attributes, and the emit-c- and decls- shapes of
    # deep-typedef and pointer-function-chain (from 32000: its check grew
    # by 3.4, 2.9 and 2.5 per doubling from 16000 to 128000 on AMD EPYC
    # 9V45 runners, for 1.94 to 2.02 times the checker's instructions).
    # reconstruct-directives from 3000000: its reconstruct phase took 12 to
    # 78 ms from 500000 to 2000000. Their baselines come from the next
    # perf-baselines dispatch. (typedef-exprs keeps its sizes, its
    # elaborate phase judged on one pair on the fastest runners (2.51 once
    # on a 9V45): its elaborate baselines are held for ledger 72, and
    # resizing it would replace them.)
    # perf-baselines run 50503609767 then moved up: function-typedefs (to
    # 256000) and the emit-c- and decls- shapes of composite-chains (8000
    # to 32000), whose serialise phase was under MIN_MS at their first two
    # sizes on the fastest runners; array-typedefs (to 256000),
    # late-definition (16000 to 256000) and shared-types (4000 to 64000),
    # whose check (elaborate, for shared-types) the added size had made
    # long enough to measure at two sizes, in a knee (2.63 to 3.48 per
    # doubling on one or two runners; on a 9R14 host, 1.97 to 2.05 times
    # the checker's instructions per doubling, and 1.93 to 1.98 times the
    # whole run's for shared-types).
    ("functions", gen_functions, [1000, 2000, 4000, 8000]),
    ("typedef-shadowing", gen_typedef_shadowing, [60, 120, 240, 480]),
    ("sparse-init", gen_sparse_init, [4000, 8000, 16000, 32000]),
    # Up to 32000 the checker's time is bound by memory latency
    # while the program outgrows the caches (2.1 to 2.8 per doubling from
    # 4000 to 32000 on AMD Zen 4, 2.66 from 8000 to 16000 on one CI runner
    # type, for exactly twice the instructions). From 32000 to 64000 every
    # phase grows by 1.7 to 2.2 on a development host (peak 1.1 GB with
    # --emit=json at 64000; 3 to 10 s per run).
    # 16000 as a third size (decision 75): the check's 2.08 to 2.44 per
    # doubling from 32000 to 64000 on the CI runners of run 50428471795 is
    # the pair past the step, which the pair from 16000 to 32000 may be in.
    ("declarations", gen_declarations, [16000, 32000, 64000]),
    ("switch", gen_switch, [10000, 20000, 40000, 80000]),
    ("strings", gen_strings, [32768, 65536, 131072, 262144]),
    ("expressions", gen_expressions, [500, 1000, 2000, 4000]),
    ("nested-builtins", gen_nested_builtins, [500, 1000, 2000, 4000]),
    ("split-range", gen_split_range, [2000, 4000, 8000, 16000]),
    ("overridden-compound", gen_overridden_compound, [1000, 2000, 4000, 8000]),
    ("constant-p-splits", gen_constant_p_splits, [2000, 4000, 8000, 16000]),
    # nested-subscripts: 120 to 960 since perf-baselines run 51273216484
    # (60 to 480, each function one chain n deep; `gen_nested_subscripts`):
    # its elaboration took 20.8, 38.0, 71.5 and 143.7 ms at 60 to 480 on an
    # Intel Xeon 6973P-C runner (22.6 to 143.1 on a Xeon 6975P-C), so it
    # was measured at two sizes only. On a loaded AMD EPYC 9R14 host it
    # takes 55, 89, 175 and 324 ms now, its JSON encoding 164 to 1590 ms;
    # 1.3 GB and 3.2 s per run at 960 with --emit=json. Its CI baselines
    # come from the next perf-baselines dispatch; until then "default"
    # holds the 9R14's.
    ("nested-subscripts", gen_nested_subscripts, [120, 240, 480, 960]),
    ("stmt-expr-vla-chain", gen_stmt_expr_vla_chain, [60, 120, 240, 480]),
    ("case-ranges", gen_case_ranges, [5000, 10000, 20000, 40000]),
    ("member-init", gen_member_init, [4000, 8000, 16000, 32000]),
    ("jumps", gen_jumps, [2000, 4000, 8000, 16000]),
    ("shared-types", gen_shared_types, [4000, 8000, 16000, 32000, 64000]),
    ("const-chain", gen_const_chain, [2000, 4000, 8000, 16000]),
    ("arith-chains", gen_arith_chains, [96, 192, 384, 768]),
    ("float-chains", gen_float_chains, [96, 192, 384, 768]),
    ("macro-chain", gen_macro_chain, [48000, 96000, 192000, 384000]),
    ("macro-argument", gen_macro_argument, [25000, 50000, 100000, 200000]),
    ("emit-c-members", gen_flat_struct, [8000, 16000, 32000, 64000]),
    ("emit-c-functions", gen_functions, [1000, 2000, 4000, 8000]),
    ("emit-c-fenv", gen_fenv_constants, [8000, 16000, 32000]),
    ("typedef-chain", gen_typedef_chain, [1000, 2000, 4000, 8000]),
    ("typedef-exprs", gen_typedef_exprs, [4000, 8000, 16000, 32000]),
    # late-definition: 64000 to 512000 since perf-baselines run 50552023261
    # (16000 to 256000 before): on an Intel Xeon 6975P-C runner its check
    # was under MIN_MS at 64000 and grew by 2.56 from 128000 to 256000, its
    # one measured pair, for twice the instructions (912M, 1823M from 256000
    # to 512000 on an AMD EPYC 9R14 host, where the time grows by 2.49 then
    # 2.18): a knee. 1.5 GB and 9.5 s per run at 512000.
    ("late-definition", gen_late_definition, [64000, 128000, 256000, 512000]),
    # Three sizes: the parser refuses nesting deeper than 1024 levels.
    ("pointer-conditions", gen_pointer_conditions, [250, 500, 1000]),
    ("composite-chains", gen_composite_chains, [1000, 2000, 4000, 8000]),
    ("pointer-arrays", gen_pointer_arrays, [2000, 4000, 8000, 16000]),
    # callback-params from 64000 (500 to 4000 before #546: its check took
    # 3 ms at most there, and no phase was long enough to measure at three
    # sizes): its check takes 52, 137, 369 and 800 ms from 32000 to 256000
    # on a loaded AMD EPYC 9R14 host, 2.65, 2.7 and 2.15 per doubling, for
    # twice the checker's instructions (217M, 433M and 861M from 32000 to
    # 128000): a knee spanning two doublings, as callback-globals'.
    # From 128000 since perf-baselines run 51537177482, where it grew by
    # 2.83 and 2.58 from 64000 to 256000 on an Intel Xeon 6975P-C runner:
    # 340, 787 and 1667 ms from 128000 to 512000 on the 9R14 host (2.32 and
    # 2.12), for 837M, 1715M and 3461M instructions. Its summary took 2.6
    # and 2.2 times as long per doubling from 64000 to 256000 on cf35ea8b
    # (#526's names hashed the prototype's 256000 parameters node by node,
    # recording each node, 5.4 times as long as before at 256000); it is
    # printed in full now (`Elab.partsSmall`): 231, 473 and 947 ms. 3.6 GB
    # and 19 s per run at 512000.
    ("callback-params", gen_callback_params, [128000, 256000, 512000]),
    # callback-bounds: elaborating took 75, 163, 374 and 955 ms from 8000
    # to 64000 on a loaded AMD EPYC 9R14 host, for twice the instructions
    # per doubling (1.73 to 13.25 billion, the whole run with --no-check).
    # Run with --no-check (EMIT): its check, not what it is for, took 87
    # and 247 ms at 32000 and 64000 (2.93 per doubling, its only pair long
    # enough to measure), for 2.04 times the checker's instructions (116M
    # to 992M from 8000 to 64000), in the step of the caches. From 16000
    # to 128000 since the nightly job of perf-baselines run 51537177482,
    # where its summary grew by 2.64 per doubling from 32000 to 64000 on an
    # Intel Xeon 6973P-C runner (its only pair past MIN_MS) on cf35ea8b,
    # whose names hashed its prototype node by node (531M and 1068M
    # instructions, the summary less --emit=layout, at 32000 and 64000).
    # Printed in full now (`Elab.partsSmall`), it takes 92M, 185M, 374M
    # and 742M from 16000 to 128000, and 9.5, 27, 77 and 172 ms on the
    # 9R14 host: a step of the caches, 2.84 per doubling to 64000, 2.24
    # past it. 0.7 GB and 3.7 s per run at 128000.
    ("callback-bounds", gen_callback_bounds, [16000, 32000, 64000, 128000]),
    # pointer-cond-inits: its check took 70, 155, 346 and 698 ms from 20000
    # to 160000 there, for twice the checker's instructions per doubling
    # (505M, 1020M, 2052M and 4076M).
    ("pointer-cond-inits", gen_pointer_cond_inits, [20000, 40000, 80000, 160000]),
    # The JSON encoder takes seconds on these when it walks each type
    # again; the elaborator and the checker took time quadratic in n (each
    # use of a typedef walked its chain: 4 to 5.5 times as long per
    # doubling from 4000 to 8000, and 8 to 31 s at 32000, issue #88). Below
    # 32000, the elaborator's and the checker's times grow by up to 3.7 per
    # doubling on a loaded development host for exactly twice the
    # instructions and cache misses (the step of the program outgrowing the
    # caches; other shapes there too).
    # typedef-pointers from 128000: since the checker's memos are walked
    # without closures (issue #309) its check is in that step up to 128000.
    # On a loaded AMD EPYC 9R14 host it grows by 2.48 to 2.81 per doubling
    # from 32000 to 64000 (100 and 260 ms) and by 2.41 from 64000 to 128000
    # (single rounds up to 2.91), for exactly twice the user-space
    # instructions (5.47 to 88.0 billion for the whole run from 32000 to
    # 512000) and cache misses growing by 2.04 to 2.11 per doubling. A
    # knee in the caches is not what the scaling check is for, and with
    # 64000 in the window (64000, 128000 and 256000: 2.31 to 2.45 per
    # doubling) the shape passed by a margin of 0.05 to 0.19. From 128000
    # to 256000 its check takes 680 to 740 and 1520 to 1680 ms (2.17 to
    # 2.28 per doubling over three measurements) and its elaboration 1390
    # to 1530 and 3270 to 3350 ms (2.16 to 2.26). 1.0 GB and 7.9 s per run
    # at 256000 on the 9R14 (1.4 GB and 9.5 s with --emit=json). Only the
    # 9R14's baseline is recorded at these sizes; the CI runners' come from
    # the next perf-baselines dispatch.
    # deep-typedef has three sizes, as its checker phase is under MIN_MS at
    # 32000 on a fast machine (COVERED), and starts at 128000: below that its
    # elaboration grows by more than 2.5 per doubling on AMD EPYC CI runners
    # (2.6 from 32000 to 64000 on 9V74, 2.8 from 64000 to 128000 on 9V45,
    # 2.4 and 2.3 above) for exactly twice the user-space instructions (0.70
    # to 11.2 billion from 32000 to 512000) and cache misses growing by 2.2
    # to 2.5 per doubling: the step of the program outgrowing the caches
    # (32 MB of level 3 per core complex). At 512000 it takes 1.4 GB.
    # 64000 for a third size (decision 75). Not 32000 to 128000: on the CI
    # runners of run 50428471795 the check of this input (as
    # emit-c-typedef-pointers and decls-typedef-pointers) grows by 2.55 to
    # 2.75 per doubling from 32000 to 64000 and again from 64000 to 128000
    # on Intel Xeon Platinum 8573C runners, a knee over two doublings; from
    # 128000 to 256000 by 2.17 to 2.37 on every model.
    ("typedef-pointers", gen_typedef_pointers, [64000, 128000, 256000]),
    ("deep-typedef", gen_deep_typedef, [128000, 256000, 512000]),
    # compound-scalar-inits: 8000 to 64000 (4000 to 32000 until perf-baselines
    # run 50522345592, where its check, 46 and 125 ms at 16000 and 32000 on an
    # AMD EPYC 9V45 runner, was measured at one pair only, 2.63 to 2.76 per
    # doubling). The checker's instructions double exactly (386M, 786M,
    # 1599M from 16000 to 64000 on an AMD EPYC 9R14 host) while its time
    # grows by 2.99 then 2.33: the step of the caches. From 32000 to 256000
    # since perf-baselines run 51537177482, where its check grew by 2.68
    # and 2.53 per doubling from 16000 to 64000 on an AMD EPYC 9V74 runner
    # (at 8000 it is under MIN_MS): on the 9R14 host it takes 136, 346, 866
    # and 1996 ms from 32000 to 256000 (2.54, 2.50 and 2.30 per doubling,
    # the same on f6fd06b9, before #608's checker changes), for 1.59, 3.27
    # and 6.67 billion instructions from 64000 (2.04 per doubling), a step
    # spanning several doublings. 2.2 GB and 12 s per run at 256000.
    ("compound-scalar-inits", gen_compound_scalar_inits, [32000, 64000, 128000, 256000]),
    ("nested-array-inits", gen_nested_array_inits, [4000, 8000, 16000, 32000]),
    # function-array-inits and discarded-operands: summary only, with
    # --no-check (EMIT; their JSON encoding is other shapes' case). On an
    # AMD EPYC 9R14 host their elaboration takes 68, 145, 315 and 680 ms
    # at 4000 to 32000 (function-array-inits; 89, 232, 776 and 2706 ms
    # before the fixes for #370) and 100, 213, 452 and 941 ms at 8000 to
    # 64000 (discarded-operands; 234, 713 and 2403 ms at 8000 to 32000
    # before the fixes for #454). Their checks grow by 2.2 to 2.9 per
    # doubling there for exactly twice the checker's instructions (86M to
    # 695M and 105M to 854M from 8000 to 64000: the step of the caches), so
    # they are not run. 0.4 and 0.6 GB per run at their largest sizes.
    # Only the 9R14's baselines are recorded, in "default"; the CI
    # runners' come from the next perf-baselines dispatch.
    # int-pointer-conditions: summary only (#607). Its elaboration takes
    # 93, 195 and 409 ms at 256, 512 and 1024 on an AMD EPYC 9R14 host
    # (from 256: at 128, 46 ms there and 34.5 and 39.4 ms on AMD EPYC 9V45
    # and Intel Xeon 6975P-C runners, perf-baselines run 51537177482, so
    # only two sizes were long enough to measure). 17% longer after #648,
    # which kept the evaluations of each of its nodes, which each part
    # (between the conversions to pointers) is too small to need (#650).
    # typeof-pointer-chain: summary only, with --no-check (EMIT; #526). Its
    # summary's phase takes 97, 211 and 464 ms at 8000, 16000 and 32000
    # there, its elaboration 135, 290 and 615 ms. Only the 9R14's baselines
    # are recorded, in "default"; the CI runners' come from the next
    # perf-baselines dispatch.
    # typeof-pointer-links: JSON only, typeof-pointer-chain's input (#611).
    # The JSON encoder's cache of types keeps each link's type under one
    # hash (they agree in their first levels), and compared each with the
    # up to `typeCacheCap` before it, each comparison walking down to the
    # chain's start: 0.23, 0.95 and 4.1 s at 250, 500 and 1000 on an AMD
    # EPYC 9R14 host. The pairs of function types found different are now
    # kept, in a slot per node of the cached type (`TypeMemo.memoEq`): 74,
    # 153 and 329 ms at 4000, 8000 and 16000 there, the instructions of a
    # run doubling (2.46G, 4.82G, 9.55G). 0.2 GB and 1.1 s per run at
    # 16000. Only the 9R14's baseline is recorded,
    # in "default"; the CI runners' come from the next perf-baselines
    # dispatch.
    ("int-pointer-conditions", gen_int_pointer_conditions, [256, 512, 1024]),
    ("typeof-pointer-chain", gen_typeof_pointer_chain, [8000, 16000, 32000]),
    ("typeof-pointer-links", gen_typeof_pointer_chain, [4000, 8000, 16000]),
    ("function-array-inits", gen_function_array_inits, [4000, 8000, 16000, 32000]),
    ("discarded-operands", gen_discarded_operands, [8000, 16000, 32000, 64000]),
    # nested-folds and fold-chains: summary only (#648). Their elaboration
    # takes 102, 207 and 421 ms at 50, 100 and 200 (nested-folds) and 72,
    # 151 and 312 ms at 250, 500 and 1000 (fold-chains) on an AMD EPYC 9R14
    # host; on a198b949, 20 s for the 16 `& 0` initialisers 50 deep alone.
    # Only the 9R14's baselines are recorded, in "default"; the CI runners'
    # come from the next perf-baselines dispatch.
    ("nested-folds", gen_nested_folds, [50, 100, 200]),
    ("fold-chains", gen_fold_chains, [250, 500, 1000]),
    # atomic-compound-chains (#658): on an AMD EPYC 9R14 host its
    # elaboration takes 58, 105, 212 and 416 ms, its check 73, 152, 344 and
    # 795 ms and its JSON encoding 142, 277, 572 and 1240 ms at 60, 120,
    # 240 and 480 (2.8 s and 0.75 GB per run with --emit=json at 480); on
    # 14e836c4, 0.5 s to elaborate one assignment 21 deep. Its typed JSON
    # (TYPED_JSON, #660) takes 80, 162, 328 and 658 ms to encode (14 to 113
    # MB); on 8a22f5f9, which wrote the operands again in each lowering, 1.4 s
    # and 227 MB for one assignment 18 deep. Only the 9R14's
    # baselines are recorded, in "default"; the CI runners' come from the
    # next perf-baselines dispatch.
    ("atomic-compound-chains", gen_atomic_compound_chains, [60, 120, 240, 480]),
    # JSON only (the summary spells each type in full, quadratic output).
    # Their encodings take 180, 445 and 990 ms (reversed-typedef-pointers)
    # and 215, 470 and 1250 ms (typeof-derefs) at 32000, 64000 and 128000
    # on a loaded AMD EPYC 9R14 host, 2.2 to 2.6 per doubling for exactly
    # twice the instructions (the encoding's: 0.82, 1.64, 3.28 and 6.58
    # billion from 16000 to 128000, reversed-typedef-pointers), the step of
    # the encoder's tables outgrowing the caches; on dc00014, before the fix
    # for issue #259, 0.28, 1.1 and 4.9 s at 1000, 2000 and 4000, and 0.6,
    # 2.4 and 9.8 s.
    # chain-ends and wide-function-arrays: JSON only (the summary spells
    # each type in full). Their encodings take 121, 258 and 563 ms at 64000,
    # 128000 and 256000 (chain-ends) and 81, 180 and 378 ms at 16000, 32000
    # and 64000 (wide-function-arrays) on a loaded AMD EPYC 9R14 host.
    ("chain-ends", gen_chain_ends, [64000, 128000, 256000]),
    ("wide-function-arrays", gen_wide_function_arrays, [16000, 32000, 64000]),
    ("reversed-typedef-pointers", gen_reversed_typedef_pointers, [32000, 64000, 128000]),
    ("typeof-derefs", gen_typeof_derefs, [32000, 64000, 128000]),
    # function-typedefs: summary only (its JSON encoding is typedef-chain's
    # case). Its summary's phase takes 29, 58 and 118 ms at 16000, 32000 and
    # 64000 on an AMD EPYC 9R14 host; on 521a0a9 it grows by 4 per doubling
    # (issue #234). From 32000: at 16000 and 32000 it takes 17.5 and 38.7 ms
    # on an Intel Xeon 6973P-C CI runner, so that only one size was long
    # enough to measure (5.9 s and 0.9 GB per run at 128000 on the 9R14).
    ("function-typedefs", gen_function_typedefs, [64000, 128000, 256000]),
    ("sibling-typedefs", gen_sibling_typedefs, [4000, 8000, 16000]),
    # array-typedefs: summary only (the JSON encoding of a chain of
    # pointer typedefs is typedef-pointers' case). Its elaboration takes
    # 33, 70 and 149 ms at 8000, 16000 and 32000 on an AMD EPYC 9R14 host
    # (1.26, 2.43 and 4.77 billion instructions for the whole run); before
    # the fix for issue #239, 0.07 s at 2000, 0.32 s at 4000 and 8.4 s at
    # 8000.
    # 64000 to 512000 since perf-baselines run 50552023261 (32000 to 256000
    # before): on an Intel Xeon Platinum 8573C runner its check grew by 2.77
    # and 2.86 over its two measured pairs, to 256000, and its summary's
    # serialise phase by 2.64 over its one, a knee spanning two doublings
    # there: the checker's instructions double (874M, 1754M, 3632M from
    # 128000 to 512000 on an AMD EPYC 9R14 host, its time by 2.28 then
    # 2.19). 1.8 GB and 13.6 s per run at 512000.
    ("array-typedefs", gen_array_typedefs, [64000, 128000, 256000, 512000]),
    # qualified-array-typedefs from 64000: below that its checker is in the
    # step of the program outgrowing the caches. At 16000 to 256000 on a
    # loaded AMD EPYC 9R14 host its check takes 32, 92, 228, 565 and 1165
    # ms (2.89, 2.47, 2.48 and 2.06 per doubling), for exactly twice the
    # user-space instructions per doubling (2.47 to 38.5 billion for the
    # whole run); its elaboration 94 to 2312 ms (2.16 to 2.3) and its JSON
    # encoding 65 to 1632 ms (2.12 to 2.37). On an AMD EPYC 9V45 CI runner
    # (perf-baselines run 50349699687) the check was long enough to measure
    # at 32000 and 64000 only: per-size minima of 41.8 and 114.9 ms (2.75),
    # and 2.93 for the median of the five rounds' ratios, which is what is
    # compared with the limit. From 64000 every size should be long enough
    # on every runner model, so that the check covers two doublings (not
    # yet measured on CI at these sizes). 0.8 GB (1.0 GB with --emit=json)
    # and 7 to 8 s per run at 256000 on the 9R14.
    # 512000 (decision 75): on the CI runners of run 50428471795 the check
    # still grew by 2.68 and 3.07 per doubling from 64000 to 256000 on an
    # Intel Xeon Platinum 8573C after re-measuring (2.28 and 2.88 on a Xeon
    # 6975P-C), and the summary's serialise phase, under MIN_MS at 64000
    # there, by 2.57 to 2.82 from 128000 to 256000: the step of the caches
    # spans two doublings there (at 256000 the program takes 0.8 GB, as
    # typedef-pointers does at about 160000). 1.6 GB and 11.5 s per run at
    # 512000 on a loaded 9R14. Only the 9R14's baseline is recorded at these
    # sizes; the CI runners' come from the next perf-baselines dispatch.
    ("qualified-array-typedefs", gen_qualified_array_typedefs, [64000, 128000, 256000, 512000]),
    # wide-prototypes: its check takes 34, 70 and 146 ms at 32000, 64000
    # and 128000 on an AMD EPYC 9R14 host (exactly twice the instructions
    # per doubling: 399M, 794M), its JSON encoding 101, 203 and 406 ms;
    # 1.3 GB at 256000. On 38562b9, before the fix for issue #245, its check
    # took 7.5 s at 32000 and 29.6 s at 64000. (With one prototype per
    # parameter of F instead, as many prototypes as there are parameters,
    # the checker's time grows by 2.4 to 2.9 per doubling from 32000 on for
    # exactly twice the instructions, as on as many plain prototypes: the
    # step of the symbol tables outgrowing the caches.)
    # 128000 to 512000 since perf-baselines run 50522345592 (32000 to 256000
    # before): on an AMD EPYC 9V45 runner its check took 18.0, 39.8, 89.8 and
    # 184.4 ms, so it was measured at two sizes only. The checker's
    # instructions double (1185M, 2379M, 4948M from 128000 to 512000 on a
    # 9R14 host). 2.7 GB and 13 s per run at 512000.
    ("wide-prototypes", gen_wide_prototypes, [128000, 256000, 512000]),
    # typeof-arities: JSON only (its summary prints every parameter of every
    # object's type, quadratic output). Its encoding takes 44, 91 and 186
    # ms at 16000, 32000 and 64000 on an AMD EPYC 9R14 host; with the
    # number of parameters left out of the cache's hash beyond 9, 10 s at
    # 8000; on 38562b9, which counted it at each lookup, 86, 270 and 848 ms.
    ("typeof-arities", gen_typeof_arities, [16000, 32000, 64000, 128000]),
    ("block-chains", gen_block_chains, [1000, 2000, 4000, 8000]),
    # block-statics from 4000: below that its checker phase is under the
    # step of the program outgrowing the caches (issue #256: on an AMD EPYC
    # 9R14 host its check takes 41, 104, 306, 772 and 1693 ms from 1000 to
    # 16000, 2.5 to 2.95 per doubling up to 4000 and 2.2 to 2.5 above, for
    # exactly twice the instructions, 389M, 779M, 1560M, 3120M and 6247M,
    # and cache misses growing by 1.7 to 2.3 per doubling). 9 s and 1.6 GB
    # per run at 16000.
    ("block-statics", gen_block_statics, [4000, 8000, 16000]),
    # callback-globals from 64000, for the same reason: its checker's time
    # grows by 2.5 to 2.85 from 32000 to 64000 on AMD EPYC CI runners, for
    # exactly twice the user-space instructions (0.41, 0.81, 1.62, 3.2 and
    # 6.5 billion from 16000 to 256000) and cache misses growing by 1.2 to
    # 3.5 per doubling. Above 64000 it grows by 2.1 to 2.35 on a loaded
    # development host.
    ("callback-globals", gen_callback_globals, [64000, 128000, 256000]),
    ("array-lengths", gen_array_lengths, [2000, 4000, 8000, 16000]),
    # block-deep-chains from 4000: below that its JSON encoding is under the
    # step of the program outgrowing the caches (issue #240: 2.6 to 2.9 per
    # doubling from 500 to 4000, for exactly twice the instructions, 259M,
    # 520M, 1041M, 2112M and 4230M from 500 to 8000 on an AMD EPYC 9R14
    # host, and cache misses growing by 2.0 to 2.6 per doubling, mostly in
    # the encoder's memo of equal pairs); 2.4 per doubling from 4000 to
    # 16000 there. 0.9 GB at 8000, 1.9 GB at 16000.
    # 32000 added after perf-baselines run 51273216484: on an Intel Xeon
    # 6973P-C runner its encoding grew by 2.63 and 2.64 per doubling from
    # 4000 to 16000 (minima 204.8, 538.9 and 1415.3 ms), after measuring
    # again three times; on a Xeon 6975P-C by 2.35 then 2.64, on the other
    # models by 2.3 to 2.6. A knee spanning two doublings there, not
    # superlinear work: on an AMD EPYC 9R14 host the encoder's user-space
    # instructions (a run with --emit=json minus one with the summary, whose
    # serialise phase takes 0.1 ms) are 1.08, 2.18, 4.37, 8.84 and 17.86
    # billion from 2000 to 32000 (2.01 to 2.03 per doubling), its cache
    # misses grow by 2.0 to 2.2 per doubling, and its time by 2.17 and 2.16
    # from 8000 to 32000 on the loaded host (1019, 2209 and 4768 ms). 4.0 GB
    # and 27 s per run at 32000 there. Its CI baselines come from the next
    # perf-baselines dispatch; until then "default" holds the 9R14's.
    ("block-deep-chains", gen_block_deep_chains, [4000, 8000, 16000, 32000]),
    # block-pointer-locals from 16000: 55, 123 and 254 ms elaborating at
    # 16000, 32000 and 64000 on a development host.
    ("block-pointer-locals", gen_block_pointer_locals, [16000, 32000, 64000, 128000]),
    # block-wide-params, block-shared-chain and shared-tails one doubling up
    # from where they were: their JSON encodings took 48.5, 56.0 and 47.6 ms
    # at their second sizes (8000, 64000 and 4000) on an Intel Xeon 6973P-C
    # CI runner, too close to MIN_MS to stay measured at two sizes on a
    # faster one (the 6975P-C runs most phases 10% faster). At the largest
    # sizes now, 1.9, 1.0 and 1.8 s and 0.4, 0.4 and 0.3 GB per run on an
    # AMD EPYC 9R14 host.
    ("block-wide-params", gen_block_wide_params, [8000, 16000, 32000, 64000]),
    ("block-shared-chain", gen_block_shared_chain, [64000, 128000, 256000]),
    ("shared-tails", gen_shared_tails, [4000, 8000, 16000, 32000]),
    # From 256000: the checker's phase is under MIN_MS below that (34 ms
    # at 128000 on an AMD EPYC 9R14 host, 20.2 and 41.0 ms at 128000 and
    # 256000 on an Intel Xeon 6973P-C CI runner). 4.3 s and 1.2 GB per run
    # at 1024000 on the 9R14.
    ("block-chain-params", gen_block_chain_params, [256000, 512000, 1024000, 2048000]),
    # global-refs from 64000: since the checker's memos are walked without
    # closures (issue #309) its check takes 12.5, 24 and 59 ms at 16000,
    # 32000 and 64000 on a loaded AMD EPYC 9R14 host, under MIN_MS at all
    # but one size; at 64000, 128000 and 256000 it takes 50, 108 and 245
    # ms (2.21 per doubling; 2.12 billion user-space instructions for the
    # whole run at 256000, twice those at 128000 to within 3%). 0.54 GB and
    # 2.1 s per run at 256000 on the 9R14. Only the 9R14's baseline is
    # recorded at these sizes; the CI runners' come from the next
    # perf-baselines dispatch.
    ("global-refs", gen_global_refs, [64000, 128000, 256000, 512000]),
    # separate-chains: summary only (its JSON encoding is
    # pointer-function-chain's case). Its elaboration takes 122, 263 and
    # 553 ms and its check 85, 181 and 383 ms at 500, 1000 and 2000 on a
    # loaded AMD EPYC 9R14 host (2.1 to 2.2 per doubling); at 250 its check
    # is at MIN_MS. On df9af04, before the fix for issue #329, 39.5 and 209
    # ms to elaborate one conditional between chains 16 and 18 deep; on
    # efdc753 (the fix's first version) it takes more than 120 s at 250.
    # Only the 9R14's baseline is recorded; the CI runners' come from the
    # next perf-baselines dispatch.
    ("separate-chains", gen_separate_chains, [500, 1000, 2000]),
    # linked-chains (LINKED) from 32000, where the link takes 40 ms or more
    # on an AMD EPYC 9R14 host: 207, 562, 1422 and 3030 ms from 32000 to
    # 256000 there (2.72, 2.53 and 2.13 per doubling, the step of the
    # caches until 128000, as for the units' checks, 317, 863, 2308 and
    # 5004 ms: 2.72, 2.67 and 2.17), 25 s per run at 256000 (13.5 s to
    # elaborate the two units). Only the 9R14's baseline is recorded, in
    # "default"; the CI runners' come from the next perf-baselines dispatch.
    ("linked-chains", gen_linked_chains, [32000, 64000, 128000, 256000]),
    # linked-struct-chains (LINKED) from 8000, where the link takes 40 ms or
    # more on an AMD EPYC 9R14 host: 85, 281, 767 and 1542 ms from 8000 to
    # 64000 there (3.3, 2.7 and 2.0 per doubling, the step of the caches
    # until 32000, as for linked-chains), 8.1 s per run and 650 MB at
    # 64000. On 0af23db2: 2650, 11725 and 57565 ms from 8000 to 32000, and
    # 1.7, 6.8 and 25 GB (issue #636). Only the 9R14's baseline is recorded,
    # in "default"; the CI runners' come from the next perf-baselines
    # dispatch.
    ("linked-struct-chains", gen_linked_struct_chains, [8000, 16000, 32000, 64000]),
    # linked-wide-members (LINKED) from 8000, where the link takes 40 ms or
    # more on an AMD EPYC 9R14 host: 89, 224, 515 and 1052 ms from 8000 to
    # 64000 there (2.5, 2.3 and 2.0 per doubling), 7.2 s per run and 810
    # MB at 64000. On 782beec5: 3.6 and 15.8 s to link at 2000 and 4000,
    # and 2.9 and 11.4 GB (issue #639). Only the 9R14's baseline is
    # recorded, in "default"; the CI runners' come from the next
    # perf-baselines dispatch.
    ("linked-wide-members", gen_linked_wide_members, [8000, 16000, 32000, 64000]),
    # linked-wide-structs (LINKED) from 8000, where the link takes 40 ms or
    # more on an AMD EPYC 9R14 host: 207, 494, 1117 and 2349 ms from 8000 to
    # 64000 there (2.39, 2.26 and 2.10 per doubling), 12 s per run and 1.2
    # GB at 64000. On 4a5b6cd2: 0.52, 2.0 and 8.4 s to link at 2000, 4000
    # and 8000 (issue #645). Only the 9R14's baseline is recorded, in
    # "default"; the CI runners' come from the next perf-baselines dispatch.
    ("linked-wide-structs", gen_linked_wide_structs, [8000, 16000, 32000, 64000]),
    ("block-vla-sizeof", gen_block_vla_sizeof, [32000, 64000, 128000]),
    # def-chain-params from 32000: its elaboration is under MIN_MS below
    # that (56 ms at 32000 on an AMD EPYC 9R14 host). Its summary took 2.9
    # to 4.7 times its baseline on cf35ea8b (#526's names defined each
    # prototype without its typedef names, so the summary walked, hashed
    # and compared each typedef's deep pointer type, and named each of its
    # levels); each prototype is defined with its typedef names now
    # (`Elab.flatParts`): 42 ms at 128000 there, 44 before #526.
    ("def-chain-params", gen_def_chain_params, [32000, 64000, 128000]),
    # From where --emit=c's phase is past MIN_MS (89 and 80 ms at their
    # first sizes on an AMD EPYC 9R14 host).
    ("emit-c-typeof-params", gen_typeof_params, [6400, 12800, 25600, 51200]),
    ("emit-c-knr-params", gen_knr_params, [51200, 102400, 204800]),
    # knr-wide-definitions: 51200 to 204800 parameters per definition, past
    # the step of the caches on an AMD EPYC 9R14 host (where 8 definitions
    # from 204800 grow by 2.4 to 2.7 per doubling, the step, and 2.2 past
    # it). Elaborating takes 498, 1116 and 2497 ms at 204800, 409600 and
    # 819200 there (713, 1860 and 4534 before the fix, 2.6 and 2.4 per
    # doubling); 5.6 s and 1.2 GB per run at 819200. Only the 9R14's
    # baseline is recorded, in "default"; the CI runners' come from the
    # next perf-baselines dispatch.
    ("knr-wide-definitions", gen_knr_wide, [204800, 409600, 819200]),
    # The reconstruction test (Codex review of milestone 17's second
    # slice): its directive index copied each file's array once for each
    # directive (8 s at 120000 directives), each re-parse copied the names
    # bound before it, and each attribute scanned its whole specifier.
    ("reconstruct-directives", gen_reconstruct_directives, [3000000, 6000000, 12000000]),
    ("reconstruct-declarations", gen_reconstruct_declarations, [16000, 32000, 64000]),
    ("reconstruct-attributes", gen_reconstruct_attributes, [16000, 32000, 64000, 128000]),
    # --emit=c and --emit=decls on types larger as trees than in memory
    # (TYPE_NAME_SHAPES, issue #258), each from where its serialise phase is
    # past MIN_MS. Before the fix, block-chains and pointer-function-chain
    # printed 2^24 and 2^n nodes for a type, and deep-typedef and
    # typedef-pointers took time quadratic in n (--emit=c of deep-typedef,
    # 49 s at 16000). composite-chains holds a chain of its own for each of
    # its 200 conditionals, each walked once.
    # pointer-function-chain from 16000 to 128000 and typedef-pointers from
    # 64000 to 256000 (decision 75), so that their check phase has a pair of
    # sizes past the step of the caches. typedef-pointers' check is the
    # typedef-pointers shape's (above). On the CI runners of run
    # 50428471795, pointer-function-chain's check grows by up to 2.8 per
    # doubling from 16000 to 32000, and by 2.5 to 2.6 from 8000 to 16000 as
    # well on an AMD EPYC 7763; at 8000 it is under MIN_MS on most. At
    # 64000 and 128000 the program takes 0.5 and 0.9 GB, as typedef-pointers
    # does at about 100000 and 190000, where its check is past the step on
    # every CI model (64000 and 128000 were not yet measured on CI). 11 s
    # per run at 128000 on a loaded AMD EPYC 9R14 host. Only the 9R14's
    # baselines are recorded at these sizes for the four shapes; the CI
    # runners' come from the next perf-baselines dispatch.
    *[(f"{e}-{name}", TYPE_NAME_SHAPES[name], sizes) for name, sizes in [
        ("pointer-function-chain", [32000, 64000, 128000, 256000]),
        ("block-chains", [2000, 4000, 8000]),
        ("composite-chains", [8000, 16000, 32000]),
        ("typedef-pointers", [64000, 128000, 256000]),
        ("deep-typedef", [32000, 64000, 128000, 256000])] for e in ["emit-c", "decls"]],
]
# Shapes measured with --emit=json only: they test the JSON encoder.
JSON_ONLY = {"chain-ends", "wide-function-arrays", "reversed-typedef-pointers", "typeof-derefs", "array-lengths", "block-deep-chains", "block-wide-params", "block-shared-chain",
             "shared-tails", "typeof-arities", "typeof-pointer-links"}
# Shapes measured with --emit=typed-json too, in its serialise phase only
# (the typed source tree's encoder), as NAME [typed-json]: atomic-compound-
# chains, whose lowerings hold their operands as written again (#660: the
# typed JSON wrote them out in full there, 227 MB for one assignment 18
# deep, and doubled at each level; it names them now).
TYPED_JSON = {"atomic-compound-chains"}
# Shapes measured only when named (--shape=NAME), not in a run of every
# shape (run.sh, CI): reproducers of a known superlinear cost, whose
# baseline would accept it and whose missing baseline would fail every
# run, until the fix (whose PR records the baseline and removes the shape
# from here). None now (constant-p-splits was, until #411 fixed #397).
OPT_IN: set = set()
# The phases each of these shapes is for, which must be long enough to
# measure (MIN_MS) at MIN_SIZES sizes at least, so that their scaling is
# checked over two pairs at least, and not skipped as too short or judged
# on one pair (`scaling_failures`).
COVERED = {
    "typedef-pointers": {"elaborate", "check"},
    "deep-typedef": {"elaborate", "check"},
    "function-typedefs": {"elaborate", "serialise"},
    "nested-subscripts": {"elaborate"},
    "nested-subscripts [json]": {"serialise"},
    "stmt-expr-vla-chain": {"elaborate"},
    "sibling-typedefs": {"elaborate"},
    "late-definition": {"elaborate"},
    "pointer-conditions": {"elaborate"},
    "constant-p-splits": {"elaborate"},
    "function-array-inits": {"elaborate"},
    "discarded-operands": {"elaborate"},
    "int-pointer-conditions": {"elaborate"},
    "nested-folds": {"elaborate"},
    "fold-chains": {"elaborate"},
    "typeof-pointer-chain": {"elaborate", "serialise"},
    "typeof-pointer-links [json]": {"serialise"},
    "array-typedefs": {"elaborate"},
    "qualified-array-typedefs": {"elaborate", "check"},
    "qualified-array-typedefs [json]": {"serialise"},
    "wide-prototypes": {"check"},
    "wide-prototypes [json]": {"serialise"},
    "typeof-arities [json]": {"serialise"},
    "chain-ends [json]": {"serialise"},
    "wide-function-arrays [json]": {"serialise"},
    "reversed-typedef-pointers [json]": {"serialise"},
    "typeof-derefs [json]": {"serialise"},
    "block-chains": {"elaborate"},
    "block-statics": {"check"},
    "block-pointer-locals": {"elaborate"},
    "callback-globals": {"check"},
    "callback-params": {"check"},
    "callback-bounds": {"elaborate"},
    "pointer-cond-inits": {"check"},
    "emit-c-fenv": {"serialise"},
    "block-chain-params": {"check"},
    "global-refs": {"check"},
    "separate-chains": {"elaborate", "check"},
    "linked-chains": {"link"},
    "linked-struct-chains": {"link"},
    "linked-wide-members": {"link"},
    "linked-wide-structs": {"link"},
    "block-vla-sizeof": {"check"},
    "def-chain-params": {"elaborate"},
    "emit-c-typeof-params": {"serialise"},
    "emit-c-knr-params": {"serialise"},
    "knr-wide-definitions": {"elaborate"},
    "block-deep-chains [json]": {"serialise"},
    "block-wide-params [json]": {"serialise"},
    "block-shared-chain [json]": {"serialise"},
    "shared-tails [json]": {"serialise"},
    "atomic-compound-chains [typed-json]": {"serialise"},
    "reconstruct-directives": {"reconstruct"},
    "reconstruct-declarations": {"reconstruct"},
    "reconstruct-attributes": {"reconstruct"},
    **{f"{e}-{name}": {"serialise"} for name in TYPE_NAME_SHAPES for e in ["emit-c", "decls"]},
}


def parse_phases(stderr, expected, repeated=()):
    """The phase times on standard error, which must be exactly the phases
    `expected`, each once but those of `repeated` (each unit's, of a run of
    several units, LINKED: their sum); those in UNMEASURED are dropped.
    Raises ValueError otherwise."""
    phases = {}
    for line in stderr.splitlines():
        parts = line.split()
        if parts[:1] != ["phase"]:
            continue
        if len(parts) != 4 or parts[3] != "ms":
            raise ValueError(f"malformed timing line: {line!r}")
        if parts[1] in phases and parts[1] not in repeated:
            raise ValueError(f"phase {parts[1]} reported twice")
        phases[parts[1]] = phases.get(parts[1], 0.0) + float(parts[2])
    if set(phases) != set(expected):
        raise ValueError(f"phases reported: {sorted(phases)}; expected: {sorted(expected)}")
    return {k: v for k, v in phases.items() if k not in UNMEASURED}


def run_best(cmd, runs=RUNS, expected=PHASES, repeated=()):
    """Run `cmd` `runs` times; return the minimum time of each phase."""
    best = {}
    for _ in range(runs):
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit(f"command failed ({r.returncode}): {' '.join(cmd)}\n{r.stderr[:2000]}")
        try:
            phases = parse_phases(r.stderr, expected, repeated)
        except ValueError as e:
            sys.exit(f"bad timing output from {' '.join(cmd)}: {e}\n{r.stderr[:2000]}")
        for k, v in phases.items():
            best[k] = min(v, best.get(k, v))
    return best


def calibrate(exe, runs=RUNS):
    return run_best([exe, f"--calibrate={CALIBRATION_N}"], runs, expected=["calibrate"])["calibrate"]


def measure_rounds(exe, paths, runs=RUNS, extra=(), expected=PHASES, repeated=()):
    """The phase times of each of `paths` (the sizes of a shape, smallest
    first; at each, a path, or the list of the paths of its units, LINKED)
    and the calibration time, each the minimum over `runs` rounds.
    A round runs every path once, in order, and then the calibration, so
    that a change in the machine's load between the sizes, or between the
    largest and the calibration, affects all of them: the ratios of their
    times (the doublings, and the normalised times) are measured seconds
    apart, not one size's runs after the other's. Also returns every
    round's times, by size (`samples[i][r]`), for the doublings, which are
    taken round by round (`scaling_failures`)."""
    best, cal = [{} for _ in paths], None
    samples = [[] for _ in paths]
    for _ in range(runs):
        for i, path in enumerate(paths):
            units = path if isinstance(path, list) else [path]
            ps = run_best([exe, "--time-phases", *extra, "-o", os.devnull, *units], runs=1,
                          expected=expected, repeated=repeated)
            samples[i].append(ps)
            for k, v in ps.items():
                best[i][k] = min(v, best[i].get(k, v))
        c = calibrate(exe, runs=1)
        cal = c if cal is None else min(cal, c)
    return best, cal, samples


def variants():
    """The measured shapes: (shape, name in SHAPES, generator, sizes,
    extra options, is_json). Each shape NAME of SHAPES is measured twice: as NAME with the
    output EMIT gives it (the default otherwise), and as NAME [json] with
    --emit=json, keeping phase serialise (the JSON encoder) only; the shapes
    of EMIT have no [json] variant, and those of JSON_ONLY have only that
    one. Those of TYPED_JSON are also measured as NAME [typed-json], with
    --emit=typed-json, keeping phase serialise only (is_json)."""
    for name, gen, sizes in SHAPES:
        if name not in JSON_ONLY:
            yield name, name, gen, sizes, EMIT.get(name, []), False
        if name not in EMIT:
            yield name + " [json]", name, gen, sizes, ["--emit=json"], True
        if name in TYPED_JSON:
            yield name + " [typed-json]", name, gen, sizes, ["--emit=typed-json"], True


def measured_variants(only=None):
    """The variants `measure` measures: those of `only` (the shapes taken
    with --shape=), or without it every one but those of OPT_IN."""
    return [v for v in variants()
            if (v[0] in only if only is not None else v[1] not in OPT_IN)]


def measure(exe, tmp, only=None, largest_only=False, progress=None):
    """Return {shape: [(size, {phase: ms})]}, {shape: calibration ms} and
    {shape: [[{phase: ms} for each round] for each size]} (`measure_rounds`).
    The sizes of each shape and the calibration workload are measured in
    rounds (see `measure_rounds`), so that the calibration is measured with
    the shape and not minutes before it, and the sizes with each other.
    `only` restricts the measurement to the shapes it names (without it,
    every shape but those of OPT_IN is measured); with
    `largest_only`, only the largest size of each is measured (for the
    baseline). `progress`, if given, is called with each shape's results
    and calibration as soon as the shape is measured (`report`, so that a
    run cut short, by a CI job's timeout, shows what it measured)."""
    results, cals, rounds = {}, {}, {}
    for shape, name, gen, sizes, extra, is_json in measured_variants(only):
        if largest_only:
            sizes = sizes[-1:]
        paths = []
        for n in sizes:
            if name in LINKED:
                units = [os.path.join(tmp, f"{name}-{n}-{k}.c") for k in range(len(gen(1)))]
                if not all(os.path.exists(u) for u in units):
                    for u, src in zip(units, gen(n)):
                        with open(u, "w") as f:
                            f.write(src)
                paths.append(units)
                continue
            path = os.path.join(tmp, f"{name}-{n}.c")
            if not os.path.exists(path):
                with open(path, "w") as f:
                    f.write(gen(n))
            paths.append(path)
        phases = LINK_PHASES if name in LINKED else PHASES
        # (The typed source tree is written before lowering and the
        # checker, as with --no-check.)
        no_check = "--no-check" in extra or "--emit=typed-json" in extra
        expected = (RECONSTRUCT_PHASES if name in RECONSTRUCT
                    else [p for p in phases if p != "check"] if no_check else phases)
        repeated = ("elaborate", "check") if name in LINKED else ()
        times, cals[shape], samples = measure_rounds(exe, paths, extra=extra, expected=expected,
                                                     repeated=repeated)
        keep = "serialise" if is_json else "link" if name in LINKED else None
        if keep is not None:
            times = [{keep: ps[keep]} for ps in times]
            samples = [[{keep: ps[keep]} for ps in size] for size in samples]
        results[shape] = list(zip(sizes, times))
        rounds[shape] = samples
        if progress is not None:
            progress({shape: results[shape]}, {shape: cals[shape]})
    return results, cals, rounds


def scaling_failures(results, rounds=None):
    """Doubling the size multiplies a phase's time by at most
    DOUBLING_LIMIT at one doubling at least (decision 75): a phase fails
    only if every adjacent pair of the sizes whose times are long enough to
    measure exceeds the limit, the smallest pair, the largest and those in
    between. The factor of a pair is per doubling (a pair whose sizes are
    further apart, past a size too short to measure, has its factor's
    log2(n2 / n1)-th root).

    Every pair rather than any: the time of a phase whose work is exactly
    linear can still grow faster over one doubling, where its working set
    outgrows a level of the processor's caches (a knee). That affects only
    the pair that straddles it; a superlinear phase exceeds the limit at
    every pair (n^1.5 and quadratic phases are caught; n log n is not at
    these sizes, nor a phase that becomes quadratic after a pair within
    the limit, even over several doublings: factors 2, 4 and 4 pass, and
    such a slowdown at the largest size is left to the baseline check).
    Hence every shape has three sizes at least (SHAPES), so that two
    pairs can tell a knee from superlinear growth; where only two sizes are
    long enough to measure, their one pair decides. A noisy measurement is
    dealt with by measuring again (`main`).

    Round by round: the factor of a pair is the median over the rounds
    (`rounds`, from `measure_rounds`) of the factor between the times the
    round measured, seconds apart, so that it exceeds the limit only when
    most rounds do. (The minimum at each size, over all rounds, would pair
    one round's fast reading at the smaller size with the others' at the
    larger, and fail a linear phase on that one reading.) Without `rounds`,
    the times of `results` are taken as one round.

    A phase a shape is for (COVERED) fails when it is long enough to
    measure at fewer than MIN_SIZES sizes (one pair could not tell a knee
    from superlinear growth). A shape with fewer than MIN_SIZES
    sizes is an error (ValueError)."""
    fails = []
    for name, rows in results.items():
        if len(rows) < MIN_SIZES:
            raise ValueError(f"{name}: {len(rows)} sizes, the scaling check needs {MIN_SIZES} at least")
        for phase in sorted(COVERED.get(name, set())):
            k = sum(1 for _, ps in rows if ps.get(phase, 0.0) >= MIN_MS)
            if k < MIN_SIZES:
                times = ", ".join(f"{ps.get(phase, 0.0):.1f}" for _, ps in rows)
                fails.append(f"{name}: phase {phase} takes {MIN_MS:.0f} ms or more at {k} "
                             f"size(s) only, so its scaling is not checked ({times} ms)")
        samples = (rounds or {}).get(name) or [[ps] for _, ps in rows]
        for phase in rows[-1][1]:
            pts = [(i, n, ps[phase]) for i, (n, ps) in enumerate(rows) if ps[phase] >= MIN_MS]
            pairs = []
            for (i1, n1, _), (i2, n2, _) in zip(pts, pts[1:]):
                g = statistics.median((b[phase] / a[phase]) ** (1 / math.log2(n2 / n1))
                                      for a, b in zip(samples[i1], samples[i2]))
                pairs.append((n1, n2, g))
            if pairs and all(g > DOUBLING_LIMIT for _, _, g in pairs):
                factors = ", ".join(f"{g:.2f} from {n1} to {n2}" for n1, n2, g in pairs)
                times = ", ".join(f"{t:.1f}" for _, _, t in pts)
                nr = min(len(samples[i]) for i, _, _ in pts)
                fails.append(f"{name}: doubling the input multiplies phase {phase}'s time by more "
                             f"than {DOUBLING_LIMIT} at every pair of sizes ({factors} per doubling, "
                             f"the medians over {nr} rounds; minima {times} ms)")
    return fails


def normalised(results, cals):
    """Phase times at the largest size of each shape, divided by the
    calibration time measured with them: every phase, so that the
    `measured:` line (and a baseline taken from it) has a value for a phase
    that is too short to measure on one machine but not on a slower one."""
    return {name: {phase: t / cals[name] for phase, t in rows[-1][1].items()}
            for name, rows in results.items()}


def long_phases(results):
    """The phases of each shape long enough to measure at its largest size."""
    return {name: {phase for phase, t in rows[-1][1].items() if t >= MIN_MS}
            for name, rows in results.items()}


def baseline_failures(norm, base, long):
    """Every phase long enough to measure now (`long`) is at most
    BASELINE_LIMIT times its baseline. A shape with such a phase and no
    baseline at all fails, so that it cannot slow down unnoticed; a phase
    missing from its shape's baseline (one too short to measure where the
    baseline was taken, before every phase was recorded) is not
    compared."""
    fails = []
    for name, phases in norm.items():
        measured = {ph: v for ph, v in phases.items() if ph in long.get(name, set())}
        if not measured:
            continue
        if name not in base:
            fails.append(f"{name}: has no baseline (" + ", ".join(
                f"{ph} {v:.3f}" for ph, v in sorted(measured.items())) + " calibration units)")
            continue
        for phase, v in measured.items():
            b = base[name].get(phase)
            if b is not None and v > b * BASELINE_LIMIT:
                fails.append(f"{name}: phase {phase} is {v / b:.2f}x the baseline "
                             f"({v:.3f} vs {b:.3f} calibration units)")
    return fails


def report(results, cals):
    for name, rows in results.items():
        phases = sorted({p for _, ps in rows for p in ps}, key=ORDER.index)
        print(f"{name} (calibration {cals[name]:.1f} ms):")
        print("  " + "size".rjust(8) + "".join(p.rjust(12) for p in phases))
        for n, ps in rows:
            print("  " + str(n).rjust(8) + "".join(f"{ps.get(p, 0):12.1f}" for p in phases))
    sys.stdout.flush()


def self_test():
    """The checks must catch a quadratic phase and a slowed phase, and
    pass a knee in the caches."""
    global OPT_IN
    quad = {"s": [(n, {"parse": 30.0 * (n / 100) ** 2}) for n in (100, 200, 400)]}
    lin = {"s": [(n, {"parse": 30.0 * n / 100}) for n in (100, 200, 400)]}
    assert scaling_failures(quad), "a quadratic phase was not caught"
    assert not scaling_failures(lin), "a linear phase was reported"
    n15 = {"s": [(n, {"parse": 30.0 * (n / 100) ** 1.5}) for n in (100, 200, 400, 800)]}
    assert scaling_failures(n15), "an n^1.5 phase was not caught"
    # What decision 75 misses, on purpose: a phase that becomes quadratic
    # passes as long as one measurable pair is within the limit, at the
    # last doubling only (one pair over the limit, which is what a knee in
    # the caches looks like) and at the last two (factors 2, 4 and 4: the
    # first pair passes the shape). Superlinear growth is caught only if
    # every pair exceeds the limit; a slowdown at the largest size is the
    # baseline check's (`baseline_failures`) to catch.
    turn = {"s": [(n, {"parse": t}) for n, t in ((100, 50.0), (200, 100.0), (400, 200.0),
                                                 (800, 800.0))]}
    assert not scaling_failures(turn), "one pair over the limit failed"
    turn2 = {"s": [(n, {"parse": t}) for n, t in ((100, 50.0), (200, 100.0), (400, 400.0),
                                                  (800, 1600.0))]}
    assert not scaling_failures(turn2), "a linear first pair did not pass the shape"
    # A knee: linear on either side of one step, at the smallest pair, the
    # largest, or in between; and with three sizes exactly.
    for knee in ((50.0, 160.0, 320.0, 640.0), (50.0, 100.0, 320.0, 640.0),
                 (50.0, 100.0, 200.0, 640.0), (50.0, 160.0, 320.0), (50.0, 100.0, 320.0)):
        rows = {"s": [(100 * 2 ** i, {"parse": t}) for i, t in enumerate(knee)]}
        assert not scaling_failures(rows), f"a knee was reported: {knee}"
    # Superlinear growth fails: every pair over the limit, with three sizes
    # exactly and with four, also when the factors differ (2.6 and 3.2).
    for sup in ((50.0, 130.0, 416.0), (50.0, 140.0, 392.0, 1098.0)):
        rows = {"s": [(100 * 2 ** i, {"parse": t}) for i, t in enumerate(sup)]}
        fails = scaling_failures(rows)
        assert len(fails) == 1 and "every pair" in fails[0], (sup, fails)
    # With only two sizes long enough to measure, their one pair decides.
    two = {"s": [(n, {"parse": t}) for n, t in ((100, 10.0), (200, 20.0), (400, 50.0),
                                                (800, 130.0))]}
    assert scaling_failures(two), "a doubling between the only two measurable sizes was not caught"
    # A pair past a size too short to measure is taken per doubling: 50,
    # 10 and 600 ms are 3.46 per doubling from 100 to 400.
    gap = {"s": [(n, {"parse": t}) for n, t in ((100, 50.0), (200, 10.0), (400, 600.0))]}
    assert scaling_failures(gap), "a pair past a short size was not compared per doubling"
    # And passes when that is within the limit: 50, 10 and 300 ms are a
    # factor of 6 from 100 to 400, 2.45 per doubling.
    gap = {"s": [(n, {"parse": t}) for n, t in ((100, 50.0), (200, 10.0), (400, 300.0))]}
    assert not scaling_failures(gap), "a pair past a short size was not taken per doubling"
    # Fewer than three sizes is an error, whatever the times.
    for few in ([(100, {"parse": 50.0}), (200, {"parse": 100.0})], [(100, {"parse": 50.0})]):
        try:
            scaling_failures({"s": few})
            raise AssertionError(f"a shape with {len(few)} sizes was accepted")
        except ValueError:
            pass
    assert OPT_IN <= {name for name, _, _ in SHAPES}, OPT_IN
    # A shape of OPT_IN is measured only when taken (Codex review: without
    # a baseline it failed every run); checked with a shape made opt-in
    # here, as OPT_IN may be empty.
    saved = OPT_IN
    OPT_IN = OPT_IN | {"constant-p-splits"}
    try:
        assert not any(v[1] in OPT_IN for v in measured_variants())
        assert {v[0] for v in measured_variants({"constant-p-splits", "constant-p-splits [json]"})} == \
            {"constant-p-splits", "constant-p-splits [json]"}
    finally:
        OPT_IN = saved
    assert any(v[1] == "constant-p-splits" for v in measured_variants())
    assert all(len(sizes) >= MIN_SIZES for _, _, sizes in SHAPES), \
        [name for name, _, sizes in SHAPES if len(sizes) < MIN_SIZES]
    # Round by round (the review of PR #130): four rounds at 50, 120 and
    # 327 ms and a fifth at 44, 140 and 330 ms. The minima, 44, 120 and
    # 327, would give 2.73 at both pairs; the rounds give 2.4 at the first
    # pair four times and 3.18 once (a median of 2.4).
    def by_rounds(sizes, per_round):
        rows = [(n, {"parse": min(r[i] for r in per_round)}) for i, n in enumerate(sizes)]
        samples = [[{"parse": r[i]} for r in per_round] for i in range(len(sizes))]
        return {"s": rows}, {"s": samples}
    mock = [(50.0, 120.0, 327.0)] * 4 + [(44.0, 140.0, 330.0)]
    res, rnd = by_rounds((100, 200, 400), mock)
    assert scaling_failures(res), "the minima of the mock did not exceed the limit (test broken)"
    assert not scaling_failures(res, rnd), "one round's fast reading failed a passing doubling"
    # A shape whose pairs exceed the limit in most rounds fails, whatever
    # one round reads.
    slow = [(50.0, 140.0, 392.0)] * 4 + [(60.0, 100.0, 200.0)]
    res, rnd = by_rounds((100, 200, 400), slow)
    assert scaling_failures(res, rnd), "doublings over the limit in four rounds of five passed"
    # A quadratic phase fails, over three sizes, with one fast round.
    quad_r = [(30.0, 120.0, 480.0)] * 4 + [(30.0, 60.0, 120.0)]
    res, rnd = by_rounds((100, 200, 400), quad_r)
    assert scaling_failures(res, rnd), "a quadratic phase with one linear round passed"
    short = {"s": [(100, {"parse": 1.0}), (200, {"parse": 2.0}), (400, {"parse": 20.0})]}
    assert not scaling_failures(short), "a phase too short to measure was compared"
    # A phase a shape is for must be measured at three sizes at least.
    name = next(iter(COVERED))
    phase = sorted(COVERED[name])[0]
    for ts in ((3.0, 30.0, 101.0), (25.0, 50.0, 100.0)):
        one = {name: [(n, {phase: t}) for n, t in zip((100, 200, 400), ts)]}
        fails = scaling_failures(one)
        assert fails and "is not checked" in fails[0], f"a covered phase measurable at too few sizes passed: {ts}"
    three = {name: [(n, {p: t for p in COVERED[name]}) for n, t in ((100, 45.0), (200, 90.0),
                                                                    (400, 180.0))]}
    assert not scaling_failures(three), "a covered phase measured at three sizes failed"
    full = "".join(f"phase {p} 1.000 ms\n" for p in PHASES)
    assert set(parse_phases(full, PHASES)) == set(PHASES) - UNMEASURED
    for bad in (full.replace("phase elaborate 1.000 ms\n", ""),
                full + "phase lex 1.000 ms\n",
                full + "phase extra 1.000 ms\n",
                full.replace("phase parse 1.000 ms", "phase parse ms")):
        try:
            parse_phases(bad, PHASES)
            raise AssertionError(f"bad timing output accepted: {bad!r}")
        except ValueError:
            pass
    # A run of several units reports each unit's phases (summed), only
    # those it is allowed to repeat.
    two_units = "phase elaborate 1.000 ms\nphase elaborate 2.500 ms\nphase link 4.000 ms\nphase run 1.000 ms\n"
    assert parse_phases(two_units, LINK_PHASES, ("elaborate",)) == \
        {"elaborate": 3.5, "link": 4.0, "run": 1.0}
    try:
        parse_phases(two_units + "phase link 1.000 ms\n", LINK_PHASES, ("elaborate",))
        raise AssertionError("a repeated link phase was accepted")
    except ValueError:
        pass
    # Each shape of LINKED has several units, is run (EMIT) and is for its
    # link phase.
    for name, gen, sizes in SHAPES:
        if name in LINKED:
            assert len(gen(sizes[0])) >= 2 and "--run" in EMIT.get(name, []), name
            assert COVERED.get(name) == {"link"}, name
    cal = {"s": 100.0}
    def bfails(results, base):
        return baseline_failures(normalised(results, cal), base, long_phases(results))
    base = normalised(lin, cal)
    # The late quadratic that the scaling check passes (`turn2`) is 4 times
    # the baseline of the linear phase it was.
    lin4 = {"s": [(n, {"parse": 50.0 * n / 100}) for n in (100, 200, 400, 800)]}
    assert bfails(turn2, normalised(lin4, cal)), "the baseline check missed a late quadratic"
    slow = {"s": [(n, {"parse": 1.3 * t}) for n, ps in lin["s"] for t in ps.values()]}
    assert bfails(slow, base), "a 30% slowdown was not caught"
    ok = {"s": [(n, {"parse": 1.1 * t}) for n, ps in lin["s"] for t in ps.values()]}
    assert not bfails(ok, base), "a 10% slowdown was reported"
    assert bfails(lin, {}), "a shape without a baseline passed"
    assert not bfails(short, {}), "a phase too short to measure needed a baseline"
    # Every phase is recorded, short ones too.
    assert set(normalised(short, cal)["s"]) == {"parse"}, "a short phase was not recorded"
    # A phase over the floor now, recorded under it where the baseline was
    # taken: compared.
    small = normalised({"s": [(400, {"parse": 20.0})]}, cal)
    assert bfails({"s": [(400, {"parse": 45.0})]}, small), "a phase short in the baseline was not compared"
    assert not bfails({"s": [(400, {"parse": 24.0})]}, small), "a 20% slower phase was reported"
    # A phase missing from its shape's baseline is not compared.
    two = {"s": [(400, {"parse": 120.0, "lex": 80.0})]}
    assert not bfails(two, {"s": {"parse": 1.2}}), "a phase missing from the baseline failed"
    def mline(times, size=400):
        return "x " + measured_line(times, {k: [(size, {})] for k in times})
    merged = merge_measured([mline({"s": {"parse": 1.0, "lex": 2.0}}),
                             mline({"s": {"parse": 1.5}, "t": {}})], {"s": 400, "t": 400})
    assert merged == {"s": {"parse": 1.5, "lex": 2.0}, "t": {}}, merged
    # A log taken at another largest size, or before sizes were recorded,
    # is refused (Codex review of decision 75's change: a baseline taken
    # at 32000 was installed for a shape now measured up to 128000).
    for lines in ([mline({"s": {"parse": 1.0}}, size=200)], ['x measured: {"s": {"parse": 1.0}}']):
        try:
            merge_measured(lines, {"s": 400})
            raise AssertionError(f"a log at other sizes was accepted: {lines}")
        except ValueError:
            pass
    # A shape the current SHAPES do not have is not checked.
    assert merge_measured([mline({"gone": {"parse": 1.0}}, size=7)], {"s": 400}) == {"gone": {"parse": 1.0}}
    assert largest_sizes()["emit-c-pointer-function-chain"] == 256000
    f, fj, a, aj, b = "functions", "functions [json]", "array-lengths", "array-lengths [json]", "emit-c-members"
    old = {f: {"parse": 9.0}, fj: {"serialise": 9.0}, aj: {"serialise": 9.0}, b: {"parse": 9.0},
           "u": {"lex": 3.0}}
    logs = {f: {"parse": 1.0}, fj: {"serialise": 2.0}, aj: {"serialise": 3.0}, b: {"parse": 4.0},
            "u": {"lex": 5.0}}
    new = update_baseline(old, logs, ["functions"])
    assert new == {f: {"parse": 1.0}, fj: {"serialise": 2.0}, aj: {"serialise": 9.0},
                   b: {"parse": 9.0}, "u": {"lex": 3.0}}, new
    # The measured variants only: array-lengths is [json] only,
    # emit-c-members has no [json] variant.
    new = update_baseline(old, logs, [a, b])
    assert new[aj] == {"serialise": 3.0} and new[b] == {"parse": 4.0} and a not in new, new
    # A variant named as such is taken, and its size checked, as with its
    # shape's name (Codex review: `--shape='NAME [json]'` installed a log at
    # another size).
    assert picked_shapes(["wide-prototypes [json]"]) == {"wide-prototypes [json]"}
    assert picked_shapes(["wide-prototypes"]) == {"wide-prototypes", "wide-prototypes [json]"}
    # A shape of TYPED_JSON is measured with --emit=typed-json too, in its
    # serialise phase only (#660), and taken with its shape's name.
    acc = "atomic-compound-chains"
    assert TYPED_JSON <= {name for name, _, _ in SHAPES}, TYPED_JSON
    assert [v[4:] for v in variants() if v[0] == acc + " [typed-json]"] == [(["--emit=typed-json"], True)]
    assert picked_shapes([acc]) == {acc, acc + " [json]", acc + " [typed-json]"}
    wj = "wide-prototypes [json]"
    try:
        merge_measured([mline({wj: {"serialise": 1.0}}, size=256000)],
                       {k: v for k, v in largest_sizes().items() if k in picked_shapes([wj])})
        raise AssertionError("a [json] variant at another size was accepted")
    except ValueError:
        pass
    try:
        update_baseline(old, {"u": {}}, ["functions"])
        raise AssertionError("a shape missing from the logs was accepted")
    except ValueError:
        pass
    # One baseline per machine model, and the default for the others.
    log = ['t machine: CPU A, 4 processors', mline({"s": {"parse": 1.0}}),
           't machine: CPU B, 4 processors', mline({"s": {"parse": 1.4}}),
           mline({"s": {"parse": 1.2}})]
    by = measured_by_machine(log)
    assert sorted(by) == ["CPU A", "CPU B"] and len(by["CPU B"]) == 2, by
    file = with_default({m: merge_measured(ls, {"s": 400}) for m, ls in by.items()})
    def cmp(results, model):
        return compare_baseline(normalised(results, cal), file, model, long_phases(results))
    assert file["machines"]["CPU A"] == {"s": {"parse": 1.0}}, file
    assert file["default"] == {"s": {"parse": 1.4}}, file
    # A shape in "default" only (a new shape's baseline from a development
    # host) is kept when "default" is taken again; one a machine has is not.
    kept = with_default(file["machines"], {"n": {"parse": 2.0}, "s": {"parse": 9.0}})
    assert kept["default"] == {"s": {"parse": 1.4}, "n": {"parse": 2.0}}, kept
    # A slower model does not loosen another's baseline.
    assert cmp({"s": [(400, {"parse": 130.0})]}, "CPU A")[0], \
        "a 30% slowdown on one model passed against another model's baseline"
    assert cmp({"s": [(400, {"parse": 130.0})]}, "CPU B") == ([], []), \
        "a phase within a model's baseline was reported"
    # On a model without a baseline, the default's is not enforced (it was
    # measured on other models) but noted; a shape without any still fails.
    fails, notes = cmp({"s": [(400, {"parse": 200.0})]}, "CPU C")
    assert not fails and len(notes) == 1, (fails, notes)
    fails, notes = compare_baseline({"t": {"parse": 2.0}}, file, "CPU C", {"t": {"parse"}})
    assert fails and "has no baseline" in fails[0], fails
    # Per shape: a shape missing from this model's baseline is compared
    # with the default, not enforced.
    file2 = {"machines": {"CPU A": {"s": {"parse": 1.0}}}, "default": {"s": {"parse": 1.0}, "u": {"parse": 1.0}}}
    fails, notes = compare_baseline({"u": {"parse": 2.0}}, file2, "CPU A", {"u": {"parse"}})
    assert not fails and len(notes) == 1, (fails, notes)
    # Measuring again: every failure but a missing baseline (#585: a
    # phase measurable at too few sizes too), keeping the lower values.
    assert failing_shapes(["a: phase x is 1.30x the baseline", "b: has no baseline (x)",
                           "c: phase x takes 40 ms or more at 1 size(s) only, so its "
                           "scaling is not checked", "a [json]: doubling"]) == ["a", "a [json]", "c"]
    # The scaling retries (`remeasure_scaling`), with measurements given in
    # turn: a shape whose covered phase reaches MIN_MS at too few sizes is
    # measured again, and passes when a measurement passes; one that is
    # not checked, or superlinear, in every measurement is measured
    # REMEASURE times more, and fails; a passing shape is not measured
    # again, nor one that passed a retry.
    cname = next(iter(COVERED))
    def rows3(ts):
        return [(n, {p: t for p in COVERED[cname]}) for n, t in zip((100, 200, 400), ts)]
    short3, ok3, quad3 = (3.0, 30.0, 101.0), (45.0, 90.0, 180.0), (45.0, 180.0, 720.0)
    def retries(first, later):
        """The failures, and the shapes measured at each retry, when the
        shapes of `first` measure as `later[name][k]` at their k-th retry."""
        res = {name: rows3(ts) for name, ts in first.items()}
        rnd = {name: [[ps] for _, ps in rows] for name, rows in res.items()}
        asked, count = [], {}
        def again(names):
            asked.append(list(names))
            r = {}
            for name in names:
                k = count.get(name, 0); count[name] = k + 1
                r[name] = rows3(later[name][k])
            return r, {name: [[ps] for _, ps in rows] for name, rows in r.items()}
        return remeasure_scaling(res, rnd, again, log=lambda _: None), asked
    fails, asked = retries({cname: short3}, {cname: [short3, ok3]})
    assert not fails and asked == [[cname], [cname]], (fails, asked)
    fails, asked = retries({cname: short3, "p": ok3}, {cname: [short3] * REMEASURE})
    assert fails and all("is not checked" in f for f in fails) and asked == [[cname]] * REMEASURE, \
        (fails, asked)
    fails, asked = retries({"q": quad3}, {"q": [quad3] * REMEASURE})
    assert fails and all("every pair" in f for f in fails) and asked == [["q"]] * REMEASURE, \
        (fails, asked)
    fails, asked = retries({"q": quad3, cname: short3},
                           {"q": [ok3], cname: [short3, short3, ok3]})
    assert not fails and asked == [sorted(["q", cname]), [cname], [cname]], (fails, asked)
    fails, asked = retries({cname: ok3}, {})
    assert not fails and not asked, (fails, asked)
    assert keep_lower({"s": {"a": 2.0, "b": 1.0}}, {"s": {"a": 1.5, "b": 3.0}}) == \
        {"s": {"a": 1.5, "b": 1.0}}
    print("performance self-tests passed")


def picked_shapes(names):
    """The measured shapes (`variants`) of the SHAPES `names`, and the names
    not in SHAPES themselves (a measured variant such as `NAME [json]`, or a
    shape SHAPES no longer has): what `--from-logs --shape=` takes, both to
    check its sizes (`largest_sizes`) and to write it (`update_baseline`)."""
    known = {name for name, _, _ in SHAPES}
    return {shape for shape, name, *_ in variants() if name in names} | \
        {n for n in names if n not in known}


def update_baseline(old, merged, names):
    """`merged` (from `merge_measured`) for the shapes `picked_shapes(names)`,
    `old` for every other shape."""
    pick = picked_shapes(names)
    missing = sorted(pick - set(merged))
    if missing:
        raise ValueError("not in the logs: " + ", ".join(missing))
    new = {k: v for k, v in old.items() if k not in pick}
    new.update({k: v for k, v in merged.items() if k in pick})
    return new


def machine_model():
    """This machine's processor model (`model name` in /proc/cpuinfo), or
    MACHINE when set; "" when unknown."""
    if os.environ.get("MACHINE"):
        return os.environ["MACHINE"]
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return ""


def max_merge(a, b):
    """The largest value of each phase of `a` and `b`."""
    out = {name: dict(phases) for name, phases in a.items()}
    for name, phases in b.items():
        shape = out.setdefault(name, {})
        for phase, v in phases.items():
            shape[phase] = max(v, shape.get(phase, v))
    return out


def with_default(machines, old_default=None):
    """The baseline file of the per-machine baselines `machines`. A shape
    in no machine's baseline keeps its value in `old_default` (the file's
    "default" before): a new shape's baseline, taken on a development host,
    until CI's are added from its logs."""
    default = {}
    for base in machines.values():
        default = max_merge(default, base)
    for name, phases in (old_default or {}).items():
        default.setdefault(name, phases)
    return {"default": default, "machines": machines}


def old_default(path):
    """The "default" of the baseline file `path`, for the shapes measured
    now (`variants`; {} if it has none)."""
    try:
        with open(path) as f:
            default = json.load(f).get("default", {})
    except (OSError, ValueError):
        return {}
    shapes = {shape for shape, *_ in variants()}
    return {k: v for k, v in default.items() if k in shapes}


def measured_by_machine(lines):
    """The `measured:` lines of a log by machine model: each belongs to the
    last `machine: MODEL, N processors` line before it ("" if none)."""
    out = {}
    model = ""
    for line in lines:
        _, sep, rest = line.partition("machine: ")
        if sep:
            model = rest.strip().rsplit(",", 1)[0].strip()
        elif "measured: " in line:
            out.setdefault(model, []).append(line)
    return out


def largest_sizes():
    """The largest size of each measured shape (`variants`), at which its
    baseline is taken."""
    return {shape: sizes[-1] for shape, _, _, sizes, _, _ in variants()}


def measured_line(norm, results):
    """The `measured:` line: the normalised times `norm` and the size each
    was measured at (the largest of its shape in `results`), so that
    `merge_measured` can refuse a log taken at other sizes."""
    sizes = {name: rows[-1][0] for name, rows in results.items() if name in norm}
    return "measured: " + json.dumps({"sizes": sizes, "times": norm}, sort_keys=True)


def merge_measured(lines, largest=None):
    """The largest value of each phase over the `measured:` lines. With
    `largest` ({shape: size}, `largest_sizes`), a shape of it measured at
    another size, and a line that records no sizes (one printed before
    they were), are a ValueError: a baseline holds the times at the largest
    size, and one taken at a smaller size would be compared with times at
    the larger. Shapes not in `largest` are not checked."""
    base = {}
    for line in lines:
        _, sep, rest = line.partition("measured: ")
        if not sep:
            continue
        payload = json.loads(rest)
        if set(payload) == {"sizes", "times"}:
            sizes, times = payload["sizes"], payload["times"]
        elif largest is not None:
            raise ValueError("a measured: line records no sizes (printed before they were "
                             "recorded): its baselines cannot be checked against the shapes' sizes")
        else:
            sizes, times = {}, payload
        for name, phases in times.items():
            if largest is not None and name in largest and sizes.get(name) != largest[name]:
                raise ValueError(f"{name}: measured at size {sizes.get(name)}, but its largest "
                                 f"size is {largest[name]}: the log was taken at other sizes")
            shape = base.setdefault(name, {})
            for phase, v in phases.items():
                shape[phase] = max(v, shape.get(phase, v))
    return base


def failing_shapes(fails):
    """The shapes of the failure messages `fails` that measuring again can
    clear: every failure but a missing baseline (PLAN.md, Testing 11: a
    failing shape is measured again), a phase over the limit, and a phase
    a shape is for that reaches MIN_MS at too few sizes ("is not checked",
    which a measurement on a less loaded machine, or a burst of load, can
    change too)."""
    return sorted({msg.split(":")[0] for msg in fails if "has no baseline" not in msg})


def remeasure_scaling(results, rounds, measure_again, log=print):
    """The scaling failures (`scaling_failures`) after measuring the
    failing shapes (`failing_shapes`) again, up to REMEASURE times:
    `measure_again(names)` gives their new results and rounds (as
    `measure`'s), each measurement replacing the last (its rounds, not its
    minima merged with the last's, which would keep an outlying reading
    across retries), so that a shape fails only if every measurement of it
    fails. A shape that passes is not measured again; so the cost is at
    most REMEASURE measurements of each failing shape. `results` and
    `rounds` are updated in place."""
    sfails = scaling_failures(results, rounds)
    for k in range(REMEASURE):
        again = failing_shapes(sfails)
        if not again:
            break
        log(f"re-measuring for scaling ({k + 1}/{REMEASURE}) " + ", ".join(again))
        r2, rounds2 = measure_again(again)
        for name in again:
            results[name], rounds[name] = r2[name], rounds2[name]
        sfails = scaling_failures(results, rounds)
    return sfails


def keep_lower(norm, norm2):
    """The lower of two normalised measurements of each phase."""
    return {name: {ph: min(v, norm2.get(name, {}).get(ph, v)) for ph, v in phases.items()}
            for name, phases in norm.items()}


def compare_baseline(norm, baseline, model, long):
    """The baseline failures, enforced, and notes, not enforced. A shape in
    this machine model's baseline is compared with it. Any other shape is
    compared with "default" (a value per phase taken on other processor
    models, which does not fit this one: EPYC 7763 runners take 1.3 to 1.4
    times the default's calibration units for phases nobody changed), and
    its slowdowns are only noted; a shape with no baseline at all fails."""
    own = baseline.get("machines", {}).get(model, {})
    fails = baseline_failures({s: v for s, v in norm.items() if s in own}, own, long)
    rest = baseline_failures({s: v for s, v in norm.items() if s not in own},
                             baseline.get("default", {}), long)
    fails += [msg for msg in rest if "has no baseline" in msg]
    notes = [msg + " (default baseline, not this machine's)" for msg in rest
             if "has no baseline" not in msg]
    return fails, notes


def main():
    args = sys.argv[1:]
    if "--self-test" in args:
        self_test()
        return
    if args[:1] == ["--from-logs"]:
        names = [a[len("--shape="):] for a in args[2:] if a.startswith("--shape=")]
        logs = [a for a in args[2:] if not a.startswith("--shape=")]
        by = {}
        for log in logs:
            with open(log, errors="replace") as f:
                for model, ls in measured_by_machine(f.readlines()).items():
                    by.setdefault(model, []).extend(ls)
        by.pop("", None)
        if not by:
            sys.exit("no measured: line after a machine: line in the logs")
        # Parsed before BASELINE is opened for writing, so that a bad log
        # leaves it be.
        # With --shape=, only the shapes taken are checked against their
        # sizes: a log measured before other shapes were resized still
        # gives the shapes that were not.
        largest = largest_sizes()
        if names:
            taken = picked_shapes(names)
            largest = {k: v for k, v in largest.items() if k in taken}
        try:
            machines = {m: merge_measured(ls, largest) for m, ls in by.items()}
        except ValueError as e:
            sys.exit(str(e))
        if names:
            with open(args[1]) as f:
                old = json.load(f).get("machines", {})
            try:
                machines = {m: update_baseline(old.get(m, {}), machines[m], names) for m in machines} | \
                    {m: b for m, b in old.items() if m not in machines}
            except ValueError as e:
                sys.exit(str(e))
        keep = old_default(args[1])
        with open(args[1], "w") as f:
            json.dump(with_default(machines, keep), f, indent=2, sort_keys=True)
            f.write("\n")
        print(f"wrote {args[1]} from {sum(len(ls) for ls in by.values())} runs on "
              f"{len(by)} machine models")
        return
    few = [name for name, _, sizes in SHAPES if len(sizes) < MIN_SIZES]
    if few:
        sys.exit(f"shapes with fewer than {MIN_SIZES} sizes: {few}")
    exe, baseline_path = args[0], args[1]
    shapes = [a[len("--shape="):] for a in args[2:] if a.startswith("--shape=")]
    only = None
    if shapes:
        if "--update" in args:
            sys.exit("--shape= measures some shapes only: it cannot --update the baseline")
        known = {n for _, n, _, _, _, _ in variants()}
        if not set(shapes) <= known:
            sys.exit(f"unknown shapes: {sorted(set(shapes) - known)}")
        only = {v for v, n, _, _, _, _ in variants() if n in shapes}
    with tempfile.TemporaryDirectory() as tmp:
        # (Each shape's times are printed as it is measured.)
        results, cals, rounds = measure(exe, tmp, only=only, progress=report)
        norm = normalised(results, cals)
        long = long_phases(results)
        model = machine_model()
        if "--update" in args:
            try:
                with open(baseline_path) as f:
                    machines = json.load(f).get("machines", {})
            except (OSError, ValueError):
                machines = {}
            machines[model] = norm
            keep = old_default(baseline_path)
            with open(baseline_path, "w") as f:
                json.dump(with_default(machines, keep), f, indent=2, sort_keys=True)
                f.write("\n")
            print(f"wrote {baseline_path} for {model!r}")
            return
        with open(baseline_path) as f:
            baseline = json.load(f)
        own = baseline.get("machines", {}).get(model, {})
        print(f"baseline: {model if own else 'none'} for this machine "
              f"({len(own)} shapes; \"default\", not enforced, for the others)")
        fails, notes = compare_baseline(norm, baseline, model, long)
        # A slowdown must persist: measure the largest size of the shapes
        # concerned again (with the calibration, alternately), up to
        # REMEASURE times, keeping the faster time of each phase, so that a
        # burst of load on a shared machine does not fail. (A missing
        # baseline stays missing.)
        for k in range(REMEASURE):
            again = failing_shapes(fails)
            if not again:
                break
            print(f"re-measuring ({k + 1}/{REMEASURE}) " + ", ".join(again))
            r2, c2, _ = measure(exe, tmp, only=again, largest_only=True)
            norm = keep_lower(norm, normalised(r2, c2))
            fails, notes = compare_baseline(norm, baseline, model, long)
        # The times the verdict used (after any re-measuring), printed so
        # that a baseline can be taken from a CI log.
        print(measured_line(norm, results))
        # The baseline was measured on CI runners, so it is enforced there
        # (or when CFRONTEND_PERF_STRICT is set); elsewhere, a slowdown is
        # only reported. A busy shared machine slows the frontend's
        # memory-bound work much more than the calibration workload.
        strict = bool(os.environ.get("CI") or os.environ.get("CFRONTEND_PERF_STRICT"))
        if not strict:
            notes += [msg + " (not enforced outside CI)" for msg in fails]
            fails = []
        # Superlinear growth, and a phase measurable at too few sizes, must
        # persist too: the shapes concerned are measured again, up to
        # REMEASURE times (`remeasure_scaling`).
        def again(names):
            r2, _, rounds2 = measure(exe, tmp, only=set(names))
            return r2, rounds2
        sfails = remeasure_scaling(results, rounds, again)
    for msg in notes:
        print("note: " + msg)
    fails = sfails + fails
    for msg in fails:
        print("FAIL " + msg)
    if fails:
        sys.exit(1)
    print("performance and scaling: ok")

if __name__ == "__main__":
    main()
