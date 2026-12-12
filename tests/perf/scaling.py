# Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Performance and scaling tests (PLAN.md, Testing 11).

For each input shape, generate inputs of doubling size, run
`lean-cfront --time-phases` on each (best of several runs) and check the
following. Each input is run twice: with the default `--emit=summary`,
measuring every phase, and with `--emit=json`, measuring the `serialise`
phase only (the JSON encoder), as the shape `NAME [json]`.

  * scaling: doubling the input multiplies no phase's time by more than
    2.5 (fitted over the sizes whose time is long enough to measure);
  * baseline: at the largest size, no phase is more than 25% slower than the
    stored baseline (enforced in CI, where the baseline is measured). Times are divided by the time of a fixed calibration
    workload (`lean-cfront --calibrate=N`) measured in the same run, so the
    baseline does not depend on the speed of the machine.

Usage: scaling.py EXE BASELINE [--update] [--self-test]
  --update     write the measured values to BASELINE instead of comparing
  --self-test  check that a quadratic phase and a slowed phase are caught
"""
import json
import math
import os
import subprocess
import sys
import tempfile

RUNS = 3
# Smaller times are too noisy for the checks. Small inputs also fit in the
# processor's caches, which makes the step to inputs that do not look
# superlinear; the sizes below are chosen so that most measured points are
# past it.
MIN_MS = 40.0
DOUBLING_LIMIT = 2.5
BASELINE_LIMIT = 1.25
CALIBRATION_N = 300000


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


SHAPES = [
    # name, generator, sizes (doubling)
    ("functions", gen_functions, [1000, 2000, 4000, 8000]),
    ("typedef-shadowing", gen_typedef_shadowing, [60, 120, 240, 480]),
    ("sparse-init", gen_sparse_init, [4000, 8000, 16000, 32000]),
    ("declarations", gen_declarations, [2000, 4000, 8000, 16000]),
    ("switch", gen_switch, [10000, 20000, 40000, 80000]),
    ("strings", gen_strings, [32768, 65536, 131072, 262144]),
    ("expressions", gen_expressions, [500, 1000, 2000, 4000]),
]


def parse_phases(stderr):
    phases = {}
    for line in stderr.splitlines():
        parts = line.split()
        # The external preprocessor (the host's cc) is not ours to measure.
        if len(parts) == 4 and parts[0] == "phase" and parts[3] == "ms" \
                and parts[1] != "preprocess":
            phases[parts[1]] = float(parts[2])
    return phases


def run_best(cmd, runs=RUNS):
    """Run `cmd` `runs` times; return the minimum time of each phase."""
    best = {}
    for _ in range(runs):
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit(f"command failed ({r.returncode}): {' '.join(cmd)}\n{r.stderr[:2000]}")
        for k, v in parse_phases(r.stderr).items():
            best[k] = min(v, best.get(k, v))
    return best


def calibrate(exe, runs=RUNS):
    return run_best([exe, f"--calibrate={CALIBRATION_N}"], runs)["calibrate"]


def measure_largest(exe, path, runs=RUNS, extra=()):
    """The phase times of `path` and the calibration time, measured
    alternately so that a change in the machine's load affects both."""
    best, cal = {}, None
    for _ in range(runs):
        c = calibrate(exe, runs=1)
        cal = c if cal is None else min(cal, c)
        for k, v in run_best([exe, "--time-phases", *extra, "-o", os.devnull, path], runs=1).items():
            best[k] = min(v, best.get(k, v))
    return best, cal


def measure(exe, tmp, only=None):
    """Return {shape: [(size, {phase: ms})]} and {shape: calibration ms}.
    The largest size of each shape is measured alternately with the
    calibration workload (see `measure_largest`). Each shape is measured
    twice: as NAME with the default output, and as NAME [json] with
    --emit=json, keeping phase serialise (the JSON encoder) only. `only`
    restricts the measurement to the shapes it names."""
    results, cals = {}, {}
    for name, gen, sizes in SHAPES:
        json_name = name + " [json]"
        for n in sizes:
            with open(os.path.join(tmp, f"{name}-{n}.c"), "w") as f:
                f.write(gen(n))
        for shape, extra in ((name, []), (json_name, ["--emit=json"])):
            if only is not None and shape not in only:
                continue
            rows = []
            for i, n in enumerate(sizes):
                path = os.path.join(tmp, f"{name}-{n}.c")
                if i + 1 < len(sizes):
                    ps = run_best([exe, "--time-phases", *extra, "-o", os.devnull, path])
                else:
                    ps, cals[shape] = measure_largest(exe, path, extra=extra)
                if extra:
                    ps = {"serialise": ps["serialise"]}
                rows.append((n, ps))
            results[shape] = rows
    return results, cals


def growth(points):
    """The factor by which doubling the size multiplies the time: 2 to the
    slope of the least-squares line through (log size, log time). Fitting
    every size, rather than comparing neighbours, keeps one noisy
    measurement from deciding the result."""
    xs = [math.log2(n) for n, _ in points]
    ys = [math.log2(t) for _, t in points]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    slope = (sum((x - mx) * (y - my) for x, y in zip(xs, ys))
             / sum((x - mx) ** 2 for x in xs))
    return 2 ** slope


def scaling_failures(results):
    fails = []
    for name, rows in results.items():
        for phase in rows[-1][1]:
            # Sizes whose time is too short to measure are left out.
            points = [(n, ps[phase]) for n, ps in rows if ps.get(phase, 0) >= MIN_MS]
            if len(points) < 2:
                continue
            g = growth(points)
            if g > DOUBLING_LIMIT:
                shown = ", ".join(f"{t:.1f} ms at {n}" for n, t in points)
                fails.append(f"{name}: doubling the input multiplies phase {phase}'s "
                             f"time by {g:.2f} ({shown})")
    return fails


def normalised(results, cals):
    """Phase times at the largest size of each shape, divided by the
    calibration time measured with them; phases too short to measure are
    left out."""
    return {name: {phase: t / cals[name] for phase, t in rows[-1][1].items() if t >= MIN_MS}
            for name, rows in results.items()}


def baseline_failures(norm, base):
    fails = []
    for name, phases in norm.items():
        for phase, v in phases.items():
            b = base.get(name, {}).get(phase)
            if b is not None and v > b * BASELINE_LIMIT:
                fails.append(f"{name}: phase {phase} is {v / b:.2f}x the baseline "
                             f"({v:.3f} vs {b:.3f} calibration units)")
    return fails


def report(results, cals):
    for name, rows in results.items():
        phases = sorted({p for _, ps in rows for p in ps},
                        key=["lex", "parse", "elaborate", "check",
                             "serialise"].index)
        print(f"{name} (calibration {cals[name]:.1f} ms):")
        print("  " + "size".rjust(8) + "".join(p.rjust(12) for p in phases))
        for n, ps in rows:
            print("  " + str(n).rjust(8) + "".join(f"{ps.get(p, 0):12.1f}" for p in phases))


def self_test():
    """The checks must catch a quadratic phase and a slowed phase."""
    quad = {"s": [(n, {"parse": 30.0 * (n / 100) ** 2}) for n in (100, 200, 400)]}
    lin = {"s": [(n, {"parse": 30.0 * n / 100}) for n in (100, 200, 400)]}
    assert scaling_failures(quad), "a quadratic phase was not caught"
    assert not scaling_failures(lin), "a linear phase was reported"
    n15 = {"s": [(n, {"parse": 30.0 * (n / 100) ** 1.5}) for n in (100, 200, 400, 800)]}
    assert scaling_failures(n15), "an n^1.5 phase was not caught"
    noisy = {"s": [(100, {"parse": 30.0}), (200, {"parse": 80.0}), (400, {"parse": 120.0}),
                   (800, {"parse": 240.0})]}
    assert not scaling_failures(noisy), "one noisy measurement failed a linear phase"
    short = {"s": [(100, {"parse": 1.0}), (200, {"parse": 20.0})]}
    assert not scaling_failures(short), "a phase too short to measure was compared"
    base = normalised(lin, {"s": 100.0})
    slow = {"s": [(n, {"parse": 1.3 * t}) for n, ps in lin["s"] for t in ps.values()]}
    assert baseline_failures(normalised(slow, {"s": 100.0}), base), "a 30% slowdown was not caught"
    ok = {"s": [(n, {"parse": 1.1 * t}) for n, ps in lin["s"] for t in ps.values()]}
    assert not baseline_failures(normalised(ok, {"s": 100.0}), base), "a 10% slowdown was reported"
    print("performance self-tests passed")


def main():
    args = sys.argv[1:]
    if "--self-test" in args:
        self_test()
        return
    exe, baseline_path = args[0], args[1]
    with tempfile.TemporaryDirectory() as tmp:
        results, cals = measure(exe, tmp)
        report(results, cals)
        norm = normalised(results, cals)
        if "--update" in args:
            with open(baseline_path, "w") as f:
                json.dump(norm, f, indent=2, sort_keys=True)
                f.write("\n")
            print(f"wrote {baseline_path}")
            return
        # Printed so that a baseline can be taken from a CI log.
        print("measured: " + json.dumps(norm, sort_keys=True))
        with open(baseline_path) as f:
            base = json.load(f)
        fails = baseline_failures(norm, base)
        if fails:
            # A slowdown must persist: measure the shapes concerned again,
            # so that a burst of load on a shared machine does not fail.
            again = sorted({msg.split(":")[0] for msg in fails})
            print("re-measuring " + ", ".join(again))
            r2, c2 = measure(exe, tmp, only=again)
            n2 = normalised(r2, c2)
            for name in again:
                for phase in norm[name]:
                    if phase in n2.get(name, {}):
                        norm[name][phase] = min(norm[name][phase], n2[name][phase])
            fails = baseline_failures(norm, base)
    # The baseline was measured on a CI runner, so it is enforced there (or
    # when LCF_PERF_STRICT is set); elsewhere, a slowdown is only reported.
    # A busy shared machine slows the frontend's memory-bound work much more
    # than the calibration workload.
    strict = bool(os.environ.get("CI") or os.environ.get("LCF_PERF_STRICT"))
    if not strict:
        for msg in fails:
            print("note (not enforced outside CI): " + msg)
        fails = []
    fails = scaling_failures(results) + fails
    for msg in fails:
        print("FAIL " + msg)
    if fails:
        sys.exit(1)
    print("performance and scaling: ok")


if __name__ == "__main__":
    main()
