# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""The configurations the suites run a corpus file in (tests/staged/run.sh, #501).

Run as `python3 -I configs.py CROOT TARGET KEY`, KEY a corpus file's path
from the corpus root CROOT (`tests/...`) and TARGET `x86_64-linux` (the
default target) or `aarch64-linux` (the second). It prints, one a line, each
configuration in which some suite elaborates the file through lean-cfront:
the dialect and then the flags, separated by tabs, in the order the suite
gives them. tests/staged/run.sh runs the file in each (in the file's
directory, on its name), and records each whose options are not those of the
file's base configuration (its STAGED_FLAG_TABLE run, the entry `PATH`) as
the entry `PATH@OPTS`.

A configuration is the dialect (gnu17, lean-cfront's default, where a suite
gives none) and the flags that can change what is elaborated. Not part of
one, as for the base configuration: the target (the oracle has two, below),
the host compiler (--cc), the preprocessor (--cpp), -w (which only removes
warnings) and the output (--emit=..., --run: every one of them elaborates
the same program; the runs that do not elaborate, --emit=parse,
--emit=parse-roundtrip, --emit=reconstruct, -E and --print-cpp-command, are
not configurations).

Each configuration is recorded on both targets, as the base configuration
is (the oracle's second target runs the whole corpus, whatever suites run
there), except, on the default target only: those with
--target=x86_64-linux-ldbl64 or -mlong-double-64 (the second target refuses
both), those of tests/profile/ok with --reject=all (as the base rule
`native`: on aarch64-linux, <signal.h> needs __int128) and those with the
Lean toolchain's headers (as the base rule `lean`). The flag -I@LEANINC@ is
that directory, as in STAGED_FLAG_TABLE.

The rules below are the suites', each with the script (or Lean test) that
gives it; a suite's change to the dialect or the flags it gives a corpus
file is made here too. Every suite was read for them (#501). Left out, and
why:
  - Generated inputs (tests/headers, tests/floatlit, tests/perf,
    tests/robustness, tests/generators, the --emit=c outputs that suites
    elaborate again, the derived inputs of the fuzzer): not corpus files.
  - The embed fixture's pinned environment, which is the base
    configuration (`manifest`); cpp/agree.sh's run of it, from the
    repository's root without the manifest's roots, is below.
  - tests/cpp/agree.sh's runs of cpp-agree with --host-queries (the host
    compiler's answers to __has_attribute and the like): no lean-cfront
    configuration gives them.
  - The real code, whose other configurations (sqlite3.c's under
    --reject=atomics, and SQLite's and Lua's units as tests/cpp/agree.sh
    elaborates them) tests/realcode/run.sh hashes itself
    (`staged_hash_config`).
"""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
ALL_DIALECTS = ["c11", "c17", "c23", "gnu11", "gnu17", "gnu23"]
LDBL64 = "--target=x86_64-linux-ldbl64"


def profile_classes():
    """tests/profile/run.sh's ALL, the classes a profile can reject, in order."""
    try:
        with open(os.path.join(ROOT, "tests/profile/run.sh"), encoding="latin-1") as f:
            m = re.search(r'^ALL="([^"]*)"', f.read(), re.M)
    except OSError:
        m = None
    if not m:
        sys.exit("configs.py: no ALL list in tests/profile/run.sh")
    return m.group(1).split()


def api_classes(key):
    """The classes Api.lean's profile completeness test finds in KEY and
    elaborates it again rejecting, one at a time, as
    tests/staged/profile-classes.txt lists them (the test checks the list,
    on the host it was written on)."""
    try:
        with open(os.path.join(ROOT, "tests/staged/profile-classes.txt"), encoding="utf-8") as f:
            for line in f:
                if line.startswith("#"):
                    continue
                k, _, cs = line.rstrip("\n").partition(" ")
                if k == key:
                    return cs.split(",")
    except OSError:
        sys.exit("configs.py: no tests/staged/profile-classes.txt")
    return []


def sed1(pattern, line):
    """`sed -n 's|PATTERN|\\1|p'` on one line: the group, or None."""
    m = re.match(pattern, line)
    return m.group(1) if m else None


def configs(key, text, target):
    lines = text.split("\n")
    l1 = lines[0]
    l12 = "\n".join(lines[:2])
    d, base = os.path.dirname(key), os.path.basename(key)
    native = target == "x86_64-linux"
    out = []

    def add(std, *flags, only_native=False):
        if only_native and not native:
            return
        out.append([std or "gnu17", *flags])

    def under(*dirs):
        return d in dirs

    # The dialect rules.
    # `lean-cfront: -std=STD` on the first line (sed's greedy `.*`: the last).
    lc = sed1(r".*lean-cfront: -std=([a-z0-9]*)", l1) or "gnu17"
    # `-std=STD` anywhere on the first line, the last (an `expect:` line's).
    last = sed1(r".*-std=([a-z0-9]*)", l1) or "gnu17"
    # The first `-std=STD` of the first line (grep -o | head -1).
    m = re.search(r"-std=([a-z0-9]*)", l1)
    first = m.group(1) if m else None
    # A `/* dialects: STD ... */` line: all its dialects, or the first.
    dl = next((m.group(1) for m in (re.match(r"/\* dialects: (.*) \*/$", x) for x in lines) if m), None)
    dall = dl.split() if dl is not None else None
    dfirst = next((m.group(1) for m in (re.match(r"/\* dialects: ([a-z0-9]*).*\*/$", x) for x in lines) if m),
                  None)
    word1 = " -fpermissive " in " " + l1 + " "
    perm1 = ["-fpermissive"] if word1 else []
    lean = "<lean/lean.h>" in text

    # tests/profile/run.sh: fail/*.c with --reject= the class of its
    # `expect:` line, with --reject=all, with no profile, and with every
    # other class (and those of also=) rejected; fail/long-double*.c also on
    # x86_64-linux-ldbl64 (with --reject=long-double, all, and none); ok/*.c
    # under --reject=all in gnu17, c11 (but with a case range, `...`) and
    # gnu23, and on x86_64-linux-ldbl64.
    if under("tests/profile/fail"):
        pid = sed1(r".*expect: (profile\.[a-z0-9-]*)", l1)
        if pid:
            cls = pid[len("profile."):]
            also = (sed1(r".* also=([a-z0-9,-]*)", l1) or "").split(",")
            others = ",".join(c for c in profile_classes() if c != cls and c not in also)
            for rej in (cls, "all"):
                add(last, "--reject=" + rej)
            add(last)
            add(last, "--reject=" + others)
            if base.startswith("long-double"):
                for rej in ("long-double", "all"):
                    add("gnu17", LDBL64, "--reject=" + rej, only_native=True)
                add("gnu17", LDBL64, only_native=True)
    if under("tests/profile/ok"):
        for std in ("gnu17", "c11", "gnu23"):
            if std == "c11" and "..." in text:
                continue
            add(std, "--reject=all", only_native=True)
        add("gnu17", LDBL64, "--reject=all", only_native=True)
        # tests/ldbl128/run.sh (aarch64-linux): headers.c under
        # --reject=long-double.
        if base == "headers.c":
            add("gnu17", "--reject=long-double")

    # tests/interp/run.sh: the dialect of `lean-cfront: -std=`; progs (and
    # tests/emitc/progs), ub and unsupported with --no-check and
    # --minimal-math when the first two lines name them (`feflags`); the
    # others without; multi/*/ units in gnu17, the programs that are not
    # expect-ub also with --erase-enums.
    fe2 = [x for x in ("--no-check", "--minimal-math") if x in l12]
    if under("tests/interp/progs", "tests/emitc/progs", "tests/interp/ub", "tests/interp/unsupported"):
        add(lc, *fe2)
    if under("tests/interp/fenvemit", "tests/interp/listorder", "tests/interp/floating",
             "tests/interp/constfold"):
        add(lc)
    if os.path.dirname(d) == "tests/interp/multi":
        add("gnu17")
        if not os.path.exists(os.path.join(sys.argv[1], d, "expect-ub")):
            add("gnu17", "--erase-enums")

    # tests/emitc/run.sh: tests/emitc/progs, tests/elab/ok and
    # tests/interp/progs in the dialect of `lean-cfront: -std=`, with
    # --no-check and --minimal-math when the first line names them; the
    # layout and static data cross-checks through a wrapper that gives
    # only --no-check (and crosscheck.py -fcommon, from the first line);
    # tests/emitc/multi's units in gnu17. tests/emitc/ubsan.sh: the
    # `emitc-ubsan` programs in gnu17, without flags.
    if under("tests/emitc/progs", "tests/elab/ok", "tests/interp/progs"):
        add(lc, *[x for x in ("--no-check", "--minimal-math") if x in l1])
        nc = ["--no-check"] if "--no-check" in l1 else []
        add(lc, *nc)
        add(lc, *nc, *(["-fcommon"] if "-fcommon" in l1 else []))
        if under("tests/emitc/progs") and "emitc-ubsan" in l1:
            add("gnu17")
    if os.path.dirname(d) == "tests/emitc/multi":
        add("gnu17")

    # tests/elementwise/run.sh and tests/cpp/agree.sh (1b, 5): the programs
    # in gnu17, with --elementwise-builtins and without it, with the Lean
    # toolchain's headers for one that includes lean.h (on the default
    # target only).
    # And tests/cpp/agree.sh (1b, 5), where the toolchain is installed,
    # gives every program that directory, on the default target only.
    if under("tests/elementwise/progs"):
        inc = ["-I@LEANINC@"] if lean else []
        add("gnu17", "--elementwise-builtins", *inc, only_native=lean)
        add("gnu17", *inc, only_native=lean)
        add("gnu17", "--elementwise-builtins", "-I@LEANINC@", only_native=True)
        add("gnu17", "-I@LEANINC@", only_native=True)

    # tests/asm/run.sh and tests/integration/run.sh: gnu17, no flags.
    if under("tests/asm/x86_64-linux", "tests/asm/aarch64-linux", "tests/asm/x86_64-linux/fail",
             "tests/asm/aarch64-linux/fail") or os.path.dirname(d) == "tests/integration":
        add("gnu17")

    # tests/ldbl64/run.sh: its files with -mlong-double-64 (arith.c also
    # with --target=x86_64-linux-ldbl64, and progs/*.c through the
    # cross-checks' wrapper); minimal_math_nan.c and minimal_math.c with
    # -mlong-double-64 --minimal-math, nan_bytes.c with -mlong-double-64;
    # and tests/layout/run.sh and tests/staticdata/run.sh again, on
    # x86_64-linux-ldbl64 (their cross-checks: below).
    if key.startswith("tests/ldbl64/"):
        add("gnu17", "-mlong-double-64", only_native=True)
        if under("tests/ldbl64/progs"):
            add("gnu17", LDBL64, only_native=True)
    if key in ("tests/emitc/progs/minimal_math_nan.c", "tests/interp/progs/minimal_math.c"):
        add("gnu17", "-mlong-double-64", "--minimal-math", only_native=True)
    if key == "tests/interp/progs/nan_bytes.c":
        add("gnu17", "-mlong-double-64", only_native=True)

    # tests/ldbl128/run.sh (aarch64-linux): gnu17, no flags.
    if key.startswith("tests/ldbl128/"):
        add("gnu17")

    # tests/aarch64/run.sh's complex_interp: these programs in gnu17, with
    # --minimal-math when the first two lines name it; roundtrip.sh: as
    # tests/interp/run.sh's progs (above).
    if (under("tests/interp/progs") and (base.startswith(("complex_", "fenv_")) or
                                          base in ("nan_bytes.c", "minimal_math.c"))
            or key == "tests/emitc/progs/minimal_math_nan.c"):
        add("gnu17", *(["--minimal-math"] if "--minimal-math" in l12 else []))

    # tests/cpp/agree.sh (1, 5): every corpus file but tests/elementwise's,
    # in the dialect of the first line's last -std=, without flags.
    if not key.startswith("tests/elementwise/"):
        add(last)

    # tests/elab/run.sh: ok/*.c in the dialect of `lean-cfront: -std=`;
    # fail/*.c and warn/*.c in the expect line's, with its -fpermissive (a
    # word); the locals check: every corpus file but those it excludes, in
    # the first line's first -std=, or the first dialect of a `dialects:`
    # line, with -fpermissive (that word, or tests/json/permissive),
    # -mlong-double-64 (tests/ldbl64) and --elementwise-builtins
    # (tests/elementwise).
    if under("tests/elab/ok"):
        add(lc)
    if under("tests/elab/fail", "tests/elab/warn"):
        add(last, *perm1)
    if not (key.startswith("tests/embed/fixture/") or key in
            ("tests/parse/ok/c23.c", "tests/elementwise/progs/lean_h.c",
             "tests/aarch64/guest_preload.c")):
        fl = list(perm1)
        if "/permissive/" in "/" + key:
            fl.append("-fpermissive")
        if key.startswith("tests/ldbl64/"):
            fl.append("-mlong-double-64")
        if key.startswith("tests/elementwise/"):
            fl.append("--elementwise-builtins")
        add(first or dfirst, *fl, only_native="-mlong-double-64" in fl)

    # tests/json/run.sh: tests/json, tests/elab/ok, tests/layout,
    # tests/staticdata, tests/cli/jumps.c, tests/interp/progs,
    # tests/emitc/progs and tests/emitc/multi's units in each dialect of a
    # `dialects:` line, or that of `lean-cfront: -std=`, or gnu17, without
    # flags; tests/json/permissive with -fpermissive; tests/elab/fail as
    # tests/elab/run.sh (above).
    if (under("tests/json", "tests/elab/ok", "tests/layout", "tests/staticdata", "tests/interp/progs",
              "tests/emitc/progs") or key == "tests/cli/jumps.c"
            or os.path.dirname(d) == "tests/emitc/multi"):
        for std in dall or [lc]:
            add(std)
    if under("tests/json/permissive"):
        add("gnu17", "-fpermissive")

    # tests/layout/run.sh (and again on x86_64-linux-ldbl64, from
    # tests/ldbl64/run.sh): tests/layout, tests/parse/ok and tests/elab/ok
    # but parse/ok/c23.c, in each dialect of a `dialects:` line, or that of
    # `lean-cfront: -std=`, or gnu17 for parse/ok and elab/ok, or every
    # dialect; a file named c23.c only in c23 and gnu23.
    if under("tests/layout", "tests/parse/ok", "tests/elab/ok") and key != "tests/parse/ok/c23.c":
        ds = dall
        if ds is None:
            s = sed1(r".*lean-cfront: -std=([a-z0-9]*)", l1)
            ds = [s] if s else (["gnu17"] if not under("tests/layout") else ALL_DIALECTS)
        for std in ds:
            if base == "c23.c" and std not in ("c23", "gnu23"):
                continue
            add(std)
            add(std, LDBL64, only_native=True)

    # tests/staticdata/run.sh (and again on x86_64-linux-ldbl64): every
    # file in gnu17 and gnu23, with -fcommon when the first line names it
    # (crosscheck.py, and the JSON round trip).
    if under("tests/staticdata"):
        fc = ["-fcommon"] if "-fcommon" in l1 else []
        for std in ("gnu17", "gnu23"):
            add(std, *fc)
            add(std, LDBL64, *fc, only_native=True)

    # tests/determinism/run.sh: tests/elab/ok, tests/staticdata,
    # tests/layout and tests/cli in the dialect of `lean-cfront: -std=`, or
    # the first of a `dialects:` line, or gnu17, without flags.
    if under("tests/elab/ok", "tests/staticdata", "tests/layout", "tests/cli"):
        add(sed1(r".*lean-cfront: -std=([a-z0-9]*)", l1) or dfirst)

    # tests/cli/run.sh: the files it names, in the dialects it gives them;
    # tests/cli/noreturn in the first line's -std=.
    cli = {
        "tests/elab/ok/c17-defects.c": ["c11"],
        "tests/elab/fail/c23-true-c17.c": ["c17"],
        "tests/elab/fail/pragma-fenv-access-placement.c": ["gnu17"],
        "tests/elab/fail/pragma-fenv-access-statement.c": ["gnu17"],
        "tests/elab/fail/pragma-fenv-round.c": ["c23"],
        "tests/elab/fail/pragma-fenv-round-c17.c": ["gnu17"],
        "tests/elab/ok/pragma-stdc.c": ["c23"],
        "tests/elab/ok/pragma-fenv-access.c": ["gnu17"],
        "tests/elab/ok/non-utf8-comments.c": ["gnu17"],
        "tests/elab/ok/non-utf8-not-output.c": ["gnu17"],
        "tests/elab/fail/non-utf8-header.c": ["gnu17"],
        "tests/cli/jumps.c": ["gnu17"],
        "tests/cli/overflow.c": ["gnu17"],
        "tests/cli/jumps_vla.c": ["gnu17"],
        "tests/staticdata/fcommon.c": ["gnu17", "-fcommon"],
    }
    if key in cli:
        add(*cli[key])
    if d == "tests/emitc/multi/opaque_choice":
        add("gnu17")
    if under("tests/cli/noreturn"):
        add(last)

    # tests/LeanCFrontendTests: Api.lean's profile completeness test, in
    # the dialect of `lean-cfront: -std=`, without flags and then rejecting
    # each class it finds, one at a time (tests/staged/profile-classes.txt,
    # which depends on the output: the test checks it);
    # TypedSource.lean's tests/elab/warn and tests/staticdata (gnu17, no
    # flags); Integration.lean's units (gnu17).
    if under("tests/elab/ok", "tests/emitc/progs", "tests/profile/fail"):
        add(lc)
        for c in api_classes(key):
            add(lc, "--reject=" + c)
    if under("tests/elab/warn", "tests/staticdata"):
        add("gnu17")

    # tests/eraseenums/run.sh: tests/elab/ok and warn,
    # tests/interp/{progs,ub,unsupported,floating,listorder,fenvemit,
    # constfold} and tests/emitc/progs, in the first line's last -std=,
    # with -fpermissive, --no-check and --minimal-math when the first two
    # lines name them, and with --erase-enums too.
    if under("tests/elab/ok", "tests/elab/warn", "tests/interp/progs", "tests/interp/ub",
             "tests/interp/unsupported", "tests/interp/floating", "tests/interp/listorder",
             "tests/interp/fenvemit", "tests/interp/constfold", "tests/emitc/progs"):
        fl = [x for x in ("-fpermissive", "--no-check", "--minimal-math") if x in l12]
        add(last, *fl)
        add(last, *fl, "--erase-enums")
    return out


def main():
    if len(sys.argv) != 4 or sys.argv[2] not in ("x86_64-linux", "aarch64-linux"):
        sys.exit("usage: configs.py CROOT x86_64-linux|aarch64-linux KEY")
    croot, target, key = sys.argv[1:]
    try:
        with open(os.path.join(croot, key), encoding="latin-1", newline="") as f:
            text = f.read()
    except OSError as e:
        sys.exit("configs.py: cannot read %s: %s" % (key, e))
    seen = set()
    for c in configs(key, text, target):
        line = "\t".join(c)
        if line not in seen:
            seen.add(line)
            print(line)


if __name__ == "__main__":
    main()
