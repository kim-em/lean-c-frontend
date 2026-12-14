#!/usr/bin/env python3
"""Diagnostic coverage (PLAN.md, Testing 2: every diagnostic as a must-fail
test).

Lists every diagnostic identifier the frontend can emit, the identifiers the
tests name, and fails listing every identifier no test names, except those
in the allowlist below. Run from anywhere with `python3 -I`.

The emitted identifiers are the string literals in `CFrontend/` and
`Main.lean` of the form `prefix.name` (lower case, digits and `-`; file
names such as "a.c" or "stdarg.h" are excluded), plus `profile.CLASS` for
each elaboration profile class (built by `ProfileFeature.diagId`).

An identifier is named by a test when it occurs, as a whole word, in a file
under `tests/` other than the corpora of programs that must be accepted
(`*/ok/*`) and documentation (`*.md`): the `expect:` lines of the must-fail
corpora (tests/elab/fail, tests/parse/fail, tests/profile/fail, tests/asm)
and of the warnings (tests/elab/warn), the CLI and header suites, and the
Lean unit tests (tests/CFrontendTests; tests/CFrontendTests/Diagnostics.lean
has those no program in tests/elab/fail can produce). The check is textual:
a test that names an identifier is taken to assert it.

With `--list`, print the emitted identifiers and whether each is tested.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# Identifiers no source program can produce, so that no must-fail test can
# exist for them. Each needs its reason.
ALLOWLIST = {
    # Invariant failures: each reports a broken internal invariant (the
    # elaborator, preprocessor or checker contradicting itself), so a program
    # that triggers one is a bug to fix, not a test to add.
    "internal.body": "a function body is always a compound statement, elaborated in a function context",
    "internal.check": "the checker rejecting the elaborator's own output",
    "internal.cpp": "the built-in preprocessor failing with an exception",
    "internal.declare-object": "declareObject is only called on objects with linkage",
    "internal.flexible-array": "a flexible array member that is not last is rejected first (decl.flexible-not-last)",
    "internal.json-roundtrip": "the JSON encoding of an elaborated program not decoding to itself",
    "internal.libatomic": "a libatomic call the elaborator generates having no signature",
    "internal.parse-roundtrip": "the printed syntax tree not parsing back to itself",
    "internal.stmt": "a statement elaborated outside a function",
    "internal.vla": "a variably modified type without a size or a layout",
    # Defensive checks that the checks before them make unreachable.
    "init.incomplete": "an object or compound literal of incomplete type is rejected before its "
                       "initializer is elaborated (decl.incomplete-object, decl.void-object, "
                       "expr.compound-literal-type)",
    "expr.vla-size": "every caller of sizeOfType computes the size of a variable length array "
                     "type at run time first (vmSizeOf?)",
    "unsupported.vla-pointer-update": "every caller of pointeeSize handles a pointer to a "
                                      "variable length array first (vmPtrUpdate, vmPtrAdd)",
    "unsupported.vla": "size expressions outside a function are rejected first "
                       "(decl.vla-file-scope, decl.vm-member) or belong to a prototype, and a "
                       "type name with them is variably modified",
    "unsupported.float-format": "both targets give float and double the IEEE binary32 and "
                                "binary64 formats",
    # Not reachable from text at all.
    "lex.bad-utf8": "the lexer reads a Lean String, which is always valid UTF-8",
    "unsupported.json-depth": "the parser's nesting bound keeps the JSON of every elaborated "
                              "program far within the decoder's (docs/AST.md, JSON encoding); "
                              "the refusal of JsonCodec.encodeChecked is tested in "
                              "tests/CFrontendTests/Json.lean",
}

ID_LITERAL = re.compile(r'"([a-z][a-z0-9-]*\.[a-z][a-z0-9-]*)"')
NOT_IDS = {"c", "h", "out"}  # file name extensions


def emitted():
    ids = set()
    files = [os.path.join(ROOT, "Main.lean")]
    for d, _, fs in os.walk(os.path.join(ROOT, "CFrontend")):
        files += [os.path.join(d, f) for f in fs if f.endswith(".lean")]
    for path in files:
        with open(path, encoding="utf-8") as h:
            for m in ID_LITERAL.finditer(h.read()):
                if m.group(1).rsplit(".", 1)[1] not in NOT_IDS:
                    ids.add(m.group(1))
    # profile.CLASS, from the classes' names in ProfileFeature.name.
    with open(os.path.join(ROOT, "CFrontend", "Profile.lean"), encoding="utf-8") as h:
        text = h.read()
    names = re.search(r"def name : ProfileFeature → String\n((?:  \|.*\n)+)", text)
    if not names:
        sys.exit("diag-coverage: cannot find ProfileFeature.name in CFrontend/Profile.lean")
    for m in re.finditer(r'=> "([a-z0-9-]+)"', names.group(1)):
        ids.add("profile." + m.group(1))
    return ids


def tested(ids):
    found = set()
    word = re.compile(r"(?<![A-Za-z0-9_.-])([a-z][a-z0-9-]*\.[a-z][a-z0-9-]*)(?![A-Za-z0-9_-]|\.[a-z])")
    tests = os.path.join(ROOT, "tests")
    for d, _, fs in os.walk(tests):
        if "ok" in os.path.relpath(d, tests).split(os.sep):
            continue
        for f in fs:
            if f.endswith(".md"):
                continue
            try:
                with open(os.path.join(d, f), encoding="utf-8") as h:
                    text = h.read()
            except (UnicodeDecodeError, OSError):
                continue
            for m in word.finditer(text):
                if m.group(1) in ids:
                    found.add(m.group(1))
    return found


def main():
    ids = emitted()
    found = tested(ids)
    if "--list" in sys.argv[1:]:
        for i in sorted(ids):
            print(f"{i}\t{'allowlisted' if i in ALLOWLIST else 'tested' if i in found else 'UNTESTED'}")
    stale = sorted(i for i in ALLOWLIST if i not in ids)
    missing = sorted(ids - found - set(ALLOWLIST))
    for i in stale:
        print(f"diag-coverage: allowlist entry {i} is not emitted by the code")
    for i in missing:
        print(f"diag-coverage: no test names the diagnostic {i}")
    allowed = ids & set(ALLOWLIST)
    print(f"diag-coverage: {len(ids)} identifiers, {len(ids - allowed)} to test, "
          f"{len(found - allowed)} of them tested, {len(missing)} untested; "
          f"{len(allowed)} allowlisted")
    return 1 if missing or stale else 0


if __name__ == "__main__":
    sys.exit(main())
