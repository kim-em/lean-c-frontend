#!/usr/bin/env python3
"""Diagnostic coverage (PLAN.md, Testing 2: every diagnostic as a must-fail
test).

Lists every diagnostic identifier the frontend can emit, the identifiers the
tests name, and fails listing every identifier no test names, except those
in the allowlist below. Run from anywhere with `python3 -I`.

The emitted identifiers are the string literals in `LeanCFrontend/` and
`Main.lean` of the form `prefix.name` (lower case, digits and `-`; file
names such as "a.c" or "stdarg.h" are excluded), plus `profile.CLASS` for
each elaboration profile class (built by `ProfileFeature.diagId`).

An identifier is tested when a test asserts, by name, that it is emitted
(`tested` gives the rule): the expectation lines of the must-fail and
must-warn corpora (tests/elab/fail, tests/elab/warn, tests/parse/fail,
tests/profile/fail, tests/asm/*/fail), the identifiers the Lean unit tests
expect (tests/LeanCFrontendTests; Diagnostics.lean has those that no program in
tests/elab/fail can produce), the CLI's `expect` lines and the JSON suite's
`refuse` lines. A mention elsewhere, such as a check that an identifier is
absent, does not count.

With `--list`, print the emitted identifiers and whether each is tested.
"""
import glob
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
    "internal.cast": "the conversion of a cast expression (castConv) is always a conversion node",
    "internal.check": "the checker rejecting the elaborator's own output",
    "pinned.equivalence": "elaborateBytes on a pinned run's recorded environment disagreeing with the run (LeanCFrontend.Pinned.checked)",
    "internal.cpp": "the built-in preprocessor failing with an exception",
    "internal.declare-object": "declareObject is only called on objects with linkage",
    "internal.fold-written": "the error by which typing's list-order folding of a static initialiser "
                             "gives way to the resolved one (foldWrittenFallback), always caught",
    "internal.flexible-array": "a flexible array member that is not last is rejected first (decl.flexible-not-last)",
    "internal.json-roundtrip": "the JSON encoding of an elaborated program not decoding to itself",
    "internal.typed-json-roundtrip": "the JSON encoding of a typed program not decoding to itself",
    "internal.init-string": "stringWritten given an initialiser that is not a string literal "
                             "(through parentheses and __extension__): it is called only where "
                             "stringInitFor? found one (Syntax.Expr.initString?)",
    "internal.locals": "a typed function body not declaring the automatic objects typing made (--emit=locals-check only)",
    "internal.json-width": "--emit=json given an integer kind of a width no bit-field type has "
                           "(the elaborator makes IntKind.bits only of widths bitsWidthOK allows; "
                           "JsonCodec.encodeChecked's refusal is unit-tested in "
                           "tests/LeanCFrontendTests/Json.lean)",
    "internal.json-float": "--emit=json given an elaborated floating constant whose bit pattern "
                           "is not in its type's format (Float.literalConst and the folding give "
                           "every constant its type's format; JsonCodec.encodeChecked's refusal is "
                           "unit-tested in tests/LeanCFrontendTests/Json.lean)",
    "internal.lower": "lowering failing on a typed program (it is total today; LowerError is reserved)",
    "internal.libatomic": "a libatomic call the elaborator generates having no signature",
    "internal.parse-roundtrip": "the printed syntax tree not parsing back to itself",
    "internal.stmt": "a statement elaborated outside a function",
    "internal.vla": "a variably modified type without a size or a layout",
    "internal.declarator": "directDecl given a DirectPre (the declarator's parts elaborated "
                           "first, in source order, #347) of another shape than its declarator, "
                           "or an array size expression left untyped: the pre-pass builds it "
                           "from the same declarator",
    # Defensive checks that the checks before them make unreachable.
    "init.incomplete": "an object or compound literal of incomplete type is rejected before its "
                       "initializer is elaborated (decl.incomplete-object, decl.void-object, "
                       "expr.compound-literal-type)",
    "expr.vla-size": "every caller of sizeOfType computes the size of a variable length array "
                     "type at run time first (vmSizeOf?)",
    "unsupported.vla-pointer-update": "every caller of pointeeSize handles a pointer to a "
                                      "variable length array first (vmPtrIncDec, vmPtrCompoundAssign, vmPtrAdd)",
    "unsupported.vla": "size expressions outside a function are rejected first "
                       "(decl.vla-file-scope, decl.vm-member) or belong to a prototype, and a "
                       "type name with them is variably modified",
    "unsupported.float-format": "both targets give float and double the IEEE binary32 and "
                                "binary64 formats",
    # A profile class that rejects no construct.
    "profile.annex-f": "--reject=annex-f only withdraws the Annex F macros (__STDC_IEC_559__, "
                       "__GCC_IEC_559); no construct is rejected under it, which "
                       "tests/profile/run.sh checks with the macros",
    "profile.array-self-init": "--reject=array-self-init rejects nothing since #347 (#371) put "
                               "the declarations of an initialiser in scope in source order; the "
                               "class stays so that existing profiles parse, and "
                               "tests/LeanCFrontendTests/Api.lean checks that the cases it rejected "
                               "elaborate under it",
    # Not reachable from text at all.
    "lex.bad-utf8": "the lexer reads a Lean String, which is always valid UTF-8",
    "unsupported.json-depth": "the parser's nesting bound keeps the JSON of every elaborated "
                              "program far within the decoder's (docs/AST.md, JSON encoding); "
                              "the refusal of JsonCodec.encodeChecked is tested in "
                              "tests/LeanCFrontendTests/Json.lean",
}

ID_LITERAL = re.compile(r'"([a-z][a-z0-9-]*\.[a-z][a-z0-9-]*)"')
NOT_IDS = {"c", "h", "out"}  # file name extensions


def emitted():
    ids = set()
    files = [os.path.join(ROOT, "Main.lean")]
    for d, _, fs in os.walk(os.path.join(ROOT, "LeanCFrontend")):
        files += [os.path.join(d, f) for f in fs if f.endswith(".lean")]
    for path in files:
        with open(path, encoding="utf-8") as h:
            for m in ID_LITERAL.finditer(h.read()):
                if m.group(1).rsplit(".", 1)[1] not in NOT_IDS:
                    ids.add(m.group(1))
    # profile.CLASS, from the classes' names in ProfileFeature.name.
    with open(os.path.join(ROOT, "LeanCFrontend", "Profile.lean"), encoding="utf-8") as h:
        text = h.read()
    names = re.search(r"def name : ProfileFeature → String\n((?:  \|.*\n)+)", text)
    if not names:
        sys.exit("diag-coverage: cannot find ProfileFeature.name in LeanCFrontend/Profile.lean")
    for m in re.finditer(r'=> "([a-z0-9-]+)"', names.group(1)):
        ids.add("profile." + m.group(1))
    return ids


# The must-fail and must-warn corpora: the first line of each program names
# the expected diagnostic, `expect: ID` (and, in tests/profile/fail,
# `plain=ID`, the diagnostic without a profile).
CORPORA = ["elab/fail", "elab/warn", "parse/fail", "profile/fail", "asm/*/fail"]
EXPECT = re.compile(r"(?:expect: |plain=)([a-z][a-z0-9-]*\.[a-z][a-z0-9.-]*)")
# A Lean string literal that is exactly an identifier.
LEAN_LITERAL = re.compile(r'"([a-z][a-z0-9-]*\.[a-z][a-z0-9-]*)"')
# tests/cli/run.sh: `expect NAME STATUS STDERR STDOUT -- ARGS`, whose STDERR
# (which the output must contain) names the identifier, `[ID]` or
# `"id":"ID"`; tests/json/run.sh: `refuse NAME ID FILE`.
SHELL_EXPECT = re.compile(r"""^\s*(?:[A-Z_]+=\S*\s+)*expect\s+\S+\s+\d+\s+(?:"((?:[^"\\]|\\.)*)"|'([^']*)')""")
SHELL_ID = re.compile(r'\[([a-z][a-z0-9-]*\.[a-z][a-z0-9-]*)\]|"id":"([a-z][a-z0-9-]*\.[a-z][a-z0-9-]*)"')
SHELL_REFUSE = re.compile(r"\brefuse\s+(?:\"[^\"]*\"|'[^']*'|\S+)\s+([a-z][a-z0-9-]*\.[a-z][a-z0-9-]*)\s")


def lean_code(text):
    """`text` without its comments (`--` to the end of the line, and nested
    `/- ... -/` blocks, docstrings included), keeping string literals."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if depth == 0 and text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1]); i = j + 1
        elif text.startswith("/-", i):
            depth += 1; i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1; i += 2
        elif depth > 0:
            i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i]); i += 1
    return "".join(out)


def tested(ids):
    """The identifiers that a test asserts are emitted, by name:
    * the expectation line of each program of the corpora (`CORPORA`);
    * in the Lean unit tests (tests/LeanCFrontendTests), each string literal that
      is exactly an identifier, outside comments: they name diagnostics only
      as the identifiers a test expects (`diags`, `fails`, `errId`,
      `treeFails`, `elabFails`, `checkEq ... ["ID"]` and the like);
    * the CLI's `expect` lines whose expected standard error contains the
      identifier, and the JSON suite's `refuse` lines.
    Mentions anywhere else (a check that an identifier is absent, a comment,
    a message) do not count."""
    found = set()
    tests = os.path.join(ROOT, "tests")
    for pattern in CORPORA:
        for path in glob.glob(os.path.join(tests, pattern, "*.c")):
            # A program may have bytes that are not UTF-8 after its first
            # line (tests/elab/fail/non-utf8-*.c).
            with open(path, encoding="utf-8", errors="replace") as h:
                found.update(EXPECT.findall(h.readline()))
    for path in glob.glob(os.path.join(tests, "LeanCFrontendTests", "*.lean")):
        with open(path, encoding="utf-8") as h:
            found.update(LEAN_LITERAL.findall(lean_code(h.read())))
    for path in glob.glob(os.path.join(tests, "*", "*.sh")):
        with open(path, encoding="utf-8") as h:
            for line in h:
                m = SHELL_EXPECT.match(line)
                if m:
                    for a, b in SHELL_ID.findall(m.group(1) or m.group(2) or ""):
                        found.add(a or b)
                found.update(SHELL_REFUSE.findall(line))
    return found & ids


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
