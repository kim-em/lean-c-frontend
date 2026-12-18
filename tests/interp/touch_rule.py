#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Compare the interpreter's unsequenced-access rule with lean-verified-c-compiler's.

The interpreter decides which unsequenced accesses are to the same scalar
object (C17 6.5p2) by the rule of lean-verified-c-compiler's C semantics
(`LeanCFrontend/Interp/Touch.lean`; docs/INTERP.md, *Sequencing*), as of
the compiler commit PINNED below: PR #192's representation-byte rule, PR
#167's complex kinds and PR #217's bit-level bit-field footprints.

usage: touch_rule.py COMPILER_CHECKOUT [REV]

Checks two things, reading the compiler's git history (no build needed):

1. Every definition ported close to line for line (`PORTED`) has, in
   `Touch.lean`, the same code as in the compiler's
   `VerifiedCCSpec/C/Expr.lean` at PINNED (doc comments and `Ast.`
   qualifiers aside).
   Documented deviations (`DEVIATIONS`) are allowed and listed.
2. None of the compiler definitions the rule depends on (`PORTED` and
   `MODELLED`, the latter re-expressed by `AccessForm.same` and the
   interpreter's logging) changed between PINNED and REV (default
   `origin/main`). A change prints its diff: update `Touch.lean`, the
   logging in `Interp/Eval.lean`, the tests and docs/INTERP.md, then PINNED.

Exits 0 when both hold, 1 otherwise. Not run by CI: it needs a checkout of
the compiler.
"""
import difflib
import pathlib
import re
import subprocess
import sys

PINNED = "ddef91282"
SPEC = "VerifiedCCSpec/C/Expr.lean"
TOUCH = pathlib.Path(__file__).resolve().parents[2] / "LeanCFrontend/Interp/Touch.lean"

PORTED = ["qualOnlyPtrConv", "ptrConvQualOnly", "ptrCast", "ptrCastBase", "memberBaseCast",
          "lvRepr", "elemRepr", "elemReprBase", "arrRepr", "arrReprBase", "ptrQualOnly",
          "lvThrough", "isPartLv"]
# Where the interpreter is deliberately stricter than the compiler at PINNED
# (docs/INTERP.md, *Stricter than the compiler*). A name here may differ
# from the compiler in the port (PORTED) without failing the check; the
# MODELLED ones are re-expressed in the interpreter, so their deviation is
# in its logging, documented and listed here.
DEVIATIONS = {
    "byteWrites": "zero and string steps also touch each bit (a bit-field they zero is seen)",
    "isPartLv": "a floating access to bytes typed as a complex object of that type is a part "
                "(through a stored pointer, `double *p = &__real__ z`)",
}
MODELLED = ["Touch.Same", "Conflict", "WriteClash", "touchKind", "byteWrites", "zeroWrites",
            "cplxElemSize", "bfTouch", "bfFoot", "aggTouches", "aggBits", "aggBitWrites"]


def definitions(text):
    """The code of each top-level `def`/`theorem`, without doc comments."""
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    out, name, body = {}, None, []
    for line in text.splitlines():
        m = re.match(r"(?:def|abbrev|inductive|structure)\s+(\S+)", line)
        if m or re.match(r"(mutual|end|namespace|open|/-|theorem|instance|variable)\b", line):
            if name:
                out[name] = "\n".join(l.rstrip() for l in body).strip()
            name, body = (m.group(1), [line]) if m else (None, [])
        elif name is not None:
            body.append(re.sub(r"\s*--.*$", "", line))
    if name:
        out[name] = "\n".join(l.rstrip() for l in body).strip()
    return out


def normalise(code):
    return code.replace("Ast.Expr", "Expr")


def show(repo, rev):
    return subprocess.run(["git", "-C", repo, "show", f"{rev}:{SPEC}"], check=True,
                          capture_output=True, text=True).stdout


def main():
    if len(sys.argv) not in (2, 3):
        print(__doc__.split("\n\n")[2], file=sys.stderr)
        return 2
    repo, rev = sys.argv[1], (sys.argv[2] if len(sys.argv) == 3 else "origin/main")
    pinned, later = definitions(show(repo, PINNED)), definitions(show(repo, rev))
    port = definitions(TOUCH.read_text())
    ok = True
    for n in PORTED:
        a, b = normalise(pinned.get(n, "")), normalise(port.get(n, ""))
        if not a or (a != b and n not in DEVIATIONS):
            ok = False
            print(f"port differs from {PINNED}: {n}")
            sys.stdout.writelines(difflib.unified_diff(
                (a + "\n").splitlines(True), (b + "\n").splitlines(True), f"compiler {PINNED}", "Touch.lean"))
    for n in PORTED + MODELLED:
        a, b = pinned.get(n), later.get(n)
        if a is None:
            ok = False
            print(f"missing at {PINNED}: {n}")
        elif a != b:
            ok = False
            print(f"changed between {PINNED} and {rev}: {n}")
            sys.stdout.writelines(difflib.unified_diff(
                (a + "\n").splitlines(True), ((b or "") + "\n").splitlines(True), PINNED, rev))
    for n, why in DEVIATIONS.items():
        print(f"deviation (documented): {n}: {why}")
    print(f"touch rule: {'agrees with' if ok else 'DIFFERS from'} the compiler "
          f"({len(PORTED)} ported, {len(MODELLED)} modelled definitions; pinned {PINNED}, against {rev})")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
