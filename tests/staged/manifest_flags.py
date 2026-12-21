# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""The lean-cfront flags of a pinned environment's manifest, for the
`manifest` rule of tests/staged/run.sh's STAGED_FLAG_TABLE (#502).

Usage: python3 -I manifest_flags.py MANIFEST FILE

FILE is a primary file of the manifest (a path relative to the manifest's
directory). Prints, a line each: the manifest's dialect, FILE's path
relative to the manifest's directory, and one `-IDIR` for each root of the
search list bound to a directory of the checkout (`package`), in manifest
order, DIR relative to the manifest's directory. Run in the manifest's
directory, on FILE named so, lean-cfront then forms the paths a pinned
environment forms (docs/INTERFACE.md, *Logical paths*): the primary file
is SOURCE/NAME, a header of a root is ROOT/NAME, and a quoted include
searches the including file's directory; so __FILE__, __BASE_FILE__ and
the source locations are the logical ones. That holds only when each
package root's name is its directory, which is checked.

The other roots: `frontend` is lean-cfront's own headers (which it always
searches); a toolchain root (`toolchain`, a directory of the Lean
toolchain) comes after `frontend` on the manifest's search list, where
lean-cfront cannot put a directory (its -I directories come before its own
headers), so it is left out, and FILE must name no header of the toolchain
(it must not contain `<lean/` or `<clang/`; the fixture's headers include
nothing at all from it); a machine root, any other member of the manifest
(the profile, macros, fixed dates and the rest, which have flags this does
not give) and a primary file outside the source root are refused: the
script prints why on standard error and exits with 1.
"""

import json
import os
import sys

KNOWN = {"format", "version", "target", "dialect", "roots", "source"}


def refuse(msg):
    sys.stderr.write("manifest_flags.py: %s\n" % msg)
    sys.exit(1)


def main():
    if len(sys.argv) != 3:
        refuse("usage: manifest_flags.py MANIFEST FILE")
    path, prim = sys.argv[1], sys.argv[2]
    try:
        with open(path, "rb") as fh:
            m = json.loads(fh.read().decode("utf-8"))
    except (OSError, ValueError) as e:
        refuse("cannot read %s: %s" % (path, e))
    if not isinstance(m, dict) or m.get("format") != "cfrontend/manifest" or m.get("version") != 1:
        refuse("%s is not a manifest of version 1" % path)
    other = sorted(set(m) - KNOWN)
    if other:
        refuse("%s has members this rule does not give as flags: %s" % (path, ", ".join(other)))
    dialect, source, roots = m.get("dialect"), m.get("source"), m.get("roots")
    if not isinstance(dialect, str) or not dialect.isalnum():
        refuse("%s has no dialect" % path)
    if not isinstance(roots, list):
        refuse("%s has no roots" % path)
    flags, src = [], None
    for r in roots:
        if not isinstance(r, dict) or not isinstance(r.get("name"), str):
            refuse("%s has a root without a name" % path)
        name, search = r["name"], r.get("search", True)
        if "package" in r:
            pkg = r["package"]
            if not isinstance(pkg, str) or os.path.normpath(pkg) != name or name.startswith(".."):
                refuse("the root %s of %s is not the directory of its name" % (name, path))
            if name == source:
                src = name
            if search:
                flags.append("-I" + name)
        elif "toolchain" in r:
            if search:
                with open(prim, "rb") as fh:
                    text = fh.read()
                if b"<lean/" in text or b"<clang/" in text:
                    refuse("%s names a header of the toolchain root %s, which lean-cfront cannot search after its own headers" % (prim, name))
        elif name == "frontend" and set(r) == {"name"}:
            pass
        else:
            refuse("the root %s of %s is a machine root, which this rule cannot bind" % (name, path))
    if src is None:
        refuse("the source root of %s is no package root" % path)
    rel = os.path.normpath(prim)
    if rel.startswith("../") or not rel.startswith(src + "/"):
        refuse("%s is not in the source root %s of %s" % (prim, src, path))
    print(dialect)
    print(rel)
    for f in flags:
        print(f)


main()
