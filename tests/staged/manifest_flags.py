# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""The lean-cfront flags of a pinned environment's manifest, for the
`manifest` rule of tests/staged/run.sh's STAGED_FLAG_TABLE (#502).

Usage: python3 -I manifest_flags.py MANIFEST FILE CC [TOOLCHAIN_INCLUDE]

FILE is a primary file of the manifest (a path relative to the manifest's
directory, the current directory); CC is the host compiler lean-cfront is
given (`--cc`, whose search list it probes); TOOLCHAIN_INCLUDE, the Lean
toolchain's `include` directory, if there is one. Prints, a line each: the
manifest's dialect, FILE's path relative to the manifest's directory, and
one `-IDIR` for each root of the search list bound to a directory of the
checkout (`package`), in manifest order, DIR relative to the manifest's
directory. Run in the manifest's directory, on FILE named so, lean-cfront
then forms the paths a pinned environment forms (docs/INTERFACE.md,
*Logical paths*): the primary file is SOURCE/NAME, a header of a root is
ROOT/NAME, and a quoted include searches the including file's directory;
so __FILE__, __BASE_FILE__ and the source locations are the logical ones.
That holds only when each package root's name is its directory, which is
checked.

lean-cfront's search list is its -I directories (user directories), then
its own headers, then the host compiler's search list (and the
directories of CPATH and C_INCLUDE_PATH, which tests/staged/run.sh
unsets); the manifest's is its roots. So the rule gives the manifest only
when the two find the same files, and otherwise refuses it (the script
says why on standard error and exits with 1, and the run fails):
  - every package root on the search list is a user root (not `system`)
    and comes before the root `frontend`, lean-cfront's own headers;
  - a root after `frontend` is a toolchain root (`toolchain`, a directory
    of the Lean toolchain: `include` or below it, TOOLCHAIN_INCLUDE
    required), which lean-cfront does not search; a machine root is
    refused;
  - every header name that FILE or a file of a package root spells (in
    `#include`, `#include_next`, `#import`, `#embed`, `__has_include`,
    `__has_include_next`, `__has_embed` and `#pragma GCC dependency`, found
    or not) names no file of a toolchain root on the search list nor of
    the host compiler's search list (`CC -E -v`), so neither search list's
    tail is ever reached with a different answer; an include whose name a
    macro gives is refused;
  - the manifest has no member but its format, version, target, dialect,
    roots and source (the profile, macros, fixed dates and the rest have
    flags this does not give), and FILE is in the source root.
The target is the caller's: the second target runs the file with the same
flags.
"""

import json
import os
import re
import subprocess
import sys

KNOWN = {"format", "version", "target", "dialect", "roots", "source"}
# The header names a file spells (`#include <a.h>`, `__has_include("b.h")`).
NAMED = re.compile(
    rb'(?:#\s*(?:include_next|include|import|embed)\s*|'
    rb'__has_include_next\s*\(\s*|__has_include\s*\(\s*|__has_embed\s*\(\s*|'
    rb'#\s*pragma\s+GCC\s+dependency\s+)(?:<([^>\n]*)>|"([^"\n]*)")')
# An include whose name is not spelt (a macro gives it).
COMPUTED = re.compile(
    rb'(?:#\s*(?:include_next|include|import|embed)\s+|'
    rb'__has_include_next\s*\(\s*|__has_include\s*\(\s*|__has_embed\s*\(\s*)[A-Za-z_]')


def refuse(msg):
    sys.stderr.write("manifest_flags.py: %s\n" % msg)
    sys.exit(1)


def host_dirs(cc):
    """The host compiler's `#include <...>` search list."""
    env = {k: v for k, v in os.environ.items()
           if k not in ("CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH")}
    env["LC_ALL"] = "C"
    try:
        p = subprocess.run([cc, "-xc", "-E", "-v", "/dev/null"], stdin=subprocess.DEVNULL,
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, env=env, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        refuse("cannot run the host compiler %s for its search list: %s" % (cc, e))
    lines = p.stderr.decode("utf-8", "replace").splitlines()
    try:
        i = lines.index("#include <...> search starts here:")
        j = lines.index("End of search list.", i)
    except ValueError:
        refuse("the host compiler %s gives no search list (-E -v)" % cc)
    return [l.strip() for l in lines[i + 1:j]]


def spelled(paths):
    """The header names the files spell, and whether one is computed."""
    names, computed = set(), []
    for f in paths:
        with open(f, "rb") as fh:
            text = fh.read()
        for m in NAMED.finditer(text):
            names.add((m.group(1) if m.group(1) is not None else m.group(2)).decode("utf-8", "replace"))
        if COMPUTED.search(text):
            computed.append(f)
    return names, computed


def main():
    if len(sys.argv) not in (4, 5):
        refuse("usage: manifest_flags.py MANIFEST FILE CC [TOOLCHAIN_INCLUDE]")
    path, prim, cc = sys.argv[1:4]
    tinc = sys.argv[4] if len(sys.argv) == 5 and sys.argv[4] else None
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
    flags, packages, after, src, frontend = [], [], [], None, False
    for r in roots:
        if not isinstance(r, dict) or not isinstance(r.get("name"), str):
            refuse("%s has a root without a name" % path)
        name, search = r["name"], r.get("search", True)
        if "package" in r:
            pkg = r["package"]
            if not isinstance(pkg, str) or os.path.normpath(pkg) != name or name.startswith(".."):
                refuse("the root %s of %s is not the directory of its name" % (name, path))
            if r.get("system", False):
                refuse("the root %s of %s is a system root, which lean-cfront's -I is not" % (name, path))
            packages.append(name)
            if name == source:
                src = name
            if search:
                if frontend:
                    refuse("the root %s of %s comes after frontend, where lean-cfront cannot search it" % (name, path))
                flags.append("-I" + name)
        elif "toolchain" in r:
            t = r["toolchain"]
            if not search:
                continue
            if not frontend:
                refuse("the toolchain root %s of %s comes before frontend" % (name, path))
            if not isinstance(t, str) or not (t == "include" or t.startswith("include/")) or ".." in t.split("/"):
                refuse("the toolchain root %s of %s is not in the toolchain's include directory" % (name, path))
            if tinc is None:
                refuse("the toolchain root %s of %s needs the Lean toolchain's include directory" % (name, path))
            after.append(os.path.join(tinc, t[len("include"):].lstrip("/")))
        elif name == "frontend" and set(r) == {"name"}:
            frontend = True
        else:
            refuse("the root %s of %s is a machine root, which this rule cannot bind" % (name, path))
    if src is None:
        refuse("the source root of %s is no package root" % path)
    rel = os.path.normpath(prim)
    if rel.startswith("../") or not rel.startswith(src + "/") or not os.path.isfile(rel):
        refuse("%s is not a file of the source root %s of %s" % (prim, src, path))
    files = {rel}
    for p in packages:
        for d, _, fs in os.walk(p):
            files.update(os.path.join(d, f) for f in fs)
    names, computed = spelled(sorted(files))
    if computed:
        refuse("%s names a header by a macro, which this rule cannot follow" % computed[0])
    for d in after + host_dirs(cc):
        for n in sorted(names):
            if os.path.exists(os.path.join(d, n)):
                refuse("the header name %s is a file of %s, which only one of lean-cfront's search list "
                       "and the manifest's has" % (n, d))
    print(dialect)
    print(rel)
    for f in flags:
        print(f)


main()
