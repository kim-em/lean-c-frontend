#!/usr/bin/env python3
# The layout of the structure behind __builtin_va_list (PLAN.md, Testing 3),
# which the frontend has (composite 0, docs/AST.md) but does not list in its
# layout dump, so crosscheck.py leaves it out of the inventory.
#
# usage: valist.py LEAN_CFRONT GCC
#
# The member names come from GCC's debugging information (`__va_list_tag` on
# x86-64, `__va_list` on AArch64). The frontend evaluates sizeof, _Alignof,
# and the offset and size of each member, as enumeration constants, of the
# structure itself: __builtin_va_list on AArch64, where it is a structure,
# and its element on x86-64, where it is an array of one. GCC then checks
# each value with a _Static_assert. CFRONTEND_TARGET names the target, as for
# crosscheck.py.
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from crosscheck import read_dies  # noqa: E402

TAGS = ("__va_list_tag", "__va_list")


def gcc_members(gcc, tmp):
    """GCC's va_list structure: its tag and member names, in order."""
    src = os.path.join(tmp, "dwarf.c")
    obj = os.path.join(tmp, "dwarf.o")
    with open(src, "w") as f:
        f.write("__builtin_va_list v;\n")
    subprocess.run([gcc, "-g", "-c", "-fno-eliminate-unused-debug-types", "-o", obj, src],
                   check=True)
    dies, order = read_dies(obj)
    for off in order:
        d = dies[off]
        if d["tag"] == "DW_TAG_structure_type" and d["attrs"].get("DW_AT_name") in TAGS:
            return d["attrs"]["DW_AT_name"], [
                dies[ch]["attrs"]["DW_AT_name"] for ch in d["children"]
                if dies[ch]["tag"] == "DW_TAG_member"]
    raise RuntimeError("GCC's debugging information has no va_list structure")


def main():
    if len(sys.argv) != 3:
        print("usage: valist.py LEAN_CFRONT GCC", file=sys.stderr)
        return 2
    cfront, gcc = sys.argv[1:]
    target = os.environ.get("CFRONTEND_TARGET")
    topts = ["--target=" + target, "--cc=" + gcc] if target else []
    with tempfile.TemporaryDirectory() as tmp:
        tag, members = gcc_members(gcc, tmp)
        if len(members) < 4:
            print("FAIL va_list: GCC's %s has only the members %s" % (tag, members))
            return 1
        # The structure: __builtin_va_list itself, or its element.
        ty = "__builtin_va_list" if tag == "__va_list" else \
            "__typeof__((*(__builtin_va_list *)0)[0])"
        facts = [("size", "sizeof(%s)" % ty), ("align", "_Alignof(%s)" % ty)]
        for i, m in enumerate(members):
            facts.append(("m%d_offset" % i, "__builtin_offsetof(%s, %s)" % (ty, m)))
            facts.append(("m%d_size" % i, "sizeof(((%s *)0)->%s)" % (ty, m)))
        src = os.path.join(tmp, "valist.c")
        with open(src, "w") as f:
            f.write("enum {\n%s\n};\n" % ",\n".join("  va_%s = %s" % (n, e) for n, e in facts))
        r = subprocess.run([cfront] + topts + ["--emit=layout", src], capture_output=True,
                           text=True)
        if r.returncode != 0:
            print("FAIL va_list: lean-cfront:\n" + r.stderr[:2000])
            return 1
        values = {}
        for line in r.stdout.splitlines():
            w = line.split()
            if w[:1] == ["enumerator"] and w[1].startswith("va_"):
                values[w[1][3:]] = w[3]
        if sorted(values) != sorted(n for n, _ in facts):
            print("FAIL va_list: the frontend gave %s" % sorted(values))
            return 1
        asserts = os.path.join(tmp, "asserts.c")
        with open(asserts, "w") as f:
            for n, e in facts:
                f.write('_Static_assert(%s == %s, "%s: %s is %s in the frontend");\n'
                        % (e, values[n], tag, e, values[n]))
        c = subprocess.run([gcc, "-std=gnu17", "-fsyntax-only", asserts], capture_output=True,
                           text=True)
        if c.returncode != 0:
            print("FAIL va_list (%s) against %s:" % (tag, gcc))
            print("\n".join(l for l in c.stderr.splitlines() if "error" in l)[:2000])
            return 1
        print("ok va_list: %s, size %s, align %s, members %s, as %s lays it out"
              % (tag, values["size"], values["align"], " ".join(members), gcc))
        return 0


if __name__ == "__main__":
    sys.exit(main())
