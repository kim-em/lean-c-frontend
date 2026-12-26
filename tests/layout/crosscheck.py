#!/usr/bin/env python3
# Layout and enum cross-check against GCC (PLAN.md, Testing 3, and Target: Enums).
#
# usage: crosscheck.py LEAN_CFRONT GCC STD FILE.c
#
# Runs `lean-cfront -std=STD --emit=layout FILE.c` (format: docs/AST.md),
# then checks it against GCC at -std=STD in two ways.
#
# The inventory, from GCC's debugging information (DWARF, read with
# `readelf`), independently of the frontend's output: every complete
# file-scope struct, union and enum that GCC sees must be in the dump, with
# exactly the member paths and enumerators GCC lists. Tagged types are
# matched by tag; untagged ones that a file-scope typedef or object reaches
# (through pointers and arrays) by their member paths; untagged ones nested
# in another composite are covered by that composite's member paths.
# Types declared inside function bodies are elaborated from milestone 5 and
# are not checked yet.
#
# The facts, with a generated C program that includes FILE.c:
#   - sizeof and _Alignof of every composite, offsetof and sizeof of every
#     ordinary member path (through anonymous and untagged nested members);
#   - for every bit-field, only from the bits C specifies (never padding):
#     the field reads as all ones when exactly its claimed bits are set, and
#     as zero when every other bit is set; assigning -1 sets every claimed
#     bit; its signedness (whether -1 reads back negative); and its storage
#     unit, which must contain the field, lie within the object and, outside
#     unions, not overlap any ordinary member whose bytes the field's bits
#     do not overlap;
#   - sizeof of every tagged enum, its compatible type (with _Generic), and
#     the value and type (with _Generic) of every enumeration constant.
# Every mismatch is reported; the exit status is 1 if there is any.
#
# For a target other than x86-64 Linux, CFRONTEND_TARGET names it (lean-cfront
# --target), GCC is a compiler for it (also used as lean-cfront --cc), and
# CFRONTEND_RUN is the command that runs its programs (for example
# `qemu-aarch64 -L /usr/aarch64-linux-gnu`).
import os
import re
import shlex
import subprocess
import sys
import tempfile


def readelf(args, check=False):
    """readelf's output for `args`, with names as their bytes: in the C
    locale, as binutils 2.46's readelf cuts a name at its first multibyte
    character in a UTF-8 one (`a\\u00a8` became `a` and the byte 0xc2), and
    Python gives its children C.UTF-8 for the C locale (PEP 538); decoded
    as UTF-8 whatever the locale, with surrogates for bytes that are not,
    so that no name stops the check and the TLS stubs (written so) spell
    the names as the object does (#654)."""
    return subprocess.run(["readelf"] + args, capture_output=True, encoding="utf-8",
                          errors="surrogateescape", check=check,
                          env=dict(os.environ, LC_ALL="C")).stdout


GENERIC_TYPES = ["_Bool", "char", "signed char", "unsigned char", "short", "unsigned short",
                 "int", "unsigned int", "long", "unsigned long", "long long",
                 "unsigned long long", "__int128", "unsigned __int128"]


# The generated program's helpers, defined before it includes FILE.c, so
# that nothing the file declares changes them (#538): the file may declare
# a function named __builtin_memcpy, say, and GCC then calls that one for
# every later __builtin_memcpy in the unit, the check's too (glibc 2.43's
# <stdio.h> has a bit-field, _IO_FILE._flags2, which
# tests/emitc/progs/builtin_spelt_names.c then reached with a memcpy that
# copies nothing). The copies are loops, so that they name nothing; the one
# call, to __builtin_printf, precedes any declaration the file can make,
# and GCC binds a call to the builtin known where the call is
# (tests/layout/builtin_shadowing.c defines all four that the check used to
# call, each doing nothing).
PRELUDE = r"""static void __lcf_fill(void *p, unsigned char c, unsigned long n) {
  unsigned char *q = p;
  while (n--) *q++ = c;
}
static void __lcf_copy(void *d, const void *s, unsigned long n) {
  unsigned char *p = d;
  const unsigned char *q = s;
  while (n--) *p++ = *q++;
}
static int __lcf_streq(const char *a, const char *b) {
  while (*a && *a == *b) a++, b++;
  return *a == *b;
}
static void __lcf_mismatch(const char *a, const char *b, const char *c) {
  __builtin_printf("MISMATCH %s%s%s\n", a, b, c);
}
"""


def c_int(v):
    if -2 ** 63 <= v < 0:
        return "(-%dLL - 1)" % (-v - 1)
    if 0 <= v < 2 ** 64:
        return "%dULL" % v
    # A 128-bit value: there are no 128-bit integer constants.
    u = v % 2 ** 128
    e = "(((unsigned __int128)%dULL << 64) | %dULL)" % (u >> 64, u % 2 ** 64)
    return "((__int128)%s)" % e if v < 0 else e


def c_string(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def generic_name(expr):
    assocs = ", ".join('%s: "%s"' % (t, t) for t in GENERIC_TYPES)
    return "_Generic((%s), %s, default: \"other\")" % (expr, assocs)


def gcc_std(std):
    # GCC before 14 spells the C23 modes c2x and gnu2x.
    return {"c23": "c2x", "gnu23": "gnu2x"}.get(std, std)


# ---------------------------------------------------------------------------
# The inventory from DWARF.

DIE_RE = re.compile(r"^\s*<(\d+)><([0-9a-f]+)>: Abbrev Number: \d+(?: \((DW_TAG_\w+)\))?")
ATTR_RE = re.compile(r"^\s*<[0-9a-f]+>\s+(DW_AT_\w+)\s*:\s*(.*)$")
INDIRECT_RE = re.compile(r"^\(indirect[^)]*\):\s*")


def read_dies(obj):
    """The DIEs of an object file: a list of dicts with depth, offset, tag,
    attributes, and children (offsets)."""
    out = readelf(["--debug-dump=info", obj], check=True)
    dies = {}
    order = []
    stack = []
    cur = None
    for line in out.splitlines():
        m = DIE_RE.match(line)
        if m:
            depth, off, tag = int(m.group(1)), int(m.group(2), 16), m.group(3)
            if tag is None:  # a null entry closing a list of children
                cur = None
                continue
            cur = {"depth": depth, "off": off, "tag": tag, "attrs": {}, "children": []}
            while stack and stack[-1]["depth"] >= depth:
                stack.pop()
            if stack:
                stack[-1]["children"].append(off)
            stack.append(cur)
            dies[off] = cur
            order.append(off)
            continue
        m = ATTR_RE.match(line)
        if m and cur is not None:
            cur["attrs"][m.group(1)] = INDIRECT_RE.sub("", m.group(2)).strip()
    return dies, order


def ref(v):
    m = re.match(r"<0x([0-9a-f]+)>", v or "")
    return int(m.group(1), 16) if m else None


def dwarf_inventory(gcc, std, path, tmp):
    """Composites and enums GCC sees at file scope: (tagged composites
    {(kw, tag): paths}, list of path sets of untagged composites that a
    typedef or object reaches, tagged enums {tag}, enumerator names)."""
    obj = os.path.join(tmp, "inventory.o")
    c = subprocess.run([gcc, "-std=" + gcc_std(std), "-w", "-g", "-c",
                        "-fno-eliminate-unused-debug-types", "-o", obj, path],
                       capture_output=True, text=True)
    if c.returncode != 0:
        raise RuntimeError("GCC cannot compile the program for its debugging information:\n"
                           + c.stderr[:2000])
    dies, order = read_dies(obj)
    kinds = {"DW_TAG_structure_type": "struct", "DW_TAG_union_type": "union"}
    wrappers = ("DW_TAG_typedef", "DW_TAG_const_type", "DW_TAG_volatile_type",
                "DW_TAG_restrict_type", "DW_TAG_atomic_type")

    def strip(off):
        # Through typedefs and qualifiers, to the type itself.
        while off is not None and dies.get(off, {}).get("tag") in wrappers:
            off = ref(dies[off]["attrs"].get("DW_AT_type"))
        return off

    def paths(off, prefix=""):
        out = set()
        for ch in dies[off]["children"]:
            d = dies[ch]
            if d["tag"] != "DW_TAG_member":
                continue
            name = d["attrs"].get("DW_AT_name")
            t = strip(ref(d["attrs"].get("DW_AT_type")))
            td = dies.get(t, {})
            nested = td.get("tag") in kinds and "DW_AT_name" not in td["attrs"]
            if name is None:
                if nested:
                    out |= paths(t, prefix)
            else:
                out.add(prefix + name)
                if nested:
                    out |= paths(t, prefix + name + ".")
        return out

    tagged = {}
    untagged_roots = []
    enums = set()
    enumerators = set()
    roots = set()
    for off in order:
        d = dies[off]
        if d["depth"] != 1:
            continue
        if d["tag"] in ("DW_TAG_typedef", "DW_TAG_variable"):
            t = ref(d["attrs"].get("DW_AT_type"))
            for _ in range(16):
                t = strip(t)
                if t is None:
                    break
                td = dies[t]
                if td["tag"] in ("DW_TAG_pointer_type", "DW_TAG_array_type"):
                    t = ref(td["attrs"].get("DW_AT_type"))
                    continue
                if td["tag"] in kinds and "DW_AT_name" not in td["attrs"] \
                        and "DW_AT_declaration" not in td["attrs"]:
                    roots.add(t)
                break
    for off in order:
        d = dies[off]
        if d["depth"] != 1 or "DW_AT_declaration" in d["attrs"]:
            continue
        if d["tag"] in kinds:
            name = d["attrs"].get("DW_AT_name")
            if name in ("__va_list_tag", "__va_list"):
                # GCC's structure behind __builtin_va_list (`__va_list_tag`
                # on x86-64, `__va_list` on AArch64), which the frontend
                # has too (composite 0, docs/AST.md) but does not list;
                # valist.py checks its layout.
                continue
            if name is not None:
                tagged[(kinds[d["tag"]], name)] = paths(off)
            elif off in roots:
                untagged_roots.append(paths(off))
        elif d["tag"] == "DW_TAG_enumeration_type":
            if "DW_AT_name" in d["attrs"]:
                enums.add(d["attrs"]["DW_AT_name"])
            for ch in d["children"]:
                if dies[ch]["tag"] == "DW_TAG_enumerator":
                    enumerators.add(dies[ch]["attrs"].get("DW_AT_name"))
    return tagged, untagged_roots, enums, enumerators


def check_inventory(lines, inv):
    """Mismatches between the dump's inventory and GCC's."""
    tagged, untagged_roots, enums, enumerators = inv
    comp_paths = {}
    headers = set()
    for f in lines:
        if f[0] == "composite":
            headers.add((f[1], f[2]))
            comp_paths.setdefault((f[1], f[2]), set())
        elif f[0] in ("member", "bitfield"):
            comp_paths.setdefault((f[1], f[2]), set()).add(f[3])
    # Types declared outside file scope (in parameter lists), which the
    # program cannot name at file scope, are listed for the inventory only.
    scoped = {(f[2], f[3]) for f in lines if f[:2] == ["scoped", "composite"]}
    errs = []
    # Each composite needs its own record, which its size and alignment
    # probes come from; member rows alone do not make one.
    for key in sorted(comp_paths):
        if key not in headers:
            errs.append("%s %s has member rows but no composite record" % key)
    for key, ps in sorted(tagged.items()):
        if key in scoped:
            continue
        if key not in comp_paths:
            errs.append("GCC sees %s %s, which the frontend does not list" % key)
        elif comp_paths[key] != ps:
            errs.append("%s %s: GCC's member paths %s, the frontend's %s"
                        % (key[0], key[1], sorted(ps), sorted(comp_paths[key])))
    for key in comp_paths:
        if key[0] in ("struct", "union") and key not in tagged:
            errs.append("the frontend lists %s %s, which GCC does not see" % key)
    # GCC describes the copy of an untagged union that a typedef makes
    # transparent (glibc's __SOCKADDR_ARG, docs/AST.md, Transparent unions)
    # without its members: a transparent union of the frontend's that no
    # entry of GCC's matches exactly matches one of GCC's without members.
    transparent = {(f[1], f[2]) for f in lines if f[0] == "composite" and f[-1] == "transparent"}
    expected = [sorted(ps) for ps in untagged_roots]
    unmatched = []
    for k, ps in sorted(comp_paths.items()):
        if k[0] != "type":
            continue
        if sorted(ps) in expected:
            expected.remove(sorted(ps))
        else:
            unmatched.append((k, ps))
    listed = []
    for k, ps in unmatched:
        if k in transparent and [] in expected and ps:
            expected.remove([])
            continue
        listed.append(sorted(ps))
    listed.sort()
    expected.sort()
    if listed != expected:
        errs.append("untagged composites reached from typedefs and objects: GCC's member paths %s, "
                    "the frontend's %s" % (expected, listed))
    dump_enums = {f[1] for f in lines if f[0] == "enum"} | \
        {f[2] for f in lines if f[:2] == ["scoped", "enum"]}
    if dump_enums != enums:
        errs.append("tagged enums: GCC sees %s, the frontend lists %s"
                    % (sorted(enums), sorted(dump_enums)))
    dump_enumerators = {f[1] for f in lines if f[0] == "enumerator"} | \
        {f[2] for f in lines if f[:2] == ["scoped", "enumerator"]}
    if dump_enumerators != enumerators:
        errs.append("enumerators: GCC sees %s, the frontend lists %s"
                    % (sorted(enumerators), sorted(dump_enumerators)))
    return errs


# ---------------------------------------------------------------------------
# The facts.

def type_of(f):
    # `struct TAG`, `union TAG`, or `type TYPE` for an untagged composite.
    return f[2] if f[1] == "type" else "%s %s" % (f[1], f[2])


def main():
    if len(sys.argv) != 5:
        print("usage: crosscheck.py LEAN_CFRONT GCC STD FILE.c", file=sys.stderr)
        return 2
    cfront, gcc, std, path = sys.argv[1:]
    path = os.path.abspath(path)
    target = os.environ.get("CFRONTEND_TARGET")
    topts = ["--target=" + target, "--cc=" + gcc] if target else []
    r = subprocess.run([cfront] + topts + ["-std=" + std, "--emit=layout", path],
                       capture_output=True, text=True)
    if r.returncode != 0:
        print("FAIL %s [%s]: lean-cfront failed:\n%s" % (path, std, r.stderr), end="")
        return 1
    lines = [l.split() for l in r.stdout.splitlines() if l.strip()]
    body = []
    n = 0

    def check(cond_expr, msg):
        nonlocal n
        n += 1
        body.append('  if (!(%s)) { __lcf_mismatch(%s, "", ""); bad = 1; }'
                    % (cond_expr, c_string(msg)))

    ordinary = {}  # composite -> [(path, offset, size or None)]
    for f in lines:
        if f[0] == "member":
            size = None if f[7] == "flexible" else int(f[7])
            ordinary.setdefault(type_of(f), []).append((f[3], int(f[5]), size))

    for f in lines:
        kind = f[0]
        if kind == "composite":
            ty = type_of(f)
            size, align = int(f[4]), int(f[6])
            # An untagged composite that only aligned typedefs reach is
            # probed through one (`alias N`), whose alignment GCC's type
            # of the probe keeps: its own alignment is then checked as
            # max(own, N), its size and members as usual.
            if len(f) > 8 and f[7] == "alias":
                align = max(align, int(f[8]))
            check("sizeof(%s) == %d" % (ty, size), "sizeof(%s) != %d" % (ty, size))
            check("_Alignof(%s) == %d" % (ty, align), "_Alignof(%s) != %d" % (ty, align))
        elif kind == "member":
            ty = type_of(f)
            member, off = f[3], int(f[5])
            check("__builtin_offsetof(%s, %s) == %d" % (ty, member, off),
                  "offsetof(%s, %s) != %d" % (ty, member, off))
            if f[7] != "flexible":
                check("sizeof(((%s *)0)->%s) == %s" % (ty, member, f[7]),
                      "sizeof %s.%s != %s" % (ty, member, f[7]))
        elif kind == "bitfield":
            ty = type_of(f)
            member, bit, width, signed = f[3], int(f[5]), int(f[7]), f[9] == "1"
            uo, us, in_union = int(f[11]), int(f[12]), f[14] == "1"
            ones = "-1" if signed else c_int(2 ** width - 1)
            what = "bit-field %s.%s (bits %d..%d)" % (ty, member, bit, bit + width - 1)
            body.append("  {")
            body.append("    union { %s s; unsigned char b[sizeof(%s)]; } u;" % (ty, ty))
            body.append("    unsigned long i, count = 0;")
            # Exactly the claimed bits set: the field reads as all ones.
            body.append("    __lcf_fill(&u, 0, sizeof u);")
            body.append("    for (i = %d; i < %d; i++) u.b[i / 8] |= 1u << (i %% 8);" % (bit, bit + width))
            check("u.s.%s == %s" % (member, ones), what + ": does not read as all ones from its bits")
            # Every other bit set: the field reads as zero.
            body.append("    __lcf_fill(&u, 0xff, sizeof u);")
            body.append("    for (i = %d; i < %d; i++) u.b[i / 8] &= ~(1u << (i %% 8));" % (bit, bit + width))
            check("u.s.%s == 0" % member, what + ": does not read as zero without its bits")
            # Initialising it to -1 sets every claimed bit (other bits are
            # unspecified). An initialiser, not an assignment, so that a
            # const-qualified field (or one in a const member) can be probed.
            body.append("    { %s w = { .%s = -1 }; __lcf_copy(&u, &w, sizeof w); }" % (ty, member))
            body.append("    for (i = %d; i < %d; i++) count += u.b[i / 8] >> (i %% 8) & 1;" % (bit, bit + width))
            check("count == %d" % width, what + ": assigning -1 does not set all its bits")
            check("(u.s.%s < 0) == %d" % (member, int(signed)),
                  what + (": is not signed" if signed else ": is not unsigned"))
            body.append("  }")
            # The storage unit.
            n += 1
            if not (8 * uo <= bit and bit + width <= 8 * (uo + us)):
                print("FAIL %s [%s]: %s: unit %d+%d does not contain it" % (path, std, what, uo, us))
                return 1
            check("%d <= sizeof(%s)" % (uo + us, ty), what + ": its unit is not within the object")
            if not in_union:
                for (p2, off2, size2) in ordinary.get(ty, []):
                    end2 = "sizeof(%s)" % ty if size2 is None else str(off2 + size2)
                    # A member the field's bits do not overlap is outside its unit.
                    check("!(8 * (%s) <= %d || %d <= 8 * %d) || (%s <= %d || %d <= %d)"
                          % (end2, bit, bit + width, off2, end2, uo, uo + us, off2),
                          what + ": its unit %d+%d overlaps member %s" % (uo, us, p2))
        elif kind == "enum":
            ty = "enum %s" % f[1]
            size, compat = int(f[3]), " ".join(f[5:])
            check("sizeof(%s) == %d" % (ty, size), "sizeof(%s) != %d" % (ty, size))
            n += 1
            body.append('  if (!__lcf_streq(%s, "%s")) { __lcf_mismatch("compatible type of %s is ", %s, ", expected %s"); bad = 1; }'
                        % (generic_name("(%s)0" % ty), compat, ty, generic_name("(%s)0" % ty), compat))
        elif kind == "enumerator":
            name, value = f[1], int(f[3])
            ctype = " ".join(f[5:])
            check("(%s) == %s" % (name, c_int(value)), "value of %s != %d" % (name, value))
            n += 1
            body.append('  if (!__lcf_streq(%s, "%s")) { __lcf_mismatch("type of %s is ", %s, ", expected %s"); bad = 1; }'
                        % (generic_name(name), ctype, name, generic_name(name), ctype))
    with tempfile.TemporaryDirectory() as tmp:
        try:
            inv = dwarf_inventory(gcc, std, path, tmp)
        except (RuntimeError, subprocess.CalledProcessError) as e:
            print("FAIL %s [%s]: %s" % (path, std, e))
            return 1
        errs = check_inventory(lines, inv)
        if errs:
            print("FAIL %s [%s]: the inventory differs from GCC's:\n  %s" % (path, std, "\n  ".join(errs)))
            return 1
        src = os.path.join(tmp, "check.c")
        exe = os.path.join(tmp, "check")
        with open(src, "w") as out:
            # The program's own main, if any, is renamed; its functions are
            # never called, so references to undefined ones are ignored.
            out.write(PRELUDE)
            out.write('#define main __lcf_user_main\n#include "%s"\n#undef main\n' % path)
            out.write("int __lcf_layout_check(void) {\n  int bad = 0;\n")
            out.write("\n".join(body))
            out.write("\n  return bad;\n}\n")
            out.write("int main(void) { return __lcf_layout_check(); }\n")
        obj = os.path.join(tmp, "check.o")
        c = subprocess.run([gcc, "-std=" + gcc_std(std), "-w", "-c", "-o", obj, src],
                           capture_output=True, text=True)
        objs = [obj]
        if c.returncode == 0:
            # A unit of a multi-file program may refer to thread-local
            # objects defined in another unit. Ignoring those undefined
            # references crashes some linkers (binutils 2.46 for AArch64),
            # so they are given placeholder definitions (never accessed).
            syms = readelf(["-sW", obj])
            tls = sorted({l.split()[7] for l in syms.splitlines()
                          if len(l.split()) >= 8 and l.split()[3] == "TLS" and l.split()[6] == "UND"})
            if tls:
                stub = os.path.join(tmp, "tls.c")
                with open(stub, "w", encoding="utf-8", errors="surrogateescape") as out:
                    for name in tls:
                        out.write("__thread unsigned char %s[256] __attribute__((aligned(64)));\n" % name)
                objs.append(stub)
            c = subprocess.run([gcc, "-std=" + gcc_std(std), "-w", "-Wl,--unresolved-symbols=ignore-all",
                                "-o", exe] + objs, capture_output=True, text=True)
        if c.returncode != 0:
            print("FAIL %s [%s]: the generated check does not compile:\n%s"
                  % (path, std, c.stderr[:2000]), end="")
            return 1
        x = subprocess.run(shlex.split(os.environ.get("CFRONTEND_RUN", "")) + [exe],
                           capture_output=True, text=True)
        if x.returncode != 0 or "MISMATCH" in x.stdout:
            print("FAIL %s [%s]:\n%s" % (path, std, x.stdout), end="")
            return 1
    print("ok %s [%s]: %d checks" % (os.path.basename(path), std, n))
    return 0


if __name__ == "__main__":
    sys.exit(main())
