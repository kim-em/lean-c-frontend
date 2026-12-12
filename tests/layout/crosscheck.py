#!/usr/bin/env python3
# Layout and enum cross-check against GCC (PLAN.md, Testing 3, and Target: Enums).
#
# usage: crosscheck.py LEAN_CFRONT GCC STD FILE.c
#
# Runs `lean-cfront -std=STD --emit=layout FILE.c`, then generates a C program
# that includes FILE.c and checks, with GCC at -std=STD:
#   - sizeof and _Alignof of every tagged composite, and offsetof of every
#     ordinary member path (through anonymous and untagged nested members);
#   - for every bit-field, which bits of the object are set when the field is
#     set to all ones in a zeroed object (read through unsigned char);
#   - sizeof of every tagged enum, its compatible type (with _Generic), and
#     the value and type (with _Generic) of every enumeration constant.
# Every mismatch is reported; the exit status is 1 if there is any.
#
# For a target other than x86-64 Linux, LCF_TARGET names it (lean-cfront
# --target), GCC is a compiler for it (also used as lean-cfront --cc), and
# LCF_RUN is the command that runs its programs (for example
# `qemu-aarch64 -L /usr/aarch64-linux-gnu`).
import os
import shlex
import subprocess
import sys
import tempfile

GENERIC_TYPES = ["_Bool", "char", "signed char", "unsigned char", "short", "unsigned short",
                 "int", "unsigned int", "long", "unsigned long", "long long",
                 "unsigned long long", "__int128", "unsigned __int128"]


def c_int(v):
    if -2 ** 63 <= v < 0:
        return "(-%dLL - 1)" % (-v - 1)
    if 0 <= v < 2 ** 64:
        return "%dULL" % v
    # A 128-bit value: there are no 128-bit integer constants.
    u = v % 2 ** 128
    e = "(((unsigned __int128)%dULL << 64) | %dULL)" % (u >> 64, u % 2 ** 64)
    return "((__int128)%s)" % e if v < 0 else e


def generic_name(expr):
    assocs = ", ".join('%s: "%s"' % (t, t) for t in GENERIC_TYPES)
    return "_Generic((%s), %s, default: \"other\")" % (expr, assocs)


def main():
    if len(sys.argv) != 5:
        print(__doc__ or "usage: crosscheck.py LEAN_CFRONT GCC STD FILE.c", file=sys.stderr)
        return 2
    cfront, gcc, std, path = sys.argv[1:]
    path = os.path.abspath(path)
    target = os.environ.get("LCF_TARGET")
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
        body.append('  if (!(%s)) { __builtin_printf("MISMATCH %%s\\n", %s); bad = 1; }'
                    % (cond_expr, c_string(msg)))

    for f in lines:
        kind = f[0]
        if kind == "composite":
            ty = "%s %s" % (f[1], f[2])
            size, align = int(f[4]), int(f[6])
            check("sizeof(%s) == %d" % (ty, size), "sizeof(%s) != %d" % (ty, size))
            check("_Alignof(%s) == %d" % (ty, align), "_Alignof(%s) != %d" % (ty, align))
        elif kind == "member":
            ty = "%s %s" % (f[1], f[2])
            member, off = f[3], int(f[5])
            check("__builtin_offsetof(%s, %s) == %d" % (ty, member, off),
                  "offsetof(%s, %s) != %d" % (ty, member, off))
        elif kind == "bitfield":
            ty = "%s %s" % (f[1], f[2])
            member, bit, width = f[3], int(f[5]), int(f[7])
            n_bytes = "sizeof(%s)" % ty
            body.append("  {")
            body.append("    union { %s s; unsigned char b[sizeof(%s)]; } u;" % (ty, ty))
            body.append("    __builtin_memset(&u, 0, sizeof u);")
            body.append("    u.s.%s = -1;" % member)
            body.append("    unsigned long first = ~0ul, count = 0, last = 0;")
            body.append("    for (unsigned long i = 0; i < 8 * %s; i++)" % n_bytes)
            body.append("      if (u.b[i / 8] >> (i % 8) & 1) { if (first == ~0ul) first = i; last = i; count++; }")
            cond = ("first == %dul && count == %dul && last == %dul"
                    % (bit, width, bit + width - 1))
            msg = "bit-field %s.%s: expected bits %d..%d" % (ty, member, bit, bit + width - 1)
            n += 1
            body.append('    if (!(%s)) { __builtin_printf("MISMATCH %%s (got first %%lu, last %%lu, count %%lu)\\n", %s, first, last, count); bad = 1; }'
                        % (cond, c_string(msg)))
            body.append("  }")
        elif kind == "enum":
            ty = "enum %s" % f[1]
            size, compat = int(f[3]), " ".join(f[5:])
            check("sizeof(%s) == %d" % (ty, size), "sizeof(%s) != %d" % (ty, size))
            n += 1
            body.append('  if (__builtin_strcmp(%s, "%s") != 0) { __builtin_printf("MISMATCH compatible type of %s is %%s, expected %s\\n", %s); bad = 1; }'
                        % (generic_name("(%s)0" % ty), compat, ty, compat, generic_name("(%s)0" % ty)))
        elif kind == "enumerator":
            name, value = f[1], int(f[3])
            ctype = " ".join(f[5:])
            check("(%s) == %s" % (name, c_int(value)), "value of %s != %d" % (name, value))
            n += 1
            body.append('  if (__builtin_strcmp(%s, "%s") != 0) { __builtin_printf("MISMATCH type of %s is %%s, expected %s\\n", %s); bad = 1; }'
                        % (generic_name(name), ctype, name, ctype, generic_name(name)))
    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(tmp, "check.c")
        exe = os.path.join(tmp, "check")
        with open(src, "w") as out:
            # The program's own main, if any, is renamed; its functions are
            # never called, so references to undefined ones are ignored.
            out.write('#define main __lcf_user_main\n#include "%s"\n#undef main\n' % path)
            out.write("int __lcf_layout_check(void) {\n  int bad = 0;\n")
            out.write("\n".join(body))
            out.write("\n  return bad;\n}\n")
            out.write("int main(void) { return __lcf_layout_check(); }\n")
        # GCC before 14 spells the C23 modes c2x and gnu2x.
        gstd = {"c23": "c2x", "gnu23": "gnu2x"}.get(std, std)
        c = subprocess.run([gcc, "-std=" + gstd, "-w", "-Wl,--unresolved-symbols=ignore-all", "-o", exe, src], capture_output=True, text=True)
        if c.returncode != 0:
            print("FAIL %s [%s]: the generated check does not compile:\n%s"
                  % (path, std, c.stderr[:2000]), end="")
            return 1
        x = subprocess.run(shlex.split(os.environ.get("LCF_RUN", "")) + [exe],
                           capture_output=True, text=True)
        if x.returncode != 0 or "MISMATCH" in x.stdout:
            print("FAIL %s [%s]:\n%s" % (path, std, x.stdout), end="")
            return 1
    print("ok %s [%s]: %d checks" % (os.path.basename(path), std, n))
    return 0


def c_string(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


if __name__ == "__main__":
    sys.exit(main())
