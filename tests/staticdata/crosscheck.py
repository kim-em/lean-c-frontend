#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Static data cross-check (PLAN.md, Testing 4).

For every object the frontend defines in a test file, compile the original
with GCC and compare, per symbol:
  - the symbol's extent (size) and kind of section, read-only or writable,
    from the ELF section's flags (SHF_WRITE), not its name; or, for a
    common symbol (SHN_COMMON), its size and alignment;
  - its defined bits: every bit outside a relocation, unless the frontend
    marks it unspecified (a `defined` mask);
  - its relocations: their kind and width (an 8-byte absolute pointer is
    R_X86_64_64, or R_AARCH64_ABS64 on AArch64), and the target normalised to (object, offset), or to the
    string literal's contents and offset in it for anonymous strings; for
    the address of a label (GNU `&&L`, the item `label FUNCTION LABEL`),
    the target must be inside the function (GCC's own offset of the label
    is not compared).

A file whose first line names -fcommon is compiled with -fcommon by both
(#419); every other with GCC's -fno-common, the frontend's default.

Whole sections are never compared. Usage:
  crosscheck.py LEAN_CFRONT STD FILE...

GCC (default gcc), READELF and OBJCOPY select the tools. For a target other
than x86-64 Linux, CFRONTEND_TARGET names it (lean-cfront --target) and GCC is a
compiler for it (also lean-cfront's --cc), with its READELF and OBJCOPY.
Nothing is run, so no emulator is needed.

With CFRONTEND_CORPUS set (for programs not written for this check, such
as the --emit=c round-trip corpus, which checks the objects below on its
--emit=c output instead), three kinds of object are not compared:
block-scope statics (`x.N`) that GCC does not define uniquely by `x` (it
numbers them differently, and does not emit those of an inline definition
it does not emit); the `x.N` objects GCC creates
by itself (the read-only copies it initialises automatic aggregates from);
and aliases (a symbol GCC defines at the address of another of the
frontend's objects, or an unused static alias, which GCC does not emit:
an object without data that GCC does not define), which have no storage
of their own.

An address is accepted when it is GCC's in absolute terms (the same
section and offset), so that one past the end of an object (`m + 3`) may
be GCC's address of the object that follows it.
"""
import os
import re
import subprocess
import sys
import tempfile

GCC = os.environ.get("GCC", "gcc")
READELF = os.environ.get("READELF", "readelf")
OBJCOPY = os.environ.get("OBJCOPY", "objcopy")
TARGET = os.environ.get("CFRONTEND_TARGET")


def gccstd(std):
    return {"c23": "c2x", "gnu23": "gnu2x"}.get(std, std)


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def readelf(args):
    """readelf's output for `args`, with names as their bytes: in the C
    locale, as binutils 2.46's readelf cuts a name at its first multibyte
    character in a UTF-8 one (`a\\u00a8` became `a` and the byte 0xc2), and
    Python gives its children C.UTF-8 for the C locale (PEP 538); decoded
    as UTF-8 whatever the locale, as the frontend's names are, with
    surrogates for bytes that are not (#654)."""
    return run([READELF] + args, encoding="utf-8", errors="surrogateescape",
               env=dict(os.environ, LC_ALL="C"))


def fcommon(path):
    """Whether the file's first line names -fcommon (#419): then both the
    frontend and GCC are given it, and otherwise GCC -fno-common, its
    default since GCC 10, as the frontend's."""
    with open(path, encoding="utf-8", errors="replace") as f:
        return "-fcommon" in f.readline()


def frontend_data(binary, std, path):
    topts = [f"--target={TARGET}", f"--cc={GCC}"] if TARGET else []
    if fcommon(path):
        topts.append("-fcommon")
    # Warnings are not failures: GCC gives the same ones (target.c's
    # multi-character constant).
    r = run([binary] + topts + [f"-std={std}", "-w", "--emit=data", path])
    if r.returncode != 0 or r.stderr.strip():
        raise RuntimeError("lean-cfront failed:\n" + r.stderr)
    objects, strings = {}, {}
    cur = None
    for line in r.stdout.splitlines():
        w = line.split()
        if line.startswith("object "):
            cur = {"name": w[1], "size": int(w[2]), "kind": w[3],
                   "const_volatile": w[4:] == ["const-volatile"], "items": []}
            if w[3] == "common":
                # A common symbol: its alignment follows.
                cur["align"] = int(w[4])
            objects[w[1]] = cur
        elif line.startswith("string "):
            es = int(w[2])
            data = b"".join(int(u).to_bytes(es, "little") for u in w[3:])
            strings[w[1]] = data
        elif line.startswith("  defined "):
            # The bits C specifies, one mask byte per byte of the object,
            # in hexadecimal; without it, every bit is compared.
            cur["mask"] = bytes.fromhex(w[1])
        elif line.startswith("  "):
            cur["items"].append(w)
    # Mutation self-tests (run.sh): perturb the frontend's data, which the
    # comparison must then reject.
    mutate = os.environ.get("CFRONTEND_MUTATE")
    items = [it for o in objects.values() for it in o["items"]]
    try:
        mutate_data(mutate, objects, strings, items)
    except StopIteration:
        raise MutationImpossible(f"mutation '{mutate}': the file has nothing it applies to")
    return objects, strings


class MutationImpossible(Exception):
    pass


def mutated(name):
    """Report the object a mutation changed, which run.sh then expects the
    comparison to name."""
    print(f"mutated {name}")


def mutate_data(mutate, objects, strings, items):
    if mutate == "int":
        it = next(it for it in items if it[0] == "int")
        it[2] = str(int(it[2]) ^ 1)
    elif mutate == "addr":
        it = next(it for it in items if it[0] == "addr")
        it[2] = str(int(it[2]) + 4)
    elif mutate == "size":
        o = next(o for o in objects.values() if o["items"])
        o["items"].append(["zeros", "1"])
    elif mutate == "string":
        k = next(iter(strings))
        strings[k] = strings[k][:-2] + b"?" + strings[k][-1:]
    elif mutate == "string-addend":
        # Past the end of every string literal.
        for it in items:
            if it[0] == "addr" and it[1] in strings:
                it[2] = "999"
    elif mutate == "common-align":
        # An alignment GCC's does not satisfy: twice GCC's would do, but
        # ours is at most GCC's, so 128 times ours is beyond it.
        o = next(o for o in objects.values() if o["kind"] == "common")
        o["align"] *= 128
        mutated(o["name"])
    elif mutate == "common-size":
        o = next(o for o in objects.values() if o["kind"] == "common")
        o["size"] += 1
        mutated(o["name"])
    elif mutate == "common-kind":
        # A common symbol taken for an ordinary zero definition.
        o = next(o for o in objects.values() if o["kind"] == "common")
        o["kind"] = "zero"
        mutated(o["name"])
    elif mutate == "common-undefined":
        # A common symbol taken for a declaration only.
        o = next(o for o in objects.values() if o["kind"] == "common")
        o["kind"] = "undefined"
        mutated(o["name"])
    elif mutate == "common-missing":
        # A common symbol left out.
        o = next(o for o in objects.values() if o["kind"] == "common")
        del objects[o["name"]]
        mutated(o["name"])
    elif mutate == "not-common":
        # An ordinary tentative definition taken for a common symbol.
        o = next(o for o in objects.values() if o["kind"] == "zero" and not o["items"])
        o["kind"] = "common"
        o["align"] = 4
        mutated(o["name"])
    elif mutate == "static-target":
        # The address of a file-scope object taken for that of a block-scope
        # static of its name, `x.N`, which hides it.
        it = next(it for it in items if it[0] == "addr" and it[1] not in strings and any(
            n != it[1] and base_name(n) == it[1] for n in objects))
        it[1] = next(n for n in objects if n != it[1] and base_name(n) == it[1])
    elif mutate == "string-end":
        # One past the end of a string literal (a valid address) instead of
        # its start.
        it = next(it for it in items if it[0] == "addr" and it[1] in strings and it[2] == "0")
        it[2] = str(len(strings[it[1]]))


# The relocations an initialiser may need, with the width of the field
# each one writes. The frontend's `addr` items are 8-byte absolute
# addresses (R_X86_64_64 on x86-64, R_AARCH64_ABS64 on AArch64).
RELOC_WIDTH = {"R_X86_64_64": 8, "R_X86_64_32": 4, "R_X86_64_32S": 4,
               "R_X86_64_PC64": 8, "R_X86_64_PC32": 4, "R_X86_64_16": 2, "R_X86_64_8": 1,
               "R_AARCH64_ABS64": 8, "R_AARCH64_ABS32": 4, "R_AARCH64_ABS16": 2,
               "R_AARCH64_PREL64": 8, "R_AARCH64_PREL32": 4, "R_AARCH64_PREL16": 2}
ADDR_RELOC = "R_AARCH64_ABS64" if TARGET == "aarch64-linux" else "R_X86_64_64"


def elf(path):
    """Sections, symbols and relocations of an object file. `sections` maps
    index to name; `secinfo` maps name to its type, flags and `sh_info`."""
    sections, secinfo = {}, {}
    for line in readelf(["-SW", path]).stdout.splitlines():
        # [Nr] Name Type Address Off Size ES Flg Lk Inf Al (Flg may be empty)
        m = re.match(r"\s*\[\s*(\d+)\]\s+(\S+)\s+(\S+)\s+[0-9a-f]+\s+[0-9a-f]+\s+[0-9a-f]+"
                     r"\s+[0-9a-f]+\s+([A-Za-z]*)\s+\d+\s+(\d+)\s+\d+\s*$", line)
        if m:
            # readelf prints a control character in a name as ^X (^? for
            # DEL); objcopy needs the name itself.
            name = re.sub(r"\^([@-_?])", lambda c: chr(ord(c.group(1)) ^ 0x40), m.group(2))
            sections[int(m.group(1))] = name
            secinfo[name] = {"type": m.group(3), "flags": m.group(4),
                             "info": int(m.group(5))}
    symbols = []
    for line in readelf(["-sW", path]).stdout.splitlines():
        w = line.split()
        if len(w) >= 7 and w[0].endswith(":") and w[0][:-1].isdigit():
            name = w[7] if len(w) >= 8 else ""
            ndx = w[6]
            # (readelf prints a size of 100000 or more in hexadecimal, `0x186a00`.)
            symbols.append({"value": int(w[1], 16), "size": int(w[2], 0), "type": w[3],
                            "bind": w[4], "ndx": ndx, "name": name,
                            "section": sections.get(int(ndx)) if ndx.isdigit() else None})
    relocs = {}
    cur = None
    for line in readelf(["-rW", path]).stdout.splitlines():
        m = re.match(r"Relocation section '(\S+)'", line)
        if m:
            # The section a relocation section applies to is its sh_info.
            cur = sections.get(secinfo.get(m.group(1), {}).get("info"))
            if cur is None:
                raise RuntimeError(f"relocation section {m.group(1)}: no target section")
            relocs[cur] = []
            continue
        w = line.split()
        if cur and len(w) >= 5 and re.fullmatch(r"[0-9a-f]+", w[0]):
            # Offset Info Type Sym.Value Sym.Name + Addend
            rest = line.split(None, 4)[4]
            m2 = re.match(r"(\S+)\s*([+-])\s*([0-9a-f]+)", rest)
            if not m2:
                raise RuntimeError(f"unparsed relocation: {line}")
            addend = int(m2.group(3), 16) * (1 if m2.group(2) == "+" else -1)
            relocs[cur].append({"offset": int(w[0], 16), "type": w[2],
                                "symvalue": int(w[3], 16), "sym": m2.group(1), "addend": addend})
    return sections, secinfo, symbols, relocs


def section_bytes(path, name, cache, secinfo):
    if secinfo[name]["type"] == "NOBITS":
        return None  # all zero; the caller knows the extent
    if name not in cache:
        with tempfile.NamedTemporaryFile(delete=False) as f:
            out = f.name
        r = run([OBJCOPY, "-O", "binary", f"--only-section={name}", path, out])
        with open(out, "rb") as f:
            cache[name] = f.read() if r.returncode == 0 else b""
        os.unlink(out)
    return cache[name]


def base_name(sym):
    """GCC names a block-scope static `x.N`; the frontend `x.f.N`, qualified
    by its function `f` (issue #405). Compare them by `x`."""
    return sym.split(".")[0] if "." in sym and not sym.startswith(".") else sym


def identity(sym):
    """The object a symbol names, as `base_name` compares them but with a
    file-scope `x` apart from a block-scope static `x.N` (one that hides
    it): its base name, and whether it is such a static."""
    return (base_name(sym), base_name(sym) != sym)


def check_file(binary, std, path):
    errors = []
    objects, strings = frontend_data(binary, std, path)
    with tempfile.TemporaryDirectory() as tmp:
        obj = os.path.join(tmp, "t.o")
        common = "-fcommon" if fcommon(path) else "-fno-common"
        r = run([GCC, f"-std={gccstd(std)}", "-O0", common, "-w", "-c", path, "-o", obj])
        if r.returncode != 0:
            return [f"GCC failed:\n{r.stderr}"]
        sections, secinfo, symbols, relocs = elf(obj)
        cache = {}
        # (Not the private labels of Clang's string literals, `.L.str.N`,
        # which are anonymous objects: addressed by section and offset.)
        defined = [s for s in symbols if s["section"] and s["type"] in ("OBJECT", "FUNC", "TLS")
                   and not s["name"].startswith(".L")]
        by_name = {}
        for s in defined:
            by_name.setdefault(base_name(s["name"]), []).append(s)

        def gcc_symbol(ours):
            c = by_name.get(base_name(ours), [])
            # A file-scope `x` and a block-scope static `x.N` (one that
            # hides it): the one of the same kind.
            if len(c) > 1:
                c = [s for s in c if (s["name"] == ours) or
                     ("." in ours and base_name(s["name"]) != s["name"])]
            return c[0] if len(c) == 1 else None

        def gcc_absolute(r):
            """(section, offset) of a GCC relocation target."""
            named = [s for s in symbols if s["name"] == r["sym"] and s["section"]]
            if named:
                return (named[0]["section"], named[0]["value"] + r["addend"])
            return (r["sym"], r["addend"])

        def normalise_gcc_target(r):
            """(kind, x, offset) for a GCC relocation target."""
            sym = r["sym"]
            sec = None
            addr = r["addend"]
            named = [s for s in symbols if s["name"] == sym and s["section"]]
            if named and named[0]["type"] in ("OBJECT", "FUNC", "TLS") and not sym.startswith(".L"):
                return ("sym", identity(sym), addr)
            if named:  # a section symbol
                sec = named[0]["section"]
                addr += named[0]["value"]
            elif sym in sections.values():
                sec = sym
            if sec is None:
                return ("sym", identity(sym), addr)
            for s in defined:
                if s["section"] == sec and s["value"] <= addr < s["value"] + max(s["size"], 1):
                    return ("sym", identity(s["name"]), addr - s["value"])
            # An anonymous string literal: the section and the address in it.
            return ("section", sec, addr)

        corpus = bool(os.environ.get("CFRONTEND_CORPUS"))
        # GCC's common symbols (SHN_COMMON, `COM`) have no section, so they
        # are not among `defined`: their value is their alignment.
        gcc_common = {s["name"]: s for s in symbols if s["ndx"] == "COM"}
        for name, o in objects.items():
            g = gcc_symbol(name)
            # Common symbols first: no exemption applies to them.
            com = gcc_common.get(name)
            if o["kind"] == "common":
                if g is not None or com is None:
                    errors.append(f"{name}: a common symbol, but GCC does not make it one")
                elif com["size"] != o["size"] or com["value"] % o["align"] != 0:
                    # The frontend's alignment is the ABI's minimum (or the
                    # explicit one), which GCC may exceed for speed (a
                    # 16-byte structure is 16-aligned on x86-64), as for
                    # other objects (align.sh).
                    errors.append(f"{name}: common, size {o['size']} and alignment {o['align']}, "
                                  f"GCC size {com['size']} and alignment {com['value']}")
                continue
            if com is not None:
                errors.append(f"{name}: {o['kind']}, but GCC makes it a common symbol")
                continue
            if corpus and g is None and "." in name:
                continue
            if corpus and g is None and o["kind"] == "zero" and not o["items"] \
                    and not by_name.get(base_name(name)):
                continue
            if corpus and g is not None and o["kind"] != "undefined" and any(
                    s is not g and s["section"] == g["section"] and s["value"] == g["value"]
                    and base_name(s["name"]) in {base_name(n) for n in objects}
                    for s in defined):
                continue
            if o["kind"] == "undefined":
                if g is not None and g["section"]:
                    errors.append(f"{name}: declared only, but GCC defines it")
                continue
            if g is None:
                errors.append(f"{name}: GCC has no unique definition of this object")
                continue
            if g["size"] != o["size"]:
                errors.append(f"{name}: size {o['size']}, GCC {g['size']}")
                continue
            sec = g["section"]
            info = secinfo[sec]
            # Read-only: the section is not writable, or it is relro data
            # (writable in the object file only to be relocated; the linker
            # places .data.rel.ro* in the PT_GNU_RELRO segment, by name).
            ro = "W" not in info["flags"] or sec == ".data.rel.ro" \
                or sec.startswith(".data.rel.ro.")
            if o["const_volatile"]:
                # A const object with a volatile part stays writable; GCC 11
                # agrees, GCC 15 puts it in .rodata. Either GCC section is
                # accepted, but its contents are still compared.
                pass
            elif (o["kind"] == "rodata") != ro:
                errors.append(f"{name}: {o['kind']}, but GCC puts it in {sec}")
            # Thread-local by the ELF metadata (a TLS symbol, in a section
            # with the TLS flag), not the section's name: a `section`
            # attribute can name it anything.
            tls = g["type"] == "TLS" or "T" in info["flags"]
            if o["kind"].startswith("tls-") != tls:
                errors.append(f"{name}: {o['kind']}, but GCC puts it in {sec}")
            if info["type"] == "NOBITS":
                gbytes = bytes(g["size"])
            else:
                gbytes = section_bytes(obj, sec, cache, secinfo)[g["value"]:g["value"] + g["size"]]
            grel = {r["offset"] - g["value"]: r for r in relocs.get(sec, [])
                    if g["value"] <= r["offset"] < g["value"] + g["size"]}
            # Our bytes and relocations.
            ours = bytearray()
            orel = {}
            for it in o["items"]:
                if it[0] == "zeros":
                    ours += bytes(int(it[1]))
                elif it[0] == "int":
                    ours += int(it[2]).to_bytes(int(it[1]), "little")
                elif it[0] == "f32":
                    ours += int(it[1]).to_bytes(4, "little")
                elif it[0] == "f64":
                    ours += int(it[1]).to_bytes(8, "little")
                elif it[0] == "f80":
                    # The 10 bytes of the x87 pattern and 6 of padding.
                    ours += int(it[1]).to_bytes(10, "little") + bytes(6)
                elif it[0] == "f128":
                    ours += int(it[1]).to_bytes(16, "little")
                elif it[0] == "addr":
                    orel[len(ours)] = (it[1], int(it[2]))
                    ours += bytes(8)
                elif it[0] == "label":
                    orel[len(ours)] = (it[1], None)
                    ours += bytes(8)
            if o["kind"] in ("zero", "tls-zero") and not o["items"]:
                ours = bytearray(o["size"])
            if len(ours) != o["size"]:
                errors.append(f"{name}: flattened data covers {len(ours)} bytes, not {o['size']}")
                continue
            mask = o.get("mask", b"\xff" * o["size"])
            if len(mask) != o["size"]:
                errors.append(f"{name}: defined mask covers {len(mask)} bytes, not {o['size']}")
                continue
            if os.environ.get("CFRONTEND_MUTATE") == "unspecified":
                # Flip every bit C leaves unspecified, which the comparison
                # must then ignore.
                ours = bytearray(b ^ (~m & 0xff) for b, m in zip(ours, mask))
            # The bytes each GCC relocation writes; they are compared as
            # relocations, not as bytes.
            relocated = set()
            for off, r in grel.items():
                w = RELOC_WIDTH.get(r["type"])
                if w is None:
                    errors.append(f"{name}+{off}: unexpected relocation {r['type']}")
                    w = 8
                relocated.update(range(off, off + w))
            for off in sorted(set(orel) | set(grel)):
                if off not in grel:
                    errors.append(f"{name}+{off}: an address here, GCC has none")
                    continue
                if off not in orel:
                    errors.append(f"{name}+{off}: GCC has an address here ({grel[off]['sym']}), we do not")
                    continue
                if grel[off]["type"] != ADDR_RELOC:
                    errors.append(f"{name}+{off}: an 8-byte absolute address, GCC "
                                  f"{grel[off]['type']}")
                    continue
                kind, x, goff = normalise_gcc_target(grel[off])
                # (For the messages: a block-scope static as `x.N`.)
                xs = (x[0] + (".N" if x[1] else "")) if kind == "sym" else x
                sym, oo = orel[off]
                if oo is None:
                    # A label of the function `sym`: somewhere in its code.
                    if (kind, x) != ("sym", identity(sym)):
                        errors.append(f"{name}+{off}: the address of a label of {sym}, GCC {kind} {xs}+{goff}")
                elif sym in strings:
                    lit = strings[sym]
                    # Anywhere in the literal, or one past its end; the literal
                    # starts `oo` bytes before GCC's target and must be there
                    # in full.
                    if not 0 <= oo <= len(lit):
                        errors.append(f"{name}+{off}: address {oo} bytes into string {lit!r}, "
                                      f"outside it")
                        continue
                    start = goff - oo
                    got = None
                    if kind == "section" and start >= 0:
                        data = section_bytes(obj, x, cache, secinfo)
                        got = bytes(len(lit)) if data is None else data[start:start + len(lit)]
                    if got != lit:
                        errors.append(f"{name}+{off}: address {oo} bytes into string {lit!r}, "
                                      f"GCC {kind} {xs}+{goff}"
                                      + ("" if got is None else f" ({got!r} from {oo} bytes before)"))
                elif (kind, x, goff) != ("sym", identity(sym), oo) and not (
                        gcc_symbol(sym) is not None and
                        (gcc_symbol(sym)["section"], gcc_symbol(sym)["value"] + oo) == gcc_absolute(grel[off])):
                    errors.append(f"{name}+{off}: address {sym}+{oo}, GCC {xs}+{goff}")
            for i in range(o["size"]):
                if i in relocated:
                    continue
                if (gbytes[i] ^ ours[i]) & mask[i]:
                    errors.append(f"{name}: byte {i} is {ours[i]:#04x}, GCC {gbytes[i]:#04x}"
                                  + ("" if mask[i] == 0xff else f" (defined bits {mask[i]:#04x})"))
                    break
        # Every object GCC defines must be one of ours. ELF mapping symbols
        # ($d, $x) are not objects, although on AArch64 the assembler types
        # those in TLS sections as TLS.
        ours_names = {base_name(n) for n in objects}
        for n in gcc_common:
            if n not in objects:
                errors.append(f"GCC makes {n} a common symbol, the frontend has no such object")
        for s in defined:
            if s["type"] in ("OBJECT", "TLS") and base_name(s["name"]) not in ours_names \
                    and not s["name"].startswith("$") \
                    and not s["name"].startswith("__func__") and not s["name"].startswith("__PRETTY") \
                    and not (corpus and "." in s["name"]):
                errors.append(f"GCC defines {s['name']}, the frontend does not")
    return errors


def main():
    binary, std, files = sys.argv[1], sys.argv[2], sys.argv[3:]
    fail = 0
    for f in files:
        try:
            errs = check_file(binary, std, f)
        except RuntimeError as e:
            errs = [str(e)]
        except MutationImpossible as e:
            print(f"FAIL {os.path.basename(f)} [{std}]: {e}")
            sys.exit(3)
        if errs:
            fail = 1
            print(f"FAIL {os.path.basename(f)} [{std}]:")
            for e in errs[:20]:
                print("  " + e)
        else:
            print(f"ok {os.path.basename(f)} [{std}]")
    sys.exit(fail)


if __name__ == "__main__":
    main()
