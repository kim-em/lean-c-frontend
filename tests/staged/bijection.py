# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""The bijection checker of issue #405: two outputs of
`--emit=json --diagnostics=json` (as tests/staged/run.sh hashes them: the
lines the frontend printed, then `exit N`) are the same but for a renaming
of the generated keys that preserves binding.

Usage:
  bijection.py OLD NEW            compare two outputs
  bijection.py --dirs OLD NEW     compare each file of the directory OLD
                                  with the file of the same name in NEW
                                  (and report the files only one has)
  bijection.py --self-test        check that the checker rejects a set of
                                  corruptions of a renaming (with the AST of
                                  tests/staged/bijection-sample.json)

What is compared:
  - the lines, in order: each line that is not an AST document (the
    diagnostics, as JSON, and the final `exit N`) byte for byte;
  - each AST document (`"format": "cfrontend/ast"`) under docs/ast.schema.json,
    in lockstep: every object has the same members in the same order, every
    array the same length, every number, boolean and null is equal, and
    every string is equal, but for the strings that are keys:
      * the symbols (the global namespace): `symbol` of a global, function,
        string, global reference (`varRef`), string literal, data item
        address and `vmStatic`, a global's `name` (a file-scope compound
        literal's is its symbol), `aliasOf`, and `usedExternals`;
      * the automatic objects of a function (one namespace for each
        function body, `functions[i]`, and each of `sharedFunctions[i]`):
        a local's `name`, a local reference, a compound literal's `name`,
        the bound of a variable length array type (`arrayLen.bound`), of a
        `vlaBound` statement and of a `vlaBoundExpr`, and the objects that
        `block`, `stmtExpr`, `forInit.decl`, `init`, `vlaAlloc`, `vlaFree`,
        `vlaExit` and `vmDecl` name;
    in each namespace, the pairs (old key, new key) met, at its definitions
    and at every reference, must form a bijection (each old key always
    becomes the same new key, and no two old keys become one), and a key
    that changes must be a generated one in both -- a symbol of a string or
    of an object of no linkage (an `asm` label, dotted or not, is the
    source's), an automatic object's name with a `.`, which no C
    identifier has -- the names that the source gives stay as they are;
  - the types, interned in each document's `types` table (an index for
    every type), are compared as the types they denote, wherever a type is
    referred to: two indices are the same type if the entries have the
    same kind and fields, their component types are the same (as indices,
    recursively) and their bounds correspond under the bijection of the
    function where the type is used. The tables themselves may differ:
    the renaming can make two types of the old table one (the bound
    `__vla_bound.4` of one function and `__vla_bound.7` of another are both
    `__vla_bound.0`). A type used outside every function body (in a
    global's initialiser, which can keep a pointer to a variable length
    array of the function that declares the global) is compared with the
    bijection of the function whose namespace has its bounds, after every
    function body is compared; old keys of a function are unique in the
    unit, as the old numbering was.
So declaration order, positions, diagnostics and the exit status must be
equal, and the only difference allowed is a renaming of generated keys
that keeps every reference bound to the definition it was bound to,
inside types too.

Exit status: 0 if every pair is the same up to a bijection, 1 otherwise.
With --dirs, a summary: how many pairs are byte-identical, how many differ
by a bijection (with the number of keys renamed in each namespace), and
the pairs that fail, each with the first difference.
"""
import json
import os
import re
import sys
import threading

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SCHEMA = os.path.join(ROOT, "docs", "ast.schema.json")

# The string members that are keys, by (definition, kind, member): `G` for
# the symbols, `L` for the automatic objects of the function being
# compared. Members of definitions without a `kind` have `None`.
KEYS = {
    ("function", None, "symbol"): "G",
    ("global", None, "symbol"): "G",
    ("global", None, "name"): "G",
    ("string", None, "symbol"): "G",
    ("varRef", "global", "symbol"): "G",
    ("expr", "stringLit", "symbol"): "G",
    ("dataItem", "addr", "symbol"): "G",
    ("stmt", "vmStatic", "symbol"): "G",
    ("attrs", None, "aliasOf"): "G",
    ("TOP", None, "usedExternals"): "G",
    ("local", None, "name"): "L",
    ("varRef", "local", "name"): "L",
    ("arrayLen", "variable", "bound"): "L",
    ("expr", "compoundLit", "name"): "L",
    ("expr", "vlaBoundExpr", "bound"): "L",
    ("expr", "stmtExpr", "locals"): "L",
    ("stmt", "block", "locals"): "L",
    ("forInit", "decl", "objects"): "L",
    ("stmt", "init", "name"): "L",
    ("stmt", "vlaAlloc", "name"): "L",
    ("stmt", "vlaBound", "bound"): "L",
    ("stmt", "vlaExit", "names"): "L",
    ("stmt", "vlaFree", "names"): "L",
    ("stmt", "vmDecl", "name"): "L",
}


class Mismatch(Exception):
    pass


# The context of the types used outside every function body (`Doc.finish`).
DEFERRED = ("deferred", -1)


def generated(k):
    return "." in k


def generated_symbols(doc):
    """The symbols of a document that the frontend generates: those of its
    strings and of its objects of no linkage (lifted block-scope statics and
    file-scope compound literals, which no `asm` label names). Every other
    symbol (a function's, an object's of linkage, a used external) is the
    source's, its name or its `asm` label, dotted or not."""
    syms = {st.get("symbol") for st in doc.get("strings", []) if isinstance(st, dict)}
    syms |= {g.get("symbol") for g in doc.get("globals", []) if isinstance(g, dict) and g.get("linkage") == "none"}
    return syms


class Bijection:
    """The pairs of keys of one namespace met so far; `gen` (for the
    symbols) the old and the new document's generated keys, or else a key
    is generated if it has a `.`."""

    def __init__(self, name, gen=None):
        self.name = name
        self.fwd = {}
        self.bwd = {}
        self.gen = gen

    def is_generated(self, k, side):
        return k in self.gen[side] if self.gen is not None else generated(k)

    def pair(self, o, n, path):
        if o != n and not (self.is_generated(o, 0) and self.is_generated(n, 1)):
            raise Mismatch(f"{path}: {o!r} became {n!r} ({self.name}), and only generated keys may change")
        m = self.fwd.get(o)
        if m is None:
            b = self.bwd.get(n)
            if b is not None:
                raise Mismatch(f"{path}: {o!r} and {b!r} both became {n!r} ({self.name})")
            self.fwd[o] = n
            self.bwd[n] = o
        elif m != n:
            raise Mismatch(f"{path}: {o!r} became {n!r} here and {m!r} elsewhere ({self.name})")

    def renamed(self):
        return sum(1 for o, n in self.fwd.items() if o != n)


class Schema:
    def __init__(self, path):
        with open(path, encoding="utf-8") as f:
            self.root = json.load(f)
        self.defs = self.root["$defs"]
        self.branch_cache = {}

    def deref(self, s):
        """`s` with its `$ref`s followed: the schema and the definition's
        name, if it is one."""
        name = None
        while isinstance(s, dict) and "$ref" in s:
            name = s["$ref"].rsplit("/", 1)[1]
            s = self.defs[name]
        return s, name

    def matches(self, a, v, exact):
        """Whether the value `v` takes the alternative `a`: by its `kind`
        when `exact` (an object of a definition with `kind` constants), else
        by its JSON type."""
        a, _ = self.deref(a)
        if isinstance(a, dict) and "oneOf" in a:
            return any(self.matches(x, v, exact) for x in a["oneOf"])
        k = a.get("properties", {}).get("kind", {}).get("const") if isinstance(a, dict) else None
        if exact:
            return k is not None and k == v["kind"]
        return k is None and fits(a, v)

    def branch(self, s, v):
        """The alternative of the `oneOf` `s` that the value `v` takes."""
        alts = s["oneOf"]
        tagged = isinstance(v, dict) and isinstance(v.get("kind"), str)
        key = (id(s), v["kind"] if tagged else type(v).__name__)
        b = self.branch_cache.get(key)
        if b is not None:
            return b
        for exact in ([True, False] if tagged else [False]):
            for a in alts:
                if self.matches(a, v, exact):
                    if tagged or not isinstance(v, (dict, list)):
                        pass
                    self.branch_cache[key] = a
                    return a
        raise Mismatch(f"no alternative for {json.dumps(v)[:60]}")


def fits(s, v):
    """Whether `v` has the JSON type of the schema `s` (enough to choose
    between alternatives without `kind`)."""
    if "const" in s:
        return v == s["const"]
    if "enum" in s:
        return v in s["enum"]
    t = s.get("type")
    if t is None:
        return True
    ts = t if isinstance(t, list) else [t]
    for t in ts:
        if t == "null" and v is None:
            return True
        if t == "string" and isinstance(v, str):
            return True
        if t == "boolean" and isinstance(v, bool):
            return True
        if t in ("integer", "number") and isinstance(v, (int, float)) and not isinstance(v, bool):
            return True
        if t == "array" and isinstance(v, list):
            return True
        if t == "object" and isinstance(v, dict):
            return True
    return False


def same_scalar(a, b):
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and a == b
    return type(a) == type(b) and a == b if not (isinstance(a, (int, float)) and isinstance(b, (int, float))) else a == b


class Doc:
    """The comparison of two AST documents."""

    def __init__(self, schema, old, new):
        self.S = schema
        self.old = old
        self.new = new
        self.G = Bijection("symbols", (generated_symbols(old), generated_symbols(new)))
        self.L = {}
        self.ot = old.get("types", [])
        self.nt = new.get("types", [])
        self.type_memo = set()
        self.deferred = []
        self.ctx = None

    def local(self, ctx):
        b = self.L.get(ctx)
        if b is None:
            b = self.L[ctx] = Bijection(f"objects of {ctx[0]}[{ctx[1]}]")
        return b

    def key(self, ns, o, n, path):
        if ns == "G":
            self.G.pair(o, n, path)
        elif self.ctx is DEFERRED:
            # A bound in a type used outside every function body: the old
            # key is that of one function (unique in the unit), whose
            # bijection gives the new one; a key of no function is kept.
            bs = self.owners.get(o, [])
            for bij in bs:
                if bij.fwd[o] != n:
                    raise Mismatch(f"{path}: {o!r} became {n!r} here and {bij.fwd[o]!r} in {bij.name}")
            if not bs and o != n:
                raise Mismatch(f"{path}: {o!r}, the object of no function, became {n!r}")
        elif self.ctx is None:
            # A local key outside a function body: only in a type, which
            # `types` handles; anywhere else it must not change.
            if o != n:
                raise Mismatch(f"{path}: the object {o!r} outside a function became {n!r}")
        else:
            self.local(self.ctx).pair(o, n, path)

    def types(self, a, b, path):
        """Indices `a` and `b` denote the same type in the context."""
        if not (isinstance(a, int) and isinstance(b, int)) or isinstance(a, bool) or isinstance(b, bool):
            raise Mismatch(f"{path}: a type that is not an index ({a!r}, {b!r})")
        if self.ctx is None:
            self.deferred.append((a, b, path))
            return
        self.type_pair(a, b, self.ctx, path)

    def type_pair(self, a, b, ctx, path):
        m = (a, b, ctx)
        if m in self.type_memo:
            return
        if not (0 <= a < len(self.ot) and 0 <= b < len(self.nt)):
            raise Mismatch(f"{path}: a type index out of range ({a}, {b})")
        saved = self.ctx
        self.ctx = ctx
        try:
            self.walk(self.ot[a], self.nt[b], {"$ref": "#/$defs/type"}, None, f"{path}<type {a}/{b}>")
        finally:
            self.ctx = saved
        self.type_memo.add(m)

    def finish(self):
        """The types used outside every function body, once every body is
        compared: each bound with the bijection of the function whose
        namespace has it (`DEFERRED`)."""
        self.owners = {}
        for ctx, bij in self.L.items():
            for o in bij.fwd:
                self.owners.setdefault(o, []).append(bij)
        for a, b, path in self.deferred:
            self.type_pair(a, b, DEFERRED, path)

    def walk(self, o, n, s, ns, path, where=("?", None)):
        """Compare `o` and `n`, values of the schema `s`; `ns` is the
        namespace of a string here (`KEYS`), `where` the definition and kind
        of the object whose member this is."""
        if isinstance(s, dict) and s.get("$ref") == "#/$defs/typeRef":
            self.types(o, n, path)
            return
        s, name = self.S.deref(s)
        if s is True:
            # (No schema: every string here must be equal, `ns` aside.)
            if os.environ.get("BIJECTION_DEBUG"): print("no schema at", path, file=sys.stderr)
            s = {}
        while isinstance(s, dict) and "oneOf" in s:
            try:
                b = self.S.branch(s, o)
            except Mismatch as e:
                raise Mismatch(f"{path}: {e} ({name})")
            if isinstance(b, dict) and b.get("$ref") == "#/$defs/typeRef":
                self.types(o, n, path)
                return
            s, name2 = self.S.deref(b)
            name = name2 or name
        if isinstance(o, dict):
            if not isinstance(n, dict):
                raise Mismatch(f"{path}: an object became {json.dumps(n)[:60]}")
            ko, kn = list(o.keys()), list(n.keys())
            if ko != kn:
                raise Mismatch(f"{path}: members {ko} became {kn}")
            if o.get("kind") != n.get("kind"):
                raise Mismatch(f"{path}: kind {o.get('kind')!r} became {n.get('kind')!r}")
            d = name if name is not None else where[0]
            kind = o.get("kind") if isinstance(o.get("kind"), str) else None
            props = s.get("properties", {})
            extra = s.get("additionalProperties", True)
            for k in ko:
                sub = props.get(k, extra)
                self.walk(o[k], n[k], sub, KEYS.get((d, kind, k)), f"{path}.{k}", (d, kind))
            return
        if isinstance(o, list):
            if not isinstance(n, list) or len(o) != len(n):
                raise Mismatch(f"{path}: an array of {len(o)} became {json.dumps(n)[:60]}")
            pre = s.get("prefixItems", [])
            items = s.get("items", True)
            for i in range(len(o)):
                sub = pre[i] if i < len(pre) else items
                self.walk(o[i], n[i], sub, ns, f"{path}[{i}]", where)
            return
        if isinstance(o, str):
            if not isinstance(n, str):
                raise Mismatch(f"{path}: {o!r} became {json.dumps(n)[:60]}")
            if ns is not None:
                self.key(ns, o, n, path)
            elif o != n:
                raise Mismatch(f"{path}: {o!r} became {n!r}")
            return
        if not same_scalar(o, n):
            raise Mismatch(f"{path}: {json.dumps(o)} became {json.dumps(n)}")

    def run(self):
        S = self.S
        o, n = self.old, self.new
        ko, kn = list(o.keys()), list(n.keys())
        if ko != kn:
            raise Mismatch(f"$: members {ko} became {kn}")
        props = S.root["properties"]
        for k in ko:
            if k == "types":
                # (Compared where they are used.)
                continue
            if k in ("functions", "sharedFunctions"):
                if len(o[k]) != len(n[k]):
                    raise Mismatch(f"$.{k}: {len(o[k])} became {len(n[k])}")
                for i in range(len(o[k])):
                    self.ctx = (k, i)
                    self.walk(o[k][i], n[k][i], {"$ref": "#/$defs/function"}, None, f"$.{k}[{i}]")
                self.ctx = None
                continue
            self.walk(o[k], n[k], props.get(k, True), KEYS.get(("TOP", None, k)), f"$.{k}", ("TOP", None))
        self.finish()


def lines_of(path):
    with open(path, "rb") as f:
        return f.read().split(b"\n")


def is_ast(line):
    return line.startswith(b'{"format":"cfrontend/ast"')


def compare(schema, old_path, new_path):
    """`None` when the outputs are byte-identical, else the bijections'
    statistics (a dict); raises Mismatch."""
    a, b = lines_of(old_path), lines_of(new_path)
    if a == b:
        return None
    if len(a) != len(b):
        raise Mismatch(f"{len(a)} lines became {len(b)}")
    stats = {"symbols": 0, "objects": 0, "namespaces": 0}
    for i, (x, y) in enumerate(zip(a, b)):
        if x == y:
            continue
        if not (is_ast(x) and is_ast(y)):
            raise Mismatch(f"line {i + 1} (not an AST document) differs: {x[:120]!r} became {y[:120]!r}")
        d = Doc(schema, json.loads(x), json.loads(y))
        d.run()
        stats["symbols"] += d.G.renamed()
        stats["objects"] += sum(b.renamed() for b in d.L.values())
        stats["namespaces"] += sum(1 for b in d.L.values() if b.renamed())
        stats["types"] = (len(d.ot), len(d.nt))
    return stats


def main(argv):
    schema = Schema(SCHEMA)
    if argv[:1] == ["--self-test"]:
        return self_test(schema)
    if argv[:1] == ["--dirs"] and len(argv) == 3:
        od, nd = argv[1], argv[2]
        names = sorted(set(os.listdir(od)) | set(os.listdir(nd)))
        same = renamed = 0
        failures = []
        only = []
        syms = objs = 0
        for nm in names:
            po, pn = os.path.join(od, nm), os.path.join(nd, nm)
            if not (os.path.exists(po) and os.path.exists(pn)):
                only.append(nm)
                continue
            try:
                st = compare(schema, po, pn)
            except (Mismatch, ValueError, RecursionError) as e:
                failures.append((nm, str(e)))
                continue
            if st is None:
                same += 1
            else:
                renamed += 1
                syms += st["symbols"]
                objs += st["objects"]
        total = same + renamed + len(failures)
        print(f"bijection: {total} pairs: {same} byte-identical, {renamed} the same up to a renaming of generated keys "
              f"({syms} symbols and {objs} automatic objects renamed), {len(failures)} failing; "
              f"{len(only)} in one directory only")
        for nm in only[:20]:
            print(f"  only in one: {nm}")
        for nm, e in failures:
            print(f"FAIL {nm}: {e}")
        if total == 0:
            print("FAIL: no pair compared")
        return 0 if not failures and not only and total > 0 else 1
    if len(argv) == 2:
        try:
            st = compare(schema, argv[0], argv[1])
        except (Mismatch, ValueError) as e:
            print(f"FAIL: {e}")
            return 1
        print("byte-identical" if st is None else f"the same up to a renaming: {st}")
        return 0
    sys.stderr.write(__doc__)
    return 2


def self_test(schema):
    """The checker accepts a renaming of a sample's generated keys and
    rejects each corruption of it."""
    path = os.path.join(ROOT, "tests", "staged", "bijection-sample.json")
    with open(path, encoding="utf-8") as f:
        sample = json.load(f)
    old = json.dumps(sample["old"], separators=(",", ":")).encode()
    new = json.dumps(sample["new"], separators=(",", ":")).encode()
    ok = True

    def run(a, b):
        d = Doc(schema, json.loads(a), json.loads(b))
        d.run()

    try:
        run(old, new)
        print("ok the renaming is accepted")
    except Mismatch as e:
        print(f"FAIL the renaming is rejected: {e}")
        ok = False
    for c in sample["corruptions"]:
        # (A fourth field "all": every occurrence replaced, else the first.)
        what, src, dst = c[:3]
        bad = new.replace(src.encode(), dst.encode(), -1 if c[3:] == ["all"] else 1)
        if bad == new:
            print(f"FAIL corruption {what!r} changes nothing")
            ok = False
            continue
        try:
            run(old, bad)
            print(f"FAIL corruption {what!r} is accepted")
            ok = False
        except (Mismatch, ValueError):
            print(f"ok corruption {what!r} is rejected")
    return 0 if ok else 1


if __name__ == "__main__":
    # (Deeply nested expressions: a large stack.)
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(1 << 29)
    result = []
    t = threading.Thread(target=lambda: result.append(main(sys.argv[1:])))
    t.start()
    t.join()
    sys.exit(result[0] if result else 1)
