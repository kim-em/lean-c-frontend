# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""A validator for the subset of JSON Schema (draft 2020-12) that
docs/ast.schema.json and docs/diagnostics.schema.json use.

Keywords: $schema, $id, $defs, $ref (to "#/$defs/NAME"), title,
description, type, const, enum, properties, required,
additionalProperties, items, prefixItems, minItems, maxItems, minimum,
maximum, pattern, oneOf. Any other keyword in a schema is an error, so the
validator never silently ignores a constraint.

Usage:
  schema.py SCHEMA FILE...        validate each FILE (one JSON document; a
                                  FILE.gz is read through gzip)
  schema.py --lines SCHEMA FILE...  validate each line of each FILE
  schema.py --kinds OUT SCHEMA FILE...
      validate each FILE, and append to OUT, one per line, each kind the
      documents have, with where the schema has it (`kinds`, below): the
      evidence of tests/json/typed_kinds.py that every kind is produced
  schema.py --self-test SCHEMA FILE
      check that FILE (an encoded AST) is valid and that each of a set of
      corrupted copies of it is rejected
"""
import copy
import gzip
import json
import re
import sys

KNOWN = {"$schema", "$id", "$defs", "$ref", "title", "description", "type", "const", "enum",
         "properties", "required", "additionalProperties", "items", "prefixItems", "minItems",
         "maxItems", "minimum", "maximum", "pattern", "oneOf"}


class Invalid(Exception):
    pass


def is_type(v, t):
    if t == "null":
        return v is None
    if t == "boolean":
        return isinstance(v, bool)
    if t == "string":
        return isinstance(v, str)
    if t == "array":
        return isinstance(v, list)
    if t == "object":
        return isinstance(v, dict)
    if t == "number":
        return isinstance(v, (int, float)) and not isinstance(v, bool)
    if t == "integer":
        return (isinstance(v, int) and not isinstance(v, bool)) or \
            (isinstance(v, float) and v.is_integer())
    raise Invalid(f"schema: unknown type {t!r}")


def same(a, b):
    """JSON equality: booleans are not numbers; 1 and 1.0 are equal."""
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and a == b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return a == b
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    return type(a) == type(b) and a == b


class Validator:
    def __init__(self, schema, kinds=False):
        self.root = schema
        self.patterns = {}
        # Each oneOf's alternatives by their constant `kind` (None: none).
        self.by_kind = {}
        self.check_schema(schema)
        # With `kinds`, each object that a schema with a `kind` (a constant,
        # or one of an enum) matches, in the alternative of each oneOf that
        # matches, as (place, kind): the place is the $defs entry the schema
        # is in, then the members from that entry's object to the schema,
        # such as `expr/lowering` for a builtin call's lowering in an
        # expression.
        self.kinds = [] if kinds else None

    def check_schema(self, s):
        if isinstance(s, bool):
            return
        if not isinstance(s, dict):
            raise Invalid(f"schema: not a schema: {s!r}")
        for k in s:
            if k not in KNOWN:
                raise Invalid(f"schema: unsupported keyword {k!r}")
        for k in ("properties", "$defs"):
            for sub in s.get(k, {}).values():
                self.check_schema(sub)
        for k in ("items", "additionalProperties"):
            if k in s:
                self.check_schema(s[k])
        for k in ("prefixItems", "oneOf"):
            for sub in s.get(k, []):
                self.check_schema(sub)
        if "$ref" in s:
            self.resolve(s["$ref"])

    def kind_of(self, s):
        """The constant `kind` of the objects schema `s` matches, or None."""
        if not isinstance(s, dict):
            return None
        k = s.get("properties", {}).get("kind")
        return k.get("const") if isinstance(k, dict) else None

    def resolve(self, r):
        m = re.fullmatch(r"#/\$defs/([A-Za-z0-9_]+)", r)
        if not m or m.group(1) not in self.root.get("$defs", {}):
            raise Invalid(f"schema: unresolvable $ref {r!r}")
        return self.root["$defs"][m.group(1)]

    def validate(self, v, s, path="$", place=("",)):
        """Raise Invalid, with the path of the offending value, unless `v`
        conforms to `s`. Keywords are checked in a fixed order, and the
        properties in the schema's order, so a `oneOf` branch for another
        `kind` fails at once. `place`: the $defs entry `s` is in and the
        members from it to `s`."""
        if s is True:
            return
        if s is False:
            raise Invalid(f"{path}: no value is allowed here")
        if "$ref" in s:
            self.validate(v, self.resolve(s["$ref"]), path, (s["$ref"].rsplit("/", 1)[1],))
        if "type" in s:
            ts = s["type"] if isinstance(s["type"], list) else [s["type"]]
            if not any(is_type(v, t) for t in ts):
                raise Invalid(f"{path}: expected {'/'.join(ts)}, found {json.dumps(v)[:60]}")
        if "const" in s and not same(v, s["const"]):
            raise Invalid(f"{path}: expected {json.dumps(s['const'])}, found {json.dumps(v)[:60]}")
        if "enum" in s and not any(same(v, e) for e in s["enum"]):
            raise Invalid(f"{path}: {json.dumps(v)[:60]} is not one of {s['enum']}")
        if isinstance(v, (int, float)) and not isinstance(v, bool):
            if "minimum" in s and v < s["minimum"]:
                raise Invalid(f"{path}: {v} is below the minimum {s['minimum']}")
            if "maximum" in s and v > s["maximum"]:
                raise Invalid(f"{path}: {v} is above the maximum {s['maximum']}")
        if isinstance(v, str) and "pattern" in s:
            p = self.patterns.get(s["pattern"])
            if p is None:
                p = self.patterns[s["pattern"]] = re.compile(s["pattern"])
            if not p.search(v):
                raise Invalid(f"{path}: {json.dumps(v)[:60]} does not match {s['pattern']}")
        if isinstance(v, dict):
            props = s.get("properties", {})
            for k, sub in props.items():
                if k in v:
                    self.validate(v[k], sub, f"{path}.{k}", place + (k,))
            for k in s.get("required", []):
                if k not in v:
                    raise Invalid(f"{path}: missing member {k!r}")
            if "additionalProperties" in s:
                for k in v:
                    if k not in props:
                        self.validate(v[k], s["additionalProperties"], f"{path}.{k}", place + (k,))
        if isinstance(v, list):
            if "minItems" in s and len(v) < s["minItems"]:
                raise Invalid(f"{path}: fewer than {s['minItems']} items")
            if "maxItems" in s and len(v) > s["maxItems"]:
                raise Invalid(f"{path}: more than {s['maxItems']} items")
            pre = s.get("prefixItems", [])
            for i, sub in enumerate(pre[:len(v)]):
                self.validate(v[i], sub, f"{path}[{i}]", place)
            if "items" in s:
                for i in range(len(pre), len(v)):
                    self.validate(v[i], s["items"], f"{path}[{i}]", place)
        if "oneOf" in s:
            errors, matched = [], 0
            alts = s["oneOf"]
            # An alternative whose `kind` is another constant than the
            # object's fails at that member: only the others are tried
            # (when there are any; otherwise all, for the error).
            if isinstance(v, dict) and isinstance(v.get("kind"), str):
                by_kind = self.by_kind.get(id(alts))
                if by_kind is None:
                    ks = [self.kind_of(sub) for sub in alts]
                    by_kind = self.by_kind[id(alts)] = {
                        k: [sub for sub, j in zip(alts, ks) if j in (None, k)] for k in set(ks)}
                same_kind = by_kind.get(v["kind"], by_kind.get(None))
                if same_kind:
                    alts = same_kind
            for sub in alts:
                mark = len(self.kinds) if self.kinds is not None else 0
                try:
                    self.validate(v, sub, path, place)
                    matched += 1
                except Invalid as e:
                    errors.append(str(e))
                    # (What a failed alternative matched is not the document's.)
                    if self.kinds is not None:
                        del self.kinds[mark:]
            if matched != 1:
                if matched > 1:
                    raise Invalid(f"{path}: matches {matched} alternatives of a oneOf")
                # Report the alternative that got furthest (its error has the
                # longest path), which is the one whose `kind` matched.
                raise Invalid(max(errors, key=lambda e: len(e.split(":")[0])))
        if self.kinds is not None and isinstance(v, dict) and "kind" in s.get("properties", {}):
            k = s["properties"]["kind"]
            if "const" in k or "enum" in k:
                self.kinds.append(("/".join(place), v["kind"]))


def load(path):
    # (A document compressed with gzip, as scripts/typed-roundtrip.sh keeps
    # them, is read through it.)
    with (gzip.open(path, "rt", encoding="utf-8") if path.endswith(".gz")
          else open(path, encoding="utf-8")) as f:
        return json.load(f)


# Corruptions of an encoded AST that the schema must reject. Each finds the
# first value (in document order) for which `select` holds and changes it.
def walk(v):
    yield v
    if isinstance(v, dict):
        for x in v.values():
            yield from walk(x)
    elif isinstance(v, list):
        for x in v:
            yield from walk(x)


def mutate(doc, select, change):
    d = copy.deepcopy(doc)
    for v in walk(d):
        if select(v):
            change(v)
            return d
    return None


def is_expr(v):
    return isinstance(v, dict) and "cat" in v


MUTATIONS = [
    ("an unknown version", lambda v: isinstance(v, dict) and "version" in v,
     lambda v: v.__setitem__("version", 2)),
    ("a document without its capabilities", lambda v: isinstance(v, dict) and "version" in v,
     lambda v: v.pop("capabilities")),
    ("an unknown capability", lambda v: isinstance(v, dict) and "version" in v,
     lambda v: v.__setitem__("capabilities", ["sizeof-erased-vm", "from-the-future"])),
    ("an erasedVM member that is false", lambda v: isinstance(v, dict) and v.get("kind") == "sizeofType",
     lambda v: v.__setitem__("erasedVM", False)),
    ("a missing member", is_expr, lambda v: v.pop("type")),
    ("an unknown member", is_expr, lambda v: v.__setitem__("extra", 1)),
    ("an unknown value category", is_expr, lambda v: v.__setitem__("cat", "xvalue")),
    ("an unknown expression kind", is_expr, lambda v: v.__setitem__("kind", "frobnicate")),
    ("a type index as a string", is_expr, lambda v: v.__setitem__("type", str(v["type"]))),
    ("a line number as a string", is_expr, lambda v: v["loc"].__setitem__(1, str(v["loc"][1]))),
    ("a short position", is_expr, lambda v: v["loc"].pop()),
    ("a small integer as a string", lambda v: isinstance(v, dict) and v.get("kind") == "intConst",
     lambda v: v.__setitem__("value", str(v["value"]))),
    ("a 16-digit integer below 2^53 as a string",
     lambda v: isinstance(v, dict) and v.get("kind") == "intConst",
     lambda v: v.__setitem__("value", "1000000000000000")),
    ("2^53 - 1 as a string", lambda v: isinstance(v, dict) and v.get("kind") == "intConst",
     lambda v: v.__setitem__("value", "9007199254740991")),
    ("an unsafe integer as a number", lambda v: isinstance(v, dict) and v.get("kind") == "intConst",
     lambda v: v.__setitem__("value", 2 ** 60)),
    ("a negative size", lambda v: isinstance(v, dict) and "hasFlexibleArray" in v,
     lambda v: v.__setitem__("size", -1)),
    ("a fractional size", lambda v: isinstance(v, dict) and "hasFlexibleArray" in v,
     lambda v: v.__setitem__("size", 1.5)),
    ("upper-case bit pattern", lambda v: isinstance(v, dict) and v.get("kind") == "floatConst",
     lambda v: v.__setitem__("bits", v["bits"].upper().replace("0X", "0x"))),
    ("a short bit pattern", lambda v: isinstance(v, dict) and v.get("kind") == "float64",
     lambda v: v.__setitem__("bits", v["bits"][:-1])),
    ("a boolean as a number", lambda v: isinstance(v, dict) and "isUnion" in v,
     lambda v: v.__setitem__("isUnion", 0)),
    ("an unknown integer kind", lambda v: isinstance(v, dict) and v.get("kind") == "int" and "k" in v,
     lambda v: v.__setitem__("k", "int256")),
    ("a 32-digit complex part (binary128: no complex type has it)",
     lambda v: isinstance(v, dict) and v.get("kind") == "complexConst",
     lambda v: v.__setitem__("re", "0x" + "0" * 32)),
    ("a 20-digit complex part (x87: no complex type has it)",
     lambda v: isinstance(v, dict) and v.get("kind") == "complexConst",
     lambda v: v.__setitem__("im", "0x" + "0" * 20)),
    ("a statement without its kind", lambda v: isinstance(v, dict) and v.get("kind") == "block",
     lambda v: v.pop("kind")),
    ("a file hash of a provenance from line markers",
     lambda v: isinstance(v, dict) and "sha256" in v and v.get("origin") == "include",
     lambda v: v.__setitem__("origin", "marker")),
    ("an upper-case file hash",
     lambda v: isinstance(v, dict) and "sha256" in v and v.get("origin") == "include",
     lambda v: v.__setitem__("sha256", v["sha256"].upper())),
]


ACCEPTED = [
    ("2^53 as a string", lambda v: isinstance(v, dict) and v.get("kind") == "intConst",
     lambda v: v.__setitem__("value", "9007199254740992")),
    ("-2^53 as a string", lambda v: isinstance(v, dict) and v.get("kind") == "intConst",
     lambda v: v.__setitem__("value", "-9007199254740992")),
    ("a 17-digit integer as a string", lambda v: isinstance(v, dict) and v.get("kind") == "intConst",
     lambda v: v.__setitem__("value", "10000000000000000")),
    ("a provenance from line markers, without a hash",
     lambda v: isinstance(v, dict) and "sha256" in v and v.get("origin") == "include",
     lambda v: (v.pop("sha256"), v.__setitem__("origin", "marker"))),
]


def self_test(schema_path, file):
    val = Validator(load(schema_path))
    doc = load(file)
    val.validate(doc, val.root)
    fails = 0
    for name, select, change in MUTATIONS:
        d = mutate(doc, select, change)
        if d is None:
            print(f"FAIL self-test: the sample has nothing to corrupt for '{name}'")
            fails += 1
            continue
        try:
            val.validate(d, val.root)
            print(f"FAIL self-test: the schema accepted {name}")
            fails += 1
        except Invalid:
            pass
    # Changes the schema must accept: the smallest magnitudes written as
    # strings.
    for name, select, change in ACCEPTED:
        d = mutate(doc, select, change)
        try:
            if d is None:
                raise Invalid("the sample has nothing to change")
            val.validate(d, val.root)
        except Invalid as e:
            print(f"FAIL self-test: the schema rejected {name}: {e}")
            fails += 1
    # The validator itself must reject a schema it does not understand.
    try:
        Validator({"type": "object", "uniqueItems": True})
        print("FAIL self-test: an unsupported keyword was accepted")
        fails += 1
    except Invalid:
        pass
    if fails:
        sys.exit(1)
    print(f"schema self-test: {len(MUTATIONS)} corruptions rejected")


def main():
    sys.setrecursionlimit(200000)
    args = sys.argv[1:]
    if args[0] == "--self-test":
        self_test(args[1], args[2])
        return
    kinds_out = None
    if args[0] == "--kinds":
        kinds_out, args = args[1], args[2:]
    lines = args[0] == "--lines"
    if lines:
        args = args[1:]
    val = Validator(load(args[0]), kinds=kinds_out is not None)
    bad = 0
    for f in args[1:]:
        try:
            if lines:
                with open(f, encoding="utf-8") as h:
                    for i, line in enumerate(h, 1):
                        try:
                            val.validate(json.loads(line), val.root, f"line {i}: $")
                        except ValueError as e:
                            raise Invalid(f"line {i}: not JSON: {e}")
            else:
                val.validate(load(f), val.root)
        except (Invalid, ValueError) as e:
            print(f"FAIL {f}: {e}")
            bad += 1
        if kinds_out is not None:
            with open(kinds_out, "a", encoding="utf-8") as h:
                for place, k in sorted(set(val.kinds)):
                    h.write(f"{place} {k} {f}\n")
            val.kinds = []
    if bad:
        sys.exit(1)


if __name__ == "__main__":
    import threading
    # Deeply nested documents need a deep Python stack.
    threading.stack_size(512 * 1024 * 1024)
    status = [1]

    def run():
        try:
            main()
            status[0] = 0
        except SystemExit as e:
            status[0] = e.code if isinstance(e.code, int) else 1

    t = threading.Thread(target=run)
    t.start()
    t.join()
    sys.exit(status[0])
