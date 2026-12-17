# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Derive the JSON Schema of the typed source tree's encoding
(docs/typed-source.schema.json, `--emit=typed-json`) from the AST's
(docs/ast.schema.json): the encodings differ only as docs/AST.md, *The
typed source tree*, says (the format name, a `span` member on every
expression, the `paren` and `sizeofExpr` nodes and the optional
`earlyAtomics`).

Usage: typed_schema.py AST_SCHEMA OUT     write the derived schema
       typed_schema.py --check AST_SCHEMA TYPED_SCHEMA
                                          fail unless TYPED_SCHEMA is the
                                          derived schema
"""
import copy
import json
import sys


def derive(ast):
    s = copy.deepcopy(ast)
    s["$id"] = "https://github.com/kim-em/lean-c-frontend/docs/typed-source.schema.json"
    s["title"] = "The JSON encoding of LeanCFrontend's typed source tree, version 1"
    s["description"] = (
        "Written by lean-cfront --emit=typed-json. See docs/AST.md, section The typed source tree. "
        "Derived from docs/ast.schema.json by tests/json/typed_schema.py; like it, strict, and "
        "version 1 is not frozen.")
    s["properties"]["format"] = {"const": "cfrontend/typed-source"}
    s["properties"]["earlyAtomics"] = {"const": True}
    defs = s["$defs"]
    # Static initialisers hold AST expressions (evaluated by typing): they
    # keep the AST's definitions, as astExpr, astInitStep and astStmt.
    ast_names = {"expr": "astExpr", "initStep": "astInitStep", "stmt": "astStmt"}

    def to_ast(x):
        if isinstance(x, dict):
            return {k: (f"#/$defs/{ast_names[v.split('/')[-1]]}"
                        if k == "$ref" and v.split("/")[-1] in ast_names else to_ast(v))
                    for k, v in x.items()}
        if isinstance(x, list):
            return [to_ast(v) for v in x]
        return x
    for k, a in ast_names.items():
        defs[a] = to_ast(copy.deepcopy(defs[k]))
    defs["staticInit"] = to_ast(defs["staticInit"])
    defs["span"] = {
        "description": "The first and last token of the construct, as indices into the translation unit's tokens.",
        "type": "array", "prefixItems": [{"$ref": "#/$defs/nat"}, {"$ref": "#/$defs/nat"}],
        "minItems": 2, "maxItems": 2}
    alts = defs["expr"]["oneOf"]
    paren = copy.deepcopy(next(a for a in alts if a["properties"]["kind"]["const"] == "addrOf"))
    paren["properties"]["kind"] = {"const": "paren"}
    sizeof = copy.deepcopy(paren)
    sizeof["properties"] = {k: v for k, v in sizeof["properties"].items() if k != "e"}
    sizeof["properties"]["kind"] = {"const": "sizeofExpr"}
    sizeof["properties"]["operand"] = {"$ref": "#/$defs/expr"}
    sizeof["properties"]["value"] = {"$ref": "#/$defs/expr"}
    sizeof["required"] = [k for k in sizeof["required"] if k != "e"] + ["operand", "value"]
    alts.insert(0, sizeof)
    alts.insert(0, paren)
    for a in alts:
        props = a["properties"]
        # `span` after `loc`, as the encoder writes it.
        items = list(props.items())
        i = [k for k, _ in items].index("loc") + 1
        items.insert(i, ("span", {"$ref": "#/$defs/span"}))
        a["properties"] = dict(items)
        req = a["required"]
        req.insert(req.index("loc") + 1, "span")
    defs["expr"]["description"] = (
        "An expression: its node's kind, its type, value category, position and span, then the "
        "node's fields. A paren node is parentheses as written; a sizeofExpr node is sizeof of an expression, with the operand as written and the value it lowers to.")
    return s


def main():
    if sys.argv[1] == "--check":
        want = json.dumps(derive(json.load(open(sys.argv[2]))), indent=2) + "\n"
        have = open(sys.argv[3]).read()
        if want != have:
            sys.exit(f"FAIL {sys.argv[3]} is not derived from {sys.argv[2]}: run tests/json/typed_schema.py")
        return
    open(sys.argv[2], "w").write(json.dumps(derive(json.load(open(sys.argv[1]))), indent=2) + "\n")


if __name__ == "__main__":
    main()
