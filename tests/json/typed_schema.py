# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Derive the JSON Schema of the typed source tree's encoding
(docs/typed-source.schema.json, `--emit=typed-json`) from the AST's
(docs/ast.schema.json): the encodings differ only as docs/AST.md, *The
typed source tree*, says (the format name, a `span` member on every
expression, the `paren`, `sizeofExpr`, `vlaSizeofExpr` and `enumConst` nodes, the
initialisers as written (`init`, in `compoundLit` and `initObject`), the
variably modified declarators as written (`vmTypeName`, `vlaObject`, and
no `vlaFree`, `vlaExit` and `vmDecl` statements, which lowering makes), the
evaluated `typeof` operands (`typeofOperand`), the generic selections
(`generic`), builtin calls (`builtinCall`), `__builtin_offsetof` and
`__builtin_types_compatible_p` (`offsetof`, `typesCompatible`), GNU `__alignof__` of an expression
(`alignofExpr`), the type names' bounds that are not evaluated (`unevaluatedBounds`), what typing
folds as written (`folded`, `foldedArgs`), GNU `__extension__` and unary `+` (`extension`, `plus`), the
operators around a builtin's name, compound literals outside a function and `__real__` and `__imag__`
of a real operand (`calleeWrappers`, `staticCompoundLit`, `realImag`), the compound assignments of atomic
objects (`atomicCompound`, whose lowering names its operands as written,
`compoundOperand`, only there: `scope_operands`), the atomic operations typing resolved, which
lowering expands (`atomic`, in `builtinCall`, `atomicCompound` and
`atomicOp`), block-scope typedef declarations (`typedef`), the
optional `globalInits` and `sharedGlobalInits` (static initialisers as written),
with every object's `init` `null`, the optional `earlyAtomics`, the
optional `sourceOnly` storage and the optional `typeofOperands`, of the program and of a function body, that are
not evaluated, `constExprs`, the integer constant expressions as written whose values the AST holds folded,
and `writtenParts`, the parts of declarations as written that the AST does not hold).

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
    defs = s["$defs"]
    inits = {"type": "array", "items": {"oneOf": [{"type": "null"}, {"$ref": "#/$defs/staticObjInit"}]}}
    s["properties"]["globalInits"] = dict(inits, description=(
        "The typed initialiser of each object of globals, in order (null for one without), "
        "omitted when no object has one."))
    s["properties"]["sharedGlobalInits"] = dict(inits, description=(
        "The typed initialiser of each object of sharedGlobals, as globalInits."))
    s["properties"]["earlyAtomics"] = {"const": True}
    arr = lambda d: {"type": "array", "items": {"$ref": f"#/$defs/{d}"}}
    s["properties"]["sourceOnly"] = {
        "description": ("TypedSource.SourceOnly: what typing made for the expressions checked but not evaluated "
                        "that it does not keep (the payload string of __builtin_nan, and the string literals "
                        "and objects with static storage of a generic selection's other associations, of the "
                        "operand of __builtin_constant_p and of a compound literal's type name taken as a "
                        "list), which lowering never reads: composites and enums, whose ids are from 2^32 on, "
                        "strings, objects with static storage and their initialisers, functions and automatic "
                        "objects. Omitted when empty."),
        "type": "object",
        "properties": {"composites": arr("composite"), "enums": arr("enum"), "strings": arr("string"),
                       "globals": arr("global"), "globalInits": inits, "functions": arr("function"),
                       "locals": arr("local")},
        "required": ["composites", "enums", "strings", "globals", "globalInits", "functions", "locals"],
        "additionalProperties": False}
    s["properties"]["typeofOperands"] = dict(arr("expr"), description=(
        "The operands of typeof written outside function bodies that are not evaluated, typed, in "
        "source order. Omitted when empty."))
    defs["body"]["properties"]["typeofOperands"] = dict(arr("expr"), description=(
        "The operands of typeof written in the body that are not evaluated, typed, in source "
        "order. Omitted when empty."))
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

    def obj(kind, **props):
        return {"type": "object", "properties": {"kind": {"const": kind}, **props},
                "required": ["kind", *props], "additionalProperties": False}
    data_alt = {a["properties"]["kind"]["const"]: a for a in defs["dataItem"]["oneOf"]}
    defs["ptrConst"] = {
        "description": ("TypedSource.PtrConst: the pointer constant an object's bytes hold for a "
                        "scalar of a static initialiser, as the data item that holds it."),
        "oneOf": [obj("int", value={"$ref": "#/$defs/int"}),
                  copy.deepcopy(data_alt["addr"]), copy.deepcopy(data_alt["labelAddr"])]}
    ginit = s["$defs"]["global"]["properties"]["init"]["oneOf"][1]["properties"]
    defs["staticObjInit"] = {
        "description": ("TypedSource.StaticObjInit: the initialiser of an object with static storage, "
                        "as written, its scalars folded, from which lowering makes its init."),
        "type": "object",
        "properties": {"init": {"$ref": "#/$defs/init"}, "freeFloat": copy.deepcopy(ginit["freeFloat"]),
                       "flexCount": copy.deepcopy(ginit["flexCount"])},
        "required": ["init"], "additionalProperties": False}
    # The tree's objects have their initialisers in globalInits
    # (sharedGlobalInits): their init is null.
    defs["global"]["properties"]["init"] = {
        "description": "Always null: the object's initialiser is its entry of globalInits (sharedGlobalInits).",
        "type": "null"}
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
    vla = copy.deepcopy(sizeof)
    vla["properties"] = {k: v for k, v in vla["properties"].items() if k != "value"}
    vla["properties"]["kind"] = {"const": "vlaSizeofExpr"}
    vla["properties"]["size"] = {"$ref": "#/$defs/expr"}
    vla["properties"]["evaluate"] = {"type": "boolean"}
    vla["required"] = [k for k in vla["required"] if k != "value"] + ["size", "evaluate"]
    alts.insert(0, vla)
    alts.insert(0, sizeof)
    alts.insert(0, paren)
    # An enumeration constant as written (`ExprNode.enumConst`): an
    # intConst with the constant's name.
    ic_at = next(i for i, a in enumerate(alts) if a["properties"]["kind"]["const"] == "intConst")
    enum_const = copy.deepcopy(alts[ic_at])
    enum_const["description"] = ("An enumeration constant as written: its name and value, which lowering "
                                 "gives as an intConst.")
    props = list(enum_const["properties"].items())
    vi = [k for k, _ in props].index("value")
    props.insert(vi, ("name", {"type": "string"}))
    enum_const["properties"] = dict(props)
    enum_const["properties"]["kind"] = {"const": "enumConst"}
    req = enum_const["required"]
    req.insert(req.index("value"), "name")
    alts.insert(ic_at + 1, enum_const)
    nat = {"$ref": "#/$defs/nat"}
    ex = {"$ref": "#/$defs/expr"}
    ini = {"$ref": "#/$defs/init"}
    # The declaration of an automatic object (`TypedSource.LocalDecl`).
    decl = {"$ref": "#/$defs/localDecl"}
    defs["localDecl"] = {
        "description": ("TypedSource.LocalDecl: the declaration of an automatic object, where typing "
                        "made it: the object, its index in the order typing made the function's "
                        "objects (the order of the AST's lists), and inBlock, written only when "
                        "false: the object is only in the function's locals (a variable length "
                        "array object, or an object of a scope in code typing drops, whose "
                        "declare is at the end of the body); and vmScope, written only when true: "
                        "the declaration begins the scope of a variably modified object that is "
                        "not a variable length array, which lowering marks vmDecl."),
        "type": "object",
        "properties": {"var": {"$ref": "#/$defs/local"}, "index": nat, "inBlock": {"const": False},
                       "vmScope": {"const": True}},
        "required": ["var", "index"], "additionalProperties": False}

    def expr_alt(kind, **props):
        # The members every expression has; `span` is added below.
        return {"type": "object",
                "properties": {"kind": {"const": kind}, "type": {"$ref": "#/$defs/typeRef"},
                               "cat": {"$ref": "#/$defs/valueCat"}, "loc": {"$ref": "#/$defs/pos"}, **props},
                "required": ["kind", "type", "cat", "loc", *props], "additionalProperties": False}
    # Initialisers as written (`TypedSource.Init`), in a compound literal and
    # an `initObject` statement.
    pos = {"$ref": "#/$defs/pos"}
    # (Each designator with its span as written, from its . or [ to its
    # name or ], #527.)
    dspan = {"$ref": "#/$defs/span"}
    designator = {"oneOf": [
        obj("member", name={"type": "string"}, loc=pos, span=dspan),
        obj("index", e=ex, value=nat, span=dspan),
        dict(obj("range", lo=ex, hi=ex, loValue=nat, hiValue=nat, span=dspan),
             description="A GNU range designator; hiValue is not below loValue.")]}
    item = {
        "description": ("TypedSource.InitItem: an item of a braced list, in list order: its designators "
                        "as written, the subobject typing resolved it to (path, from the list's object: "
                        "each step the elements lo..hi of an array, hi not below lo, or the member lo of "
                        "a structure or union), its initialiser, and what lowering makes of it "
                        "(TypedSource.ItemUse), written only when not lowered: overridden, later items "
                        "override all of what it initialises, or noop, it initialises and overrides "
                        "nothing (empty braces for a flexible array member of an object with static "
                        "storage); never both. And, as written, the item's span (from its first designator, "
                        "or its initialiser, to the end of its initialiser; empty, [0, 0], for an item of a "
                        "split read, which is not written) and its designator list's (designatorList, from "
                        "the first designator to the last, without the =; omitted for an item without "
                        "designators)."),
        # (Two forms, so that an item is never both overridden and noop.)
        "oneOf": [
            {"type": "object",
             "properties": {"designators": {"type": "array", "items": designator},
                            "path": {"type": "array", "items": {
                                "type": "object", "properties": {"lo": nat, "hi": nat},
                                "required": ["lo", "hi"], "additionalProperties": False}},
                            "init": ini, "span": {"$ref": "#/$defs/span"},
                            "designatorList": {"$ref": "#/$defs/span"}, **use},
             "required": ["designators", "path", "init", "span", *req], "additionalProperties": False}
            for use, req in [({"overridden": {"const": True}}, []), ({"noop": {"const": True}}, ["noop"])]]}
    span = {"$ref": "#/$defs/span"}
    defs["init"] = {
        "description": ("TypedSource.Init: an initialiser as written, of an automatic object or of one "
                        "with static storage; key is the initialiser's position in the list. In a static "
                        "initialiser, each scalar that a later item does not override is folded (scalar)."),
        "oneOf": [
            obj("none"),
            dict(obj("empty", key=nat, loc=pos, span=span),
                 description="Empty braces, with their position and span."),
            obj("expr", e=ex, key=nat),
            # A scalar whose value is an arithmetic constant, which its
            # bytes hold, or any other with the pointer constant they hold.
            {"type": "object",
             "properties": {"kind": {"const": "scalar"}, "e": ex,
                            "value": {"$ref": "#/$defs/astExpr", "properties": {
                                "kind": {"enum": ["intConst", "floatConst", "complexConst"]}}},
                            "key": nat},
             "required": ["kind", "e", "value", "key"], "additionalProperties": False},
            {"type": "object",
             "properties": {"kind": {"const": "scalar"}, "e": ex,
                            "value": {"$ref": "#/$defs/astExpr"},
                            "pointer": {"$ref": "#/$defs/ptrConst"}, "key": nat},
             "required": ["kind", "e", "value", "pointer", "key"], "additionalProperties": False},
            obj("rangeValue", temp=decl, e=ex, key=nat),
            dict(obj("string", e=ex, units={"type": "array", "items": nat}, key=nat),
                 description=("Init.string: a character array from a string literal, the literal as "
                              "written (with its parentheses; its string is in sourceOnly) and its "
                              "code units, which lowering stores.")),
            dict(obj("list", loc=pos, span=span, items={"type": "array", "items": item, "minItems": 1}),
                 description="A braced list: its position and span (its braces'), and its items."),
            dict(obj("compound", type={"$ref": "#/$defs/typeRef"}, loc=pos, span=span,
                     init={"$ref": "#/$defs/init", "properties": {"kind": {"enum": ["list", "empty"]}}}),
                 description=("Init.compound: a compound literal of the object's type as its "
                              "initialiser (GNU, T s = (T){ ... }): the literal's type name as written, "
                              "its position and span, and its braces (a list, or empty, (T){}), which "
                              "lowering lowers as if written alone.")),
            dict(obj("steps", steps={"type": "array", "items": {"$ref": "#/$defs/initStep"}}),
                 description=("Init.steps: steps already made, kept in order (a compound literal "
                              "of an AST expression typing reads back)."))]}
    for a in alts:
        if a["properties"]["kind"]["const"] == "compoundLit":
            a["properties"]["init"] = ini
    # A generic selection as written.
    gen_assoc = {"type": "object",
                 "properties": {"type": {"oneOf": [{"type": "null"}, {"$ref": "#/$defs/typeRef"}]}, "e": ex},
                 "required": ["type", "e"], "additionalProperties": False}
    alts.insert(3, dict(expr_alt("generic", control=ex, associations={"type": "array", "items": gen_assoc},
                                 selected=nat),
                        description=("ExprNode.generic: a generic selection as written, its controlling "
                                     "expression, each association's type (null for default) and "
                                     "expression in order, and the index of the selected one, which "
                                     "lowering keeps.")))
    # A builtin call as written, with what it lowers to.
    def low(kind, **props):
        return {"type": "object", "properties": {"kind": {"const": kind}, **props},
                "required": ["kind", *props], "additionalProperties": False}
    funt = {"$ref": "#/$defs/funType"}
    lowering = {"oneOf": [
        low("arg"),
        low("conv", convKind={"$ref": "#/$defs/convKind"}, fromCast={"type": "boolean"},
            fenvAccess={"type": "boolean"}),
        low("sequencedArg"),
        low("sequencedConv", convKind={"$ref": "#/$defs/convKind"}, fromCast={"type": "boolean"},
            fenvAccess={"type": "boolean"}),
        low("valueFirstArg", temp=decl),
        low("valueFirstConv", convKind={"$ref": "#/$defs/convKind"}, fromCast={"type": "boolean"},
            fenvAccess={"type": "boolean"}, temp=decl),
        low("intConst", value={"$ref": "#/$defs/int"}),
        low("floatConst", bits=copy.deepcopy(next(
            a for a in alts if a["properties"]["kind"]["const"] == "floatConst")["properties"]["bits"])),
        low("libCall", fn={"$ref": "#/$defs/varRef"}, declared=funt, called=funt),
        low("atomic", value={"$ref": "#/$defs/atomic"})],
        "description": ("TypedSource.BuiltinLowering: what the call lowers to, as typing chose it: "
                        "the first argument, or its conversion; the same as the value of a statement "
                        "expression that evaluates the other arguments first (sequencedArg, "
                        "sequencedConv), or the first into the temporary temp first (valueFirstArg, "
                        "valueFirstConv); an integer or floating constant; a "
                        "call of a library function with the arguments; or an atomic operation, "
                        "which lowering expands.")}
    # An atomic operation as typing resolved it (`TypedSource.AtomicLowering`).
    at = {"$ref": "#/$defs/atomic"}
    st = decl
    bo = {"type": "boolean"}
    libfn = {"type": "object", "properties": {"fn": {"$ref": "#/$defs/varRef"}, "declared": funt, "called": funt,
                                               "generated": {"type": "boolean"}},
             "required": ["fn", "declared", "called", "generated"], "additionalProperties": False}
    order = {"oneOf": [low("const", order={"$ref": "#/$defs/memOrder"}), low("runtime", e=ex)],
             "description": "TypedSource.AtomicOrder: a constant memory order, or an int expression."}

    def opt(alt, *keys):
        # Members written only when present.
        alt["required"] = [k for k in alt["required"] if k not in keys]
        return alt
    defs["atomic"] = {
        "description": ("TypedSource.AtomicLowering: an atomic operation as typing resolved it (native, "
                        "or through the generic libatomic functions it declared, with the operands, "
                        "sizes, orders and the declarations of the temporaries), which lowering "
                        "expands."),
        "oneOf": [
            low("native", e=ex),
            low("libCall", fn=libfn, args={"type": "array", "items": ex}),
            low("load", fn=libfn, ptr=ex, size=nat, order=order, tmp=st),
            low("store", fn=libfn, ptr=ex, val=ex, size=nat, order=order, temp=st, value=bo),
            low("exchange", fn=libfn, ptr=ex, val=ex, size=nat, order=order, temp=st, tmp=st),
            low("compareExchange", fn=libfn, ptr=ex, expected=ex, desired=ex, size=nat, success=order,
                failure=order, temp=st),
            # With a constant order, no `orderTmp`; with one known only at run
            # time, its temporary `orderTmp` (`LowerAtomic.rmwLoop`).
            opt(low("rmwLoop", load=libfn, cas=libfn, op={"$ref": "#/$defs/rmwOp"}, obj=ex, val=ex,
                    fetchOld=bo, order=order["oneOf"][0], size=nat, byElements=bo, ptrTmp=st, valTmp=st,
                    old=st, new=st), "ptrTmp", "valTmp"),
            opt(low("rmwLoop", load=libfn, cas=libfn, op={"$ref": "#/$defs/rmwOp"}, obj=ex, val=ex,
                    fetchOld=bo, order=order["oneOf"][1], size=nat, byElements=bo, orderTmp=st, ptrTmp=st,
                    valTmp=st, old=st, new=st), "ptrTmp", "valTmp"),
            opt(low("syncCas", obj=ex, old=ex, new=ex, writeBack=bo, temp=st,
                    lib={"type": "object", "properties": {"size": nat, "fn": libfn, "temp": st},
                         "required": ["size", "fn", "temp"], "additionalProperties": False}), "lib"),
            opt(low("syncValLoop", load=libfn, cas=libfn, ptr=ex, desired=ex, size=nat, desiredTmp=st, tmp=st,
                    eq=ex), "desiredTmp"),
            low("unseq", ops={"type": "array", "items": {
                "type": "object", "properties": {"e": ex, "tmp": st},
                "required": ["e"], "additionalProperties": False}}, inner=at),
            low("withPre", pre=ex, inner=at)]}
    alts.insert(4, dict(expr_alt("builtinCall", name={"type": "string"},
                                 args={"type": "array", "items": ex},
                                 unevaluated={"type": "array", "items": ex}, lowering=lowering),
                        description=("ExprNode.builtinCall: a call of a builtin that the AST has as "
                                     "another node, with its typed evaluated arguments, the "
                                     "arguments typed but not evaluated, and what typing chose "
                                     "that it lowers to.")))
    # `__builtin_offsetof` and `__builtin_types_compatible_p` as written.
    tref = {"$ref": "#/$defs/typeRef"}
    od_member = {"type": "object",
                 "properties": {"kind": {"const": "member"}, "name": {"type": "string"},
                                "path": {"type": "array", "items": {
                                    "type": "object",
                                    "properties": {"composite": nat, "index": nat},
                                    "required": ["composite", "index"], "additionalProperties": False}},
                                "span": {"$ref": "#/$defs/span"}},
                 "required": ["kind", "name", "path", "span"], "additionalProperties": False}
    od_index = {"type": "object",
                "properties": {"kind": {"const": "index"}, "value": {"$ref": "#/$defs/int"},
                               "span": {"$ref": "#/$defs/span"}},
                "required": ["kind", "value", "span"], "additionalProperties": False}
    alts.insert(4, dict(expr_alt("offsetof", operand=tref,
                                 designators={"type": "array", "items": {"oneOf": [od_member, od_index]}},
                                 indices={"type": "array", "items": ex}, value=ex),
                        description=("ExprNode.offsetof: __builtin_offsetof as written, its type, "
                                     "its designators resolved (a member with the composites and "
                                     "member indices that reach it, an index with its value), each "
                                     "with its span as written (the first's, its identifier's), the "
                                     "index expressions in order, and the offset, a size_t "
                                     "constant, which lowering gives.")))
    tc_bounds = {"type": "array", "items": {
        "type": "object", "properties": {"bound": {"type": "string"}, "size": ex},
        "required": ["bound", "size"], "additionalProperties": False}}
    alts.insert(5, dict(expr_alt("typesCompatible", a=tref, b=tref, aBounds=tc_bounds, bBounds=tc_bounds,
                                 value=ex),
                        description=("ExprNode.typesCompatible: __builtin_types_compatible_p as "
                                     "written, its two types, the hidden bounds of each (name and "
                                     "size expression, not evaluated) and the int constant 1 or 0, which "
                                     "lowering gives.")))
    alts.insert(6, dict(expr_alt("alignofExpr", operand=ex, value=ex),
                        description=("ExprNode.alignofExpr: GNU __alignof__ of an expression as "
                                     "written, the operand (not evaluated) and the alignment, which "
                                     "lowering gives.")))
    alts.insert(7, dict(expr_alt("unevaluatedBounds", bounds=tc_bounds, e=ex),
                        description=("ExprNode.unevaluatedBounds: the hidden bounds of a type name "
                                     "that are not evaluated (name and size expression), in sizeof, "
                                     "_Alignof or a cast in a static initialiser, and the expression "
                                     "they are written in, which lowering gives.")))
    alts.insert(8, dict(expr_alt("folded", written=ex, value=ex),
                        description=("ExprNode.folded: an expression as written that typing folded to "
                                     "value (a constexpr object's read, __builtin_complex of constants, "
                                     "a statement expression's value GCC folds to an lvalue), which "
                                     "lowering gives; the written one is not evaluated.")))
    alts.insert(9, dict(expr_alt("foldedArgs", args={"type": "array", "items": ex, "minItems": 1}, e=ex),
                        description=("ExprNode.foldedArgs: the arguments as written that typing folded "
                                     "into a builtin's call or dropped (constant memory orders and weak "
                                     "flags, the weak flag of a generic compare-exchange, the "
                                     "lock-free queries' operands, __builtin_object_size's type, "
                                     "__builtin_alloca_with_align's alignment, va_start's parameter), "
                                     "in source order, not evaluated, and the call, which lowering gives.")))
    alts.insert(10, dict(expr_alt("extension", e=ex),
                         description="ExprNode.extension: GNU __extension__ as written, and its operand, which lowering gives."))
    alts.insert(11, dict(expr_alt("plus", e=ex),
                         description="ExprNode.plus: unary + as written, and its promoted operand, which lowering gives."))
    wrappers = {"type": "array", "minItems": 1, "items": {
        "type": "object",
        "properties": {"kind": {"enum": ["paren", "addrOf", "deref"]}, "span": {"$ref": "#/$defs/span"}},
        "required": ["kind", "span"], "additionalProperties": False}}
    alts.insert(12, dict(expr_alt("calleeWrappers", wrappers=wrappers, e=ex),
                         description=("ExprNode.calleeWrappers: the parentheses, & and * written around the "
                                      "name of a builtin (or of alloca) that is called, outermost first, each "
                                      "with its span, and the call, which lowering gives.")))
    alts.insert(13, dict(expr_alt("staticCompoundLit", e=ex),
                         description=("ExprNode.staticCompoundLit: a compound literal outside a function as "
                                      "written, and the reference to the object of static storage typing "
                                      "made for it, which lowering gives.")))
    alts.insert(14, dict(expr_alt("realImag", imag={"type": "boolean"}, e=ex),
                         description=("ExprNode.realImag: GNU __real__ or __imag__ (imag) of an operand of "
                                      "real type as written, and what typing made of it, which lowering "
                                      "gives.")))
    # A compound assignment, increment or decrement of an atomic object.
    alts.insert(16, dict(expr_alt("atomicCompound", op={"type": "string"}, lhs=ex,
                                 rhs={"oneOf": [{"type": "null"}, ex]}, value=at),
                        description=("ExprNode.atomicCompound: a compound assignment, increment or "
                                     "decrement of an atomic object as written, with the atomic "
                                     "read-modify-write typing resolved, which lowering expands.")))
    alts.insert(17, dict(expr_alt("atomicOp", value=at),
                        description=("ExprNode.atomicOp: the read or the assignment of an atomic object "
                                     "that is not lock-free, as typing resolved it, which lowering "
                                     "expands.")))
    # The temporaries typing reserved, which lowering makes (docs/AST.md,
    # What typing makes).
    se_at = next(i for i, a in enumerate(alts) if a["properties"]["kind"]["const"] == "stmtExpr")
    alts.insert(se_at + 1, dict(expr_alt("stmtExprValue", e=ex, temp=decl,
                                         after={"type": "array", "items": {"$ref": "#/$defs/stmt"}}),
                                description=("ExprNode.stmtExprValue: the value of a statement "
                                             "expression that lowering copies into the temporary "
                                             "temp at the end of its body, before the statements "
                                             "after, and reads.")))
    alts.insert(se_at + 2, dict(expr_alt("vaListCopy", e=ex, temp=decl),
                                description=("ExprNode.vaListCopy: a va_list rvalue whose address a "
                                             "builtin takes, which lowering makes the compound "
                                             "literal temp initialised with e.")))
    # The bounds of a variably modified type name, as written.
    vb_at = next(i for i, a in enumerate(alts) if a["properties"]["kind"]["const"] == "vlaBoundExpr")
    alts.insert(vb_at + 1, dict(expr_alt("vmTypeName", bounds={"type": "array", "items": {"$ref": "#/$defs/stmt"}},
                                         e=ex),
                                description=("ExprNode.vmTypeName: e after the bounds of a variably "
                                             "modified type name as written (vlaBound and expr "
                                             "statements), which lowering makes vlaBoundExpr and "
                                             "comma nodes.")))
    stmts = defs["stmt"]["oneOf"]
    vb_at = next(i for i, a in enumerate(stmts) if a["properties"]["kind"]["const"] == "vlaBound")
    stmts.insert(vb_at + 1, dict(obj("typeofOperand", operand=ex, value=ex),
                                 description=("Stmt.typeofOperand: the evaluation of a typeof operand "
                                              "of variably modified type, the operand as written and "
                                              "(void) operand, which lowering makes an expr statement.")))
    vs_at = next(i for i, a in enumerate(stmts) if a["properties"]["kind"]["const"] == "vmStatic")
    stmts.insert(vs_at + 1, dict(obj("typedef", name={"type": "string"}, type={"$ref": "#/$defs/typeRef"}),
                                 description=("Stmt.typedef: a typedef declaration at block scope, "
                                              "which lowering removes.")))
    va_at = next(i for i, a in enumerate(stmts) if a["properties"]["kind"]["const"] == "vlaAlloc")
    stmts.insert(va_at + 1, dict(obj("vlaObject", name={"type": "string"}, type={"$ref": "#/$defs/typeRef"},
                                     elemSize=nat, align=nat, loc={"$ref": "#/$defs/pos"}),
                                 description=("Stmt.vlaObject: the declaration of a variable length "
                                              "array object, whose vlaAlloc and size lowering makes; "
                                              "elemSize is the size of its innermost element that "
                                              "is not a variable length array.")))
    # Lowering makes the frees of variable length arrays and the vmDecl
    # statements (docs/AST.md, The typed source tree, Lowering).
    stmts[:] = [a for a in stmts if a["properties"]["kind"]["const"] not in ("vlaFree", "vlaExit", "vmDecl")]
    init_at = next(i for i, a in enumerate(stmts) if a["properties"]["kind"]["const"] == "init")
    init_object = obj("initObject", name={"type": "string"}, type={"$ref": "#/$defs/typeRef"}, init=ini)
    stmts.insert(init_at + 1, dict(init_object,
                                   description=("Stmt.initObject: the declaration of an automatic "
                                                "object with its initialiser as written, whose "
                                                "init statement lowering makes.")))
    # The objects of a block, a statement expression and a function body
    # are the declarations in them (docs/AST.md, The typed source tree).
    def drop(alt, key):
        del alt["properties"][key]
        alt["required"].remove(key)
    # Instead, a block and a statement expression have the number of their
    # scope in the function, by which lowering lists its objects.
    scope = dict(nat, description=("The number of the scope in its function, in the order typing "
                                   "opened them, from 1 (the body's block; 0 for a block read back "
                                   "from the AST)."))
    def scoped(alt):
        drop(alt, "locals")
        alt["properties"] = {"scope": scope, **alt["properties"]}
        alt["required"].append("scope")
    for a in alts:
        kind = a["properties"]["kind"]["const"]
        if kind == "compoundLit":
            a["properties"]["decl"] = decl
        elif kind == "stmtExpr":
            scoped(a)
    for a in stmts:
        kind = a["properties"]["kind"]["const"]
        if kind == "block":
            scoped(a)
            block = a
        elif kind == "vlaBound":
            a["properties"]["decl"] = decl
        elif kind == "ite":
            # (null when no else is written: a written `else ;` is a null
            # statement, #527.)
            a["properties"]["e"] = {"oneOf": [{"type": "null"}, a["properties"]["e"]],
                                    "description": "The else branch; null when no else is written."}
        elif kind == "ret":
            a["description"] = ("Stmt.ret: return, with its expression if one is written; in a function "
                                "returning void, an expression of type void (GNU), which lowering makes "
                                "the statements e; return; in a block without objects.")
    bl_at = stmts.index(block)
    stmts.insert(bl_at + 1, dict(obj("declare", decl=decl),
                                 description=("Stmt.declare: the declaration of an automatic object "
                                              "that no node holds, which lowering removes.")))
    seq = copy.deepcopy(block)
    seq["properties"]["kind"] = {"const": "seq"}
    drop(seq, "scope")
    stmts.insert(bl_at + 1, dict(seq, description=("Stmt.seq: statements in sequence in the "
                                                   "enclosing scope, which lowering makes a block "
                                                   "without objects.")))
    drop(defs["body"], "locals")
    # `start` after `body`, as the encoder writes it.
    bitems = list(defs["body"]["properties"].items())
    bi = [k for k, _ in bitems].index("body") + 1
    bitems.insert(bi, ("start", {"$ref": "#/$defs/pos", "description": (
        "The position of the definition's first token: that of the `return 0` that lowering "
        "ends main's body with (C11 5.1.2.2.3).")}))
    bitems.insert(bi + 1, ("ret", {"$ref": "#/$defs/typeRef", "description": (
        "The return type as the definition declares it (the function's type composes it with "
        "the other declarations'): main's body ends with return 0 when it is int.")}))
    defs["body"]["properties"] = dict(bitems)
    breq = defs["body"]["required"]
    breq.insert(breq.index("body") + 1, "start")
    breq.insert(breq.index("start") + 1, "ret")
    defs["body"]["properties"]["addressTaken"] = {
        "type": "array", "items": {"type": "string"},
        "description": ("The automatic objects whose address the source takes, by name, which "
                        "lowering marks notRegisterable. Omitted when empty.")}
    for a in alts:
        props = a["properties"]
        # `span` after `loc`, as the encoder writes it.
        items = list(props.items())
        i = [k for k, _ in items].index("loc") + 1
        items.insert(i, ("span", {"$ref": "#/$defs/span"}))
        a["properties"] = dict(items)
        req = a["required"]
        req.insert(req.index("loc") + 1, "span")
    # A stmtExprValue only as a statement expression's value, the one place
    # lowering expands it.
    sv_at = next(i for i, a in enumerate(alts) if a["properties"]["kind"]["const"] == "stmtExprValue")
    defs["stmtExprValue"] = alts.pop(sv_at)
    se = next(a for a in alts if a["properties"]["kind"]["const"] == "stmtExpr")
    se["properties"]["value"] = {"oneOf": [{"type": "null"}, {"$ref": "#/$defs/expr"},
                                           {"$ref": "#/$defs/stmtExprValue"}]}
    # The integer constant expressions as written (`TypedSource.ConstExpr`).
    const_props = {"e": ex, "value": {"$ref": "#/$defs/int"}}
    str_or_null = {"oneOf": [{"type": "string"}, {"type": "null"}]}
    defs["constExpr"] = {
        "description": ("TypedSource.ConstExpr: an integer constant expression as written, typed and not "
                        "evaluated, with its span, beside the value typing folded it to (value, before any "
                        "conversion its place makes), which the AST holds and lowering uses; lowering drops "
                        "the expression. kind is its place: the value of the enumerator name of the enum "
                        "enum, the length of an array declarator of fixed length, the width of the "
                        "bit-field member (null for an unnamed one), the operand of _Alignas or of the "
                        "aligned attribute, the type name of _Alignas (an alignofType, its value the "
                        "alignment; in an unevaluatedBounds when it has bounds), the condition of _Static_assert, or a case label's value or a "
                        "GNU case range's low or high end."),
        "oneOf": [obj("enumerator", enum=nat, name={"type": "string"}, **const_props),
                  obj("bitWidth", member=str_or_null, **const_props),
                  *[obj(k, **const_props) for k in
                    ["arrayBound", "alignas", "alignasType", "aligned", "staticAssert", "caseLabel", "caseLow", "caseHigh"]]]}
    s["properties"]["constExprs"] = dict(arr("constExpr"), description=(
        "The integer constant expressions written outside function bodies whose values the AST holds "
        "folded, as written, in source order. Omitted when empty."))
    defs["body"]["properties"]["constExprs"] = dict(arr("constExpr"), description=(
        "The integer constant expressions written in the body whose values the AST holds folded, as "
        "written, in source order. Omitted when empty."))
    # The parts of declarations as written that the AST does not hold
    # (`TypedSource.WrittenPart`).
    defs["writtenPart"] = {
        "description": ("TypedSource.WrittenPart: a part of a declaration or type name as written, typed "
                        "and not evaluated, that the AST does not hold: a bound of a parameter of a "
                        "prototype that is not a definition's (its name and size expression, and the "
                        "parameters in scope there: the first count of those of the record of its "
                        "prototype's parameters whose span is its scope, then those of that record's outer "
                        "prototype), or the record of a prototype's parameters (the span of its parameter "
                        "declarations, its parameters, by name and type, and, for a prototype in a parameter "
                        "declaration of another, the other's span and how many of its parameters are in scope "
                        "there, or null), or an "
                        "argument of an attribute (its name and the argument's index), an expression, with "
                        "its value when it is an integer constant (null otherwise), or an identifier, with "
                        "the operators around it (outermost first), its position and span; the * of a [*] "
                        "declarator, its position and span; a variable length array declarator, the id or name of its "
                        "bound (null for [*]), its position and span; a typeof (type-name) or typeof_unqual "
                        "(type-name) specifier, its operand's type as written, position and span; or a "
                        "string literal typing reads as text (an attribute's argument, the message of "
                        "_Static_assert, owner _Static_assert and index 1, or a declarator's assembler name, owner asm "
                        "and index 0), its text, position and span; or "
                        "a size expression the tree holds nowhere else, with its bound's name (in the type name of "
                        "a compound literal taken as its object's initialiser list, which nothing evaluates, or "
                        "one that reads a bound); or the assignment "
                        "as written that sets a hidden bound from a __vla_bound object of the --emit=c output; or the type "
                        "name as written of an expression whose node does not hold it (va_arg's), of the operand of "
                        "sizeof, _Alignof or typeof (at the type name's span), or of the specifiers of a declaration "
                        "that declares nothing (at the declaration's span); or the parentheses "
                        "around a compound literal taken as its object's initialiser list, an attribute's string "
                        "argument or a declarator; or the type of one declaration of an object or function as "
                        "written, when it has a typedef name below the outermost ones its spelling records "
                        "(declaredType); or a parameter declaration as written, its identifier (null for none), "
                        "its type before the adjustment, its type after it with its qualifiers, and whether its "
                        "outermost array declarator has static (param)."),
        "oneOf": [obj("prototypeBound", bound={"type": "string"}, size=ex, scope=span, count=nat),
                  obj("prototypeParams", span=span, params={
                      "type": "array", "items": {
                          "type": "object", "properties": {"name": {"type": "string"},
                                                         "type": {"$ref": "#/$defs/typeRef"}},
                          "required": ["name", "type"], "additionalProperties": False}},
                      outer={"oneOf": [{"type": "null"}, {
                          "type": "object", "properties": {"scope": span, "count": nat},
                          "required": ["scope", "count"], "additionalProperties": False}]}),
                  obj("attrExpr", attribute={"type": "string"}, index=nat, e=ex,
                      value={"oneOf": [{"type": "null"}, {"$ref": "#/$defs/int"}]}),
                  obj("attrName", attribute={"type": "string"}, index=nat, name={"type": "string"},
                      wrappers={"type": "array", "items": {
                          "type": "object",
                          "properties": {"kind": {"enum": ["paren", "addrOf", "deref"]}, "span": span},
                          "required": ["kind", "span"], "additionalProperties": False}},
                      loc=pos, span=span),
                  obj("star", loc=pos, span=span),
                  dict(obj("vlaDeclarator", bound={"oneOf": [{"type": "null"}, {"type": "string"}]},
                           loc=pos, span=span),
                       description=("A variable length array declarator as written (its size not an integer "
                                    "constant expression, or [*], bound null), with the id or name of its "
                                    "bound, its position and span, from the declarator's first token (or its "
                                    "[ in an abstract declarator) to its ]: the type has it as an array of "
                                    "variable length, adjusted to a pointer for a parameter.")),
                  obj("typeofType", unqual={"type": "boolean"}, type={"$ref": "#/$defs/typeRef"},
                      loc=pos, span=span),
                  obj("text", owner={"type": "string"}, index=nat, value={"type": "string"},
                      loc=pos, span=span),
                  obj("boundSize", bound={"type": "string"}, size=ex),
                  obj("boundAssign", bound={"type": "string"},
                      written={"type": "array", "items": {
                          "type": "object",
                          "properties": {"kind": {"enum": ["paren", "assign", "var"]}, "span": span},
                          "required": ["kind", "span"], "additionalProperties": False}},
                      loc=pos, span=span),
                  obj("typeName", name={"oneOf": [{"type": "null"}, {"type": "string"}]},
                      type={"$ref": "#/$defs/typeRef"}, loc=pos, span=span),
                  obj("parens", spans={"type": "array", "items": span, "minItems": 1}),
                  obj("atomicBase", type={"$ref": "#/$defs/typeRef"}, loc=pos, span=span),
                  obj("modeBase", type={"$ref": "#/$defs/typeRef"}, loc=pos, span=span),
                  dict(obj("voidParam", type={"$ref": "#/$defs/typeRef"}, loc=pos, span=span),
                       description=("The sole parameter of type void of a parameter list, (void) or (V) "
                                    "with typedef void V, as written: the function type has no "
                                    "parameters, as for C23's (), which has no voidParam.")),
                  obj("declaredType", type={"$ref": "#/$defs/typeRef"}, loc=pos, span=span),
                  obj("param", name={"oneOf": [{"type": "null"}, {"type": "string"}]},
                      type={"$ref": "#/$defs/typeRef"}, adjusted={"$ref": "#/$defs/typeRef"},
                      static={"type": "boolean"}, loc=pos, span=span)]}
    s["properties"]["writtenParts"] = dict(arr("writtenPart"), description=(
        "The parts of declarations and type names written outside function bodies that the AST does not "
        "hold, as written, in source order. Omitted when empty."))
    s["properties"]["replacedFunctions"] = dict(arr("function"), description=(
        "The definitions with gnu_inline that a later definition of the same function replaced (GCC uses "
        "one only for inlining), with their bodies as written, in source order; not part of the program. "
        "Omitted when empty."))
    defs["body"]["properties"]["writtenParts"] = dict(arr("writtenPart"), description=(
        "The parts of declarations and type names written in the body that the AST does not hold, as "
        "written, in source order. Omitted when empty."))
    defs["expr"]["description"] = (
        "An expression: its node's kind, its type, value category, position and span, then the "
        "node's fields. A paren node is parentheses as written; a sizeofExpr node is sizeof of an expression, with the operand as written and the value it lowers to; "
        "a vlaSizeofExpr node is sizeof of an expression of variable length array type, with the operand as "
        "written, the size expression and whether the operand is evaluated.")
    scope_operands(defs)
    return s


# The definitions an atomic compound assignment's lowering scopes (#660),
# with the suffix of each scope: `L` in the lowering of one without rhs
# (an increment or decrement), which may name its lhs, `LR` in that of
# one with rhs, which may name either.
SCOPED = ["expr", "atomic", "stmtExprValue"]
SCOPES = {"L": ["lhs"], "LR": ["lhs", "rhs"]}


def scope_operands(defs):
    """In the lowering (`value`) of an atomic compound assignment, an
    expression may be a `compoundOperand`, which names the assignment's
    lhs or rhs as written (the decoder gives it the operand, #660), and
    only there: the expressions reached from the lowering through
    expressions and atomic operations (not through a statement or an
    initialiser, whose expressions are `expr`'s) are those of the scoped
    copies of `expr`, `atomic` and `stmtExprValue` (`exprL`, ...), which
    also have the marker, naming `rhs` only in the lowering of an
    assignment that has one. An `atomicCompound` in any of them has its
    `lhs` and `rhs` in the scope it is in, and its `value` in its own."""
    def renamed(x, suffix):
        if isinstance(x, dict):
            return {k: (f"#/$defs/{v[len('#/$defs/'):]}{suffix}"
                        if k == "$ref" and v[len("#/$defs/"):] in SCOPED else renamed(v, suffix))
                    for k, v in x.items()}
        if isinstance(x, list):
            return [renamed(v, suffix) for v in x]
        return x
    base = {n: copy.deepcopy(defs[n]) for n in SCOPED}
    for suffix, names in [("", None), *SCOPES.items()]:
        for n in SCOPED:
            defs[n + suffix] = renamed(base[n], suffix) if suffix else defs[n]
        alts = defs["expr" + suffix]["oneOf"]
        # The atomic compound assignment: its lowering in the scope its rhs
        # gives, without one (`L`) or with one (`LR`).
        i = next(i for i, a in enumerate(alts) if a["properties"]["kind"]["const"] == "atomicCompound")
        ac = alts[i]
        rhs = next(r for r in ac["properties"]["rhs"]["oneOf"] if "$ref" in r)
        without, with_rhs = copy.deepcopy(ac), copy.deepcopy(ac)
        without["properties"]["rhs"] = {"type": "null"}
        without["properties"]["value"] = {"$ref": "#/$defs/atomicL"}
        with_rhs["properties"]["rhs"] = rhs
        with_rhs["properties"]["value"] = {"$ref": "#/$defs/atomicLR"}
        alts[i:i + 1] = [without, with_rhs]
        if names:
            alts.append({"type": "object",
                         "properties": {"kind": {"const": "compoundOperand"}, "operand": {"enum": names}},
                         "required": ["kind", "operand"], "additionalProperties": False,
                         "description": (
                             "The assignment's " + " or ".join(names) + " as written, which the lowering "
                             "holds again (the same value in memory): named, not written again. It has no "
                             "type, category, position or span of its own.")})
            what = ("an increment or decrement (without rhs), which may name its lhs" if names == ["lhs"]
                    else "a compound assignment with rhs, which may name its lhs or rhs")
            defs["expr" + suffix]["description"] = (
                f"An expression (as expr) in the lowering of an atomic compound assignment, {what} "
                "(compoundOperand).")
            for n in ("atomic", "stmtExprValue"):
                defs[n + suffix]["description"] = (
                    f"As {n}, in the lowering of an atomic compound assignment, {what} (its expressions "
                    f"are expr{suffix}'s).")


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
