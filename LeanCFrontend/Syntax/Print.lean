/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Cst

/-!
# Printing the concrete syntax tree

Prints a syntax tree as C source that parses back, in the same dialect, to
an equal tree (the parser-level round trip). Operands are parenthesised
only where the grammar requires it (C11 6.5), so the printed form is
nested no deeper than the tree, and re-parses within the parser's nesting
bound. Keywords use spellings valid in every dialect (`_Bool`, `_Alignas`,
`__typeof__`, `__asm__`, ...).
-/

namespace LeanCFrontend.Syntax.Print

def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def octal3 (n : Nat) : String :=
  let d := Nat.toDigits 8 n
  "\\" ++ String.ofList (List.replicate (3 - d.length) '0' ++ d)

def encPrefix : EncPrefix → String
  | .none => "" | .utf8 => "u8" | .utf16 => "u" | .utf32 => "U" | .wide => "L"

/-- Print literal elements between quotes `q`. Code units up to 0o777 are
octal escapes (self-terminating); larger code units are hexadecimal escapes
followed, if necessary, by a string break. Code points are printed as
UTF-8. -/
def elems (q : Char) (es : Array StrElem) (canBreak : Bool) : String := Id.run do
  let mut out := ""
  let mut afterHex := false
  for e in es do
    match e with
    | .unit v =>
      let c := Char.ofNat v
      let isHexChar := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
      let hexFollows := afterHex && isHexChar && v < 0x80
      afterHex := false
      if hexFollows && canBreak then
        -- Break the literal so the previous hex escape ends.
        out := out ++ s!"{q} {q}"
      if hexFollows && !canBreak then
        -- A character constant cannot be broken: an octal escape ends the
        -- previous hex escape and is self-terminating.
        out := out ++ octal3 v
      else if v == '\\'.toNat then out := out ++ "\\\\"
      else if v == q.toNat then out := out ++ "\\" ++ q.toString
      else if v == '?'.toNat then out := out ++ "\\?"
      else if v ≥ 0x20 && v < 0x7F then out := out.push c
      else if v == 10 then out := out ++ "\\n"
      else if v == 9 then out := out ++ "\\t"
      else if v ≤ 0o777 then out := out ++ octal3 v
      else
        out := out ++ "\\x" ++ hexDigits v
        afterHex := true
    | .codePoint v =>
      afterHex := false
      out := out.push (Char.ofNat v)
  return out

def strLit (s : StrLit) : String := encPrefix s.pfx ++ "\"" ++ elems '"' s.elems true ++ "\""

def charLit (c : CharLit) : String :=
  -- A hex escape in a character constant is followed by another element
  -- only in multi-character constants; use an octal escape where possible.
  encPrefix c.pfx ++ "'" ++ elems '\'' c.elems false ++ "'"

def intLit (i : IntLit) : String :=
  let digits := match i.base with
    | .decimal => toString i.value
    | .octal => if i.value == 0 then "0" else "0" ++ String.ofList (Nat.toDigits 8 i.value)
    | .hex => "0x" ++ hexDigits i.value
    | .binary => "0b" ++ String.ofList (Nat.toDigits 2 i.value)
  let suf := (if i.unsigned then "u" else "") ++ match i.long with
    | .none => "" | .long => "l" | .longLong => "ll"
  digits ++ suf

def floatLit (f : FloatLit) : String :=
  let suf := (match f.suffix with | .none => "" | .f => "f" | .l => "l") ++
    (if f.imaginary then "i" else "")
  if f.hex then s!"0x{hexDigits f.mantissa}p{f.exponent}{suf}"
  else s!"{f.mantissa}e{f.exponent}{suf}"

def unaryOp : UnaryOp → String
  | .preInc => "++" | .preDec => "--" | .addrOf => "&" | .deref => "*"
  | .plus => "+" | .neg => "-" | .bitNot => "~" | .lognot => "!"

def binaryOp : BinaryOp → String
  | .mul => "*" | .div => "/" | .mod => "%" | .add => "+" | .sub => "-"
  | .shl => "<<" | .shr => ">>" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
  | .eq => "==" | .ne => "!=" | .bitAnd => "&" | .bitXor => "^" | .bitOr => "|"
  | .logAnd => "&&" | .logOr => "||"

def storage : StorageClass → String
  | .typedef => "typedef" | .extern => "extern" | .static => "static"
  | .threadLocal => "_Thread_local" | .auto => "auto" | .register => "register"
  | .constexpr => "constexpr"

def qual : TypeQual → String
  | .const => "const" | .volatile => "volatile" | .restrict => "restrict"
  | .atomic => "_Atomic"

def baseSpec : BaseTypeSpec → String
  | .void => "void" | .char => "char" | .short => "short" | .int => "int"
  | .long => "long" | .float => "float" | .double => "double" | .signed => "signed"
  | .unsigned => "unsigned" | .bool => "_Bool" | .complex => "_Complex"
  | .imaginary => "_Imaginary" | .builtinVaList => "__builtin_va_list"
  | .int128 => "__int128" | .int128T => "__int128_t" | .uint128T => "__uint128_t"
  | .bitInt => "_BitInt" | .decimalFloat => "_Decimal64"
  | .autoType => "__auto_type"

def tokKind : TokKind → String
  | .ident n => n
  | .kw k => k.spelling
  | .int i => intLit i
  | .float f => floatLit f
  | .char c => charLit c
  -- An opaque attribute argument keeps its tokens: a string is printed as
  -- one token, without the break that `strLit` may insert.
  | .str s => encPrefix s.pfx ++ "\"" ++ elems '"' s.elems false ++ "\""
  | .punct p => p.spelling
  | .pragma t => "_Pragma(\"" ++ t ++ "\")"
  | .eof => ""

def joinSep (sep : String) (xs : Array String) : String := sep.intercalate xs.toList

/-- The opening of a `typeof` specifier: `__typeof__(`, or the C23
spelling (`std`, which only the C23 dialects lex) `typeof(` or
`typeof_unqual(`. -/
def typeofWord (unqual std : Bool) : String :=
  if unqual then "typeof_unqual(" else if std then "typeof(" else "__typeof__("

mutual

/-- The precedence level of an expression's top production: 15 for primary
and postfix expressions, 14 for unary expressions, 13 for casts, 3 to 12
for the binary operators, 2 for conditional and 1 for assignment
expressions, and 0 for the comma operator. -/
partial def level : Expr → Nat
  | .ident .. | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr ..
  | .generic .. | .stmtExpr .. | .index .. | .call .. | .member .. | .arrow ..
  | .postInc .. | .postDec .. | .compoundLit .. | .vaArg .. | .offsetof ..
  | .typesCompatible .. | .paren .. => 15
  | .unary .. | .sizeofExpr .. | .sizeofType .. | .alignofType .. | .alignofExpr ..
  | .extension .. | .realImag .. | .labelAddr .. => 14
  | .cast .. => 13
  | .binary _ op _ _ => binaryLevel op
  | .cond .. => 2
  | .assign .. => 1
  | .comma .. => 0

partial def binaryLevel : BinaryOp → Nat
  | .mul | .div | .mod => 12
  | .add | .sub => 11
  | .shl | .shr => 10
  | .lt | .gt | .le | .ge => 9
  | .eq | .ne => 8
  | .bitAnd => 7
  | .bitXor => 6
  | .bitOr => 5
  | .logAnd => 4
  | .logOr => 3

/-- An expression where the grammar requires level `k` or above:
parenthesised if it is below. -/
partial def atLevel (k : Nat) (e : Expr) : String :=
  if level e ≥ k then expr e else "(" ++ expr e ++ ")"

/-- An assignment expression: an argument, an initialiser or an array
size. -/
partial def operand (e : Expr) : String := atLevel 1 e

/-- The operand of a postfix operator. Numeric constants are parenthesised:
`1 .x` or `0x1e ++` printed without a space would lex as one number. -/
partial def postfixOperand (e : Expr) : String :=
  match e with
  | .int .. | .float .. => "(" ++ expr e ++ ")"
  | _ => atLevel 15 e

/-- Operator `op` before an operand printed as `s`, with a space if the
two would otherwise lex as one token (`- -x`, `& &x`, `+ ++x`). -/
partial def prefixOp (op s : String) : String :=
  if op.back == s.front then op ++ " " ++ s else op ++ s

partial def expr : Expr → String
  | .ident _ n => n
  | .int _ i => intLit i
  | .float _ f => floatLit f
  | .char _ c => charLit c
  | .string _ s => strLit s
  | .bool _ b => if b then "true" else "false"
  | .nullptr _ => "nullptr"
  | .generic _ c as =>
    let assocs := as.map fun
      | .mk _ (some t) e => typeName t ++ ": " ++ operand e
      | .mk _ none e => "default: " ++ operand e
    "_Generic(" ++ operand c ++ String.join (assocs.toList.map (", " ++ ·)) ++ ")"
  | .stmtExpr _ s => "(" ++ stmt 0 s ++ ")"
  | .index _ a i => postfixOperand a ++ "[" ++ expr i ++ "]"
  | .call _ f args => postfixOperand f ++ "(" ++ joinSep ", " (args.map operand) ++ ")"
  | .member _ o f => postfixOperand o ++ "." ++ f
  | .arrow _ p f => postfixOperand p ++ "->" ++ f
  | .postInc _ e => postfixOperand e ++ "++"
  | .postDec _ e => postfixOperand e ++ "--"
  | .compoundLit _ t init _ => "(" ++ typeName t ++ ")" ++ initList init
  | .unary _ op e =>
    -- `++` and `--` take a unary expression, the others a cast expression.
    let k := match op with | .preInc | .preDec => 14 | _ => 13
    prefixOp (unaryOp op) (atLevel k e)
  | .sizeofExpr _ e => "sizeof " ++ atLevel 14 e
  | .sizeofType _ t => "sizeof(" ++ typeName t ++ ")"
  | .alignofType _ gnu t => (if gnu then "__alignof__(" else "_Alignof(") ++ typeName t ++ ")"
  | .alignofExpr _ e => "__alignof__ " ++ atLevel 14 e
  | .cast _ t e => "(" ++ typeName t ++ ")" ++ atLevel 13 e
  | .binary _ op l r =>
    -- Left-associative: the right operand binds tighter.
    let k := binaryLevel op
    atLevel k l ++ " " ++ binaryOp op ++ " " ++ atLevel (k + 1) r
  | .cond _ c t e => atLevel 3 c ++ " ? " ++ expr t ++ " : " ++ atLevel 2 e
  | .assign _ op l r =>
    let o := match op with
      | none => "="
      | some b => binaryOp b ++ "="
    atLevel 14 l ++ " " ++ o ++ " " ++ atLevel 1 r
  | .comma _ l r => expr l ++ ", " ++ atLevel 1 r
  | .vaArg _ ap t => "__builtin_va_arg(" ++ operand ap ++ ", " ++ typeName t ++ ")"
  | .offsetof _ t path =>
    let p := (path.toList.zip (List.range path.size)).map fun (d, i) =>
      match d with
      | .field _ n => (if i == 0 then "" else ".") ++ n
      | .index _ e => "[" ++ expr e ++ "]"
      | .range _ lo hi => "[" ++ expr lo ++ " ... " ++ expr hi ++ "]"
    "__builtin_offsetof(" ++ typeName t ++ ", " ++ String.join p ++ ")"
  | .typesCompatible _ a b =>
    "__builtin_types_compatible_p(" ++ typeName a ++ ", " ++ typeName b ++ ")"
  | .extension _ e => "__extension__ " ++ atLevel 13 e
  | .realImag _ im e => (if im then "__imag__ " else "__real__ ") ++ atLevel 13 e
  | .labelAddr _ n => "&&" ++ n
  | .paren _ e => "(" ++ expr e ++ ")"

/-- A constant expression (a conditional expression). -/
partial def constExpr (e : Expr) : String := atLevel 2 e

partial def designator : Designator → String
  | .field _ n => "." ++ n
  | .index _ e => "[" ++ constExpr e ++ "]"
  | .range _ lo hi => "[" ++ constExpr lo ++ " ... " ++ constExpr hi ++ "]"

partial def initList (items : Array InitItem) : String :=
  let is := items.map fun
    | .mk ds i =>
      (if ds.isEmpty then "" else String.join (ds.toList.map designator) ++ " = ") ++
        initializer i
  "{" ++ joinSep ", " is ++ "}"

partial def initializer : Initializer → String
  | .expr e => operand e
  | .list _ items => initList items

partial def attrArgs : AttrArgs → String
  | .none => ""
  | .exprs es => "(" ++ joinSep ", " (es.map operand) ++ ")"
  | .tokens ts => "(" ++ joinSep " " (ts.map tokKind) ++ ")"

partial def attrib : Attribute → String
  | .mk _ ns n args std =>
    let name := match ns with
      | some p => p ++ "::" ++ n
      | none => n
    if std then "[[" ++ name ++ attrArgs args ++ "]]"
    else "__attribute__((" ++ name ++ attrArgs args ++ "))"

partial def attrs (as : Array Attribute) : String :=
  String.join (as.toList.map fun a => attrib a ++ " ")

partial def structSpec : StructSpec → String
  | .mk isUnion as tag members trailing _ =>
    let kw := if isUnion then "union " else "struct "
    let t := match tag with | some n => n ++ " " | none => ""
    let body := match members with
      | none => ""
      | some ms => "{ " ++ String.join (ms.toList.map structMember) ++ "}"
    kw ++ attrs as ++ t ++ body ++ (if trailing.isEmpty then "" else " " ++ attrs trailing)

partial def structMember : StructMember → String
  | .field _ specs ds =>
    let d := ds.map fun
      | .mk _ d w as =>
        (match d with | some d => declarator d | none => "") ++
          (match w with | some w => " : " ++ constExpr w | none => "") ++
          (if as.isEmpty then "" else " " ++ attrs as)
    declSpecs specs ++ " " ++ joinSep ", " d ++ "; "
  | .staticAssert _ c m =>
    "_Static_assert(" ++ constExpr c ++ (match m with | some (_, s) => ", " ++ strLit s | none => "") ++ "); "
  | .pragma _ t => "\n#pragma " ++ t ++ "\n"

partial def enumSpec : EnumSpec → String
  | .mk as tag under es trailing _ =>
    let t := match tag with | some n => n ++ " " | none => ""
    let u := match under with | some ty => ": " ++ typeName ty ++ " " | none => ""
    let body := match es with
      | none => ""
      | some es => "{ " ++ joinSep ", " (es.map fun
          | .mk _ n as v => n ++ (if as.isEmpty then "" else " " ++ attrs as) ++
              (match v with | some v => " = " ++ constExpr v | none => "")) ++ " }"
    "enum " ++ attrs as ++ t ++ u ++ body ++ (if trailing.isEmpty then "" else " " ++ attrs trailing)

partial def typeSpec : TypeSpec → String
  | .base _ b => baseSpec b
  | .struct _ s => structSpec s
  | .enum _ e => enumSpec e
  | .typedefName _ n => n
  | .typeofExpr _ u d e => typeofWord u d ++ expr e ++ ")"
  | .typeofType _ u d t => typeofWord u d ++ typeName t ++ ")"
  | .atomic _ t => "_Atomic(" ++ typeName t ++ ")"

partial def declSpec : DeclSpec → String
  | .storage _ s => storage s
  | .type t => typeSpec t
  | .qual _ q => qual q
  | .func _ .inline => "inline"
  | .func _ .noreturn => "_Noreturn"
  | .alignasType _ t => "_Alignas(" ++ typeName t ++ ")"
  | .alignasExpr _ e => "_Alignas(" ++ constExpr e ++ ")"
  | .attr a => attrib a

partial def declSpecs (ss : Array DeclSpec) : String := joinSep " " (ss.map declSpec)

partial def declarator : Declarator → String
  | .mk ptrs d =>
    let p := String.join (ptrs.toList.map fun
      | .mk _ qs as =>
        -- C23 attributes directly after the `*`, then qualifiers, then GNU
        -- attributes.
        "*" ++ attrs (as.filter fun | .mk _ _ _ _ std => std) ++
          String.join (qs.toList.map fun q => qual q ++ " ") ++
          attrs (as.filter fun | .mk _ _ _ _ std => !std))
    p ++ directDecl d

partial def directDecl : DirectDecl → String
  | .name _ n as => n ++ (if as.isEmpty then "" else " " ++ attrs as)
  | .abstract => ""
  | .paren _ as d => "(" ++ attrs as ++ declarator d ++ ")"
  | .array _ d qs st size as =>
    let inner := (if st then "static " else "") ++ String.join (qs.toList.map fun q => qual q ++ " ")
    let sz := match size with
      | .none => ""
      | .star _ => "*"
      | .expr e => operand e
    directDecl d ++ "[" ++ inner ++ sz ++ "]" ++ (if as.isEmpty then "" else attrs as)
  | .func _ d ps as => directDecl d ++ "(" ++ params ps ++ ")" ++ (if as.isEmpty then "" else attrs as)

partial def params : Params → String
  | .empty as => if as.isEmpty then "" else attrs as
  | .identList ns => joinSep ", " (ns.map (·.2))
  | .prototype ps v =>
    let s := ps.map fun
      | .mk _ specs d as =>
        declSpecs specs ++ " " ++ declarator d ++ (if as.isEmpty then "" else " " ++ attrs as)
    joinSep ", " s ++ (if v then (if ps.isEmpty then "..." else ", ...") else "")

partial def typeName : TypeName → String
  | .mk _ specs d => declSpecs specs ++ (match d with
      | .mk #[] .abstract => ""
      | d => " " ++ declarator d)

partial def initDeclarator : InitDeclarator → String
  | .mk _ lead d lbl as init =>
    attrs lead ++ declarator d ++
      (match lbl with | some (_, s) => " __asm__(" ++ strLit s ++ ")" | none => "") ++
      (if as.isEmpty then "" else " " ++ attrs as) ++
      (match init with | some i => " = " ++ initializer i | none => "")

partial def declaration : Declaration → String
  -- An attribute declaration whose specifiers are all empty (`[[]];`).
  | .mk _ #[] #[] => "__attribute__(());"
  | .mk _ specs inits =>
    declSpecs specs ++ (if inits.isEmpty then "" else " " ++ joinSep ", " (inits.map initDeclarator)) ++ ";"
  | .staticAssert _ c m =>
    "_Static_assert(" ++ constExpr c ++ (match m with | some (_, s) => ", " ++ strLit s | none => "") ++ ");"

/-- A declaration in a block or a `for` clause. Without specifiers but C23
attributes, where an empty GNU attribute specifier made it one
(`__attribute__(()) x;`, `__attribute__(()) [[maybe_unused]] x;`, #389), an
empty GNU specifier is printed first: without it the declarators would
re-parse as an expression statement. -/
partial def blockDeclaration : Declaration → String
  | d@(.mk _ specs inits) =>
    if !inits.isEmpty && specs.all (fun | .attr (.mk _ _ _ _ true) => true | _ => false) then
      -- (Without specifiers, `declaration` starts with the space.)
      (if specs.isEmpty then "__attribute__(())" else "__attribute__(()) ") ++ declaration d
    else declaration d
  | d => declaration d

partial def asmStmt : AsmStmt → String
  | .mk _ quals tmpl ext outs ins clobs labels =>
    let q := String.join (quals.toList.map fun
      | .volatile => "__volatile__ " | .inline => "__inline__ " | .goto => "goto ")
    let op (o : AsmOperand) : String := match o with
      | .mk _ n c e => (match n with | some n => "[" ++ n ++ "] " | none => "") ++
          strLit c ++ " (" ++ expr e ++ ")"
    let rest := if !ext then "" else
      " : " ++ joinSep ", " (outs.map op) ++ " : " ++ joinSep ", " (ins.map op) ++
      (if clobs.isEmpty && labels.isEmpty then "" else " : " ++ joinSep ", " (clobs.map strLit)) ++
      (if labels.isEmpty then "" else " : " ++ joinSep ", " labels)
    "__asm__ " ++ q ++ "(" ++ strLit tmpl ++ rest ++ ")"

partial def indent (n : Nat) : String := "".pushn ' ' (2 * n)

partial def stmt (n : Nat) : Stmt → String
  | .labeled _ l as s =>
    attrs (as.filter fun | .mk _ _ _ _ std => std) ++ l ++ ": " ++
      attrs (as.filter fun | .mk _ _ _ _ std => !std) ++ stmt n s
  | .case _ e s => "case " ++ constExpr e ++ ": " ++ stmt n s
  | .caseRange _ lo hi s => "case " ++ constExpr lo ++ " ... " ++ constExpr hi ++ ": " ++ stmt n s
  | .default _ s => "default: " ++ stmt n s
  | .compound _ items =>
    "{\n" ++ String.join (items.toList.map fun i => indent (n + 1) ++ blockItem (n + 1) i ++ "\n") ++
      indent n ++ "}"
  | .expr _ as e => attrs as ++ (match e with | some e => expr e | none => "") ++ ";"
  | .if _ c t e =>
    "if (" ++ expr c ++ ") " ++ stmt n t ++
      (match e with | some e => " else " ++ stmt n e | none => "")
  | .switch _ e s => "switch (" ++ expr e ++ ") " ++ stmt n s
  | .while _ c s => "while (" ++ expr c ++ ") " ++ stmt n s
  | .doWhile _ s c => "do " ++ stmt n s ++ " while (" ++ expr c ++ ");"
  | .for _ i c st s =>
    let ini := match i with
      | .none => ";"
      | .expr e => expr e ++ ";"
      | .decl d => blockDeclaration d
    "for (" ++ ini ++ " " ++ (match c with | some c => expr c | none => "") ++ "; " ++
      (match st with | some e => expr e | none => "") ++ ") " ++ stmt n s
  | .goto _ l => "goto " ++ l ++ ";"
  | .computedGoto _ e => "goto " ++ prefixOp "*" (expr e) ++ ";"
  | .continue _ => "continue;"
  | .break _ => "break;"
  | .return _ e => "return" ++ (match e with | some e => " " ++ expr e | none => "") ++ ";"
  | .asm a => asmStmt a ++ ";"
  | .pragma _ t => "\n#pragma " ++ t ++ "\n"
  | .withPragma _ t s => "\n#pragma " ++ t ++ "\n" ++ indent n ++ stmt n s
  | .attributed _ as s => attrs as ++ stmt n s

partial def blockItem (n : Nat) : BlockItem → String
  | .decl d => blockDeclaration d
  | .stmt s => stmt n s

end

def externalDecl : ExternalDecl → String
  | .decl d => declaration d
  | .func f =>
    declSpecs f.specs ++ " " ++ declarator f.decl ++
      String.join (f.krDecls.toList.map fun d => " " ++ declaration d) ++ " " ++ stmt 0 f.body
  | .asm _ t => "__asm__(" ++ strLit t ++ ");"
  | .pragma _ t => "#pragma " ++ t
  | .empty _ => ";"

/-- Print a translation unit. With `guardGnu` (for the ISO dialects), each
declaration and function definition is prefixed with `__extension__`, which
the parser discards: GNU-only syntax inside it, accepted under an original
`__extension__` or in a system header, then re-parses in the same dialect. -/
def translationUnit (tu : TranslationUnit) (guardGnu : Bool := false) : String :=
  String.join (tu.decls.toList.map fun d =>
    let g := match d with
      | .decl _ | .func _ => if guardGnu then "__extension__ " else ""
      | _ => ""
    g ++ externalDecl d ++ "\n")

end LeanCFrontend.Syntax.Print
