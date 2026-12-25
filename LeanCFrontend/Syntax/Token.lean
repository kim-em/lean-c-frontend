/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Diagnostic
import Std.Data.HashSet

/-!
# Tokens

The tokens of C11 6.4 (after preprocessing), with their source positions.
Literal tokens carry their exact values: integer constants as natural
numbers, floating constants as an exact `mantissa × radix ^ exponent`, and
character and string literals as sequences of code units and code points.
-/

namespace LeanCFrontend.Syntax

/-- Keywords, under their canonical names. Alternative spellings (`_Bool`
and `bool`, `__inline__` and `inline`, ...) map to the same keyword. -/
inductive Keyword where
  | auto | break | case | char | const | continue | default | do | double | else
  | enum | extern | float | for | goto | if | inline | int | long | register
  | restrict | return | short | signed | sizeof | static | struct | switch
  | typedef | union | unsigned | void | volatile | while
  /-- `_Alignas`, `alignas` (C23). -/
  | alignas
  /-- `_Alignof`, `alignof` (C23). -/
  | alignof
  /-- `__alignof__`, `__alignof`: GNU, also accepts an expression. -/
  | gnuAlignof
  /-- `_Atomic`. -/
  | atomic
  /-- `_Bool`, `bool` (C23). -/
  | bool
  /-- `_Complex`, `__complex__`. -/
  | complex
  /-- `_Generic`. -/
  | generic
  /-- `_Imaginary`. -/
  | imaginary
  /-- `_Noreturn`. -/
  | noreturn
  /-- `_Static_assert`, `static_assert` (C23). -/
  | staticAssert
  /-- `_Thread_local`, `thread_local` (C23), `__thread` (GNU). -/
  | threadLocal
  -- C23
  | constexpr | false | nullptr | true
  /-- `typeof` (GNU dialects before C23), `__typeof__`, `__typeof`. -/
  | typeof
  /-- `typeof` in the C23 dialects, which GCC types apart from
  `__typeof__`: it drops the qualifiers of a function type (#384). -/
  | typeofStd
  /-- `typeof_unqual` (C23). -/
  | typeofUnqual
  -- GNU
  /-- `__attribute__`, `__attribute`. -/
  | attribute
  /-- `__extension__`. -/
  | extension
  /-- `asm` (GNU dialects), `__asm__`, `__asm`. -/
  | asm
  | builtinVaArg
  | builtinOffsetof
  | builtinVaList
  | builtinTypesCompatibleP
  /-- `__int128`. -/
  | int128
  /-- `__int128_t`, GCC's name for `__int128` (a type name, so it takes no
  `signed` or `unsigned`). -/
  | int128T
  /-- `__uint128_t`, GCC's name for `unsigned __int128`. -/
  | uint128T
  -- Recognised only to be rejected with a clear diagnostic.
  /-- `__real__`, `__real`. -/
  | real
  /-- `__imag__`, `__imag`. -/
  | imag
  /-- `__auto_type`. -/
  | autoType
  /-- `__label__`. -/
  | label
  /-- `_BitInt`. -/
  | bitInt
  /-- `_Decimal32`, `_Decimal64`, `_Decimal128`. -/
  | decimalFloat
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A spelling of the keyword that is a keyword in every dialect where the
keyword exists (C23-only keywords have their C23 spelling). -/
def Keyword.spelling : Keyword → String
  | .auto => "auto" | .break => "break" | .case => "case" | .char => "char"
  | .const => "const" | .continue => "continue" | .default => "default" | .do => "do"
  | .double => "double" | .else => "else" | .enum => "enum" | .extern => "extern"
  | .float => "float" | .for => "for" | .goto => "goto" | .if => "if" | .inline => "inline"
  | .int => "int" | .long => "long" | .register => "register" | .restrict => "restrict"
  | .return => "return" | .short => "short" | .signed => "signed" | .sizeof => "sizeof"
  | .static => "static" | .struct => "struct" | .switch => "switch" | .typedef => "typedef"
  | .union => "union" | .unsigned => "unsigned" | .void => "void" | .volatile => "volatile"
  | .while => "while" | .alignas => "_Alignas" | .alignof => "_Alignof"
  | .gnuAlignof => "__alignof__" | .atomic => "_Atomic" | .bool => "_Bool"
  | .complex => "_Complex" | .generic => "_Generic" | .imaginary => "_Imaginary"
  | .noreturn => "_Noreturn" | .staticAssert => "_Static_assert"
  | .threadLocal => "_Thread_local" | .constexpr => "constexpr" | .false => "false"
  | .nullptr => "nullptr" | .true => "true" | .typeof => "__typeof__" | .typeofStd => "typeof"
  | .typeofUnqual => "typeof_unqual" | .attribute => "__attribute__"
  | .extension => "__extension__" | .asm => "__asm__" | .builtinVaArg => "__builtin_va_arg"
  | .builtinOffsetof => "__builtin_offsetof" | .builtinVaList => "__builtin_va_list"
  | .builtinTypesCompatibleP => "__builtin_types_compatible_p" | .real => "__real__"
  | .imag => "__imag__" | .int128 => "__int128" | .int128T => "__int128_t"
  | .uint128T => "__uint128_t" | .autoType => "__auto_type"
  | .label => "__label__" | .bitInt => "_BitInt" | .decimalFloat => "_Decimal64"

/-- Punctuators (C11 6.4.6). Digraphs map to the punctuator they spell. -/
inductive Punct where
  | lbracket | rbracket | lparen | rparen | lbrace | rbrace | dot | arrow
  | inc | dec | amp | star | plus | minus | tilde | bang
  | slash | percent | shl | shr | lt | gt | le | ge | eqeq | ne
  | caret | pipe | ampamp | pipepipe | question | colon | semi | ellipsis
  | assign | mulAssign | divAssign | modAssign | addAssign | subAssign
  | shlAssign | shrAssign | andAssign | xorAssign | orAssign
  | comma | hash | hashhash
  /-- `::`, in C23 attribute names. -/
  | coloncolon
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

def Punct.spelling : Punct → String
  | .lbracket => "[" | .rbracket => "]" | .lparen => "(" | .rparen => ")"
  | .lbrace => "{" | .rbrace => "}" | .dot => "." | .arrow => "->"
  | .inc => "++" | .dec => "--" | .amp => "&" | .star => "*" | .plus => "+"
  | .minus => "-" | .tilde => "~" | .bang => "!" | .slash => "/" | .percent => "%"
  | .shl => "<<" | .shr => ">>" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
  | .eqeq => "==" | .ne => "!=" | .caret => "^" | .pipe => "|" | .ampamp => "&&"
  | .pipepipe => "||" | .question => "?" | .colon => ":" | .semi => ";"
  | .ellipsis => "..." | .assign => "=" | .mulAssign => "*=" | .divAssign => "/="
  | .modAssign => "%=" | .addAssign => "+=" | .subAssign => "-=" | .shlAssign => "<<="
  | .shrAssign => ">>=" | .andAssign => "&=" | .xorAssign => "^=" | .orAssign => "|="
  | .comma => "," | .hash => "#" | .hashhash => "##" | .coloncolon => "::"

inductive IntBase where
  | decimal | octal | hex | binary
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The `l`/`ll` part of an integer suffix. -/
inductive LongSuffix where
  | none | long | longLong
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- An integer constant (C11 6.4.4.1). Its type is decided by the
elaborator from the value, base and suffix. -/
structure IntLit where
  value : Nat
  base : IntBase
  unsigned : Bool
  long : LongSuffix
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive FloatSuffix where
  /-- No suffix: `double`. -/
  | none
  /-- `f`, `F`: `float`. -/
  | f
  /-- `l`, `L`: `long double`. -/
  | l
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A floating constant (C11 6.4.4.2). Its exact value is
`mantissa × radix ^ exponent`, where the radix is 10 for decimal and 2 for
hexadecimal constants. -/
structure FloatLit where
  hex : Bool
  mantissa : Nat
  exponent : Int
  suffix : FloatSuffix
  /-- A GNU imaginary constant: the suffix also has `i`, `j`, `I` or `J`. -/
  imaginary : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The encoding prefix of a character constant or string literal. -/
inductive EncPrefix where
  | none
  /-- `u8` -/
  | utf8
  /-- `u` -/
  | utf16
  /-- `U` -/
  | utf32
  /-- `L` -/
  | wide
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- One element of a character constant or string literal. Values below
0x80 (whether written directly or as escapes) are code units, the same in
every encoding. Octal and hexadecimal escapes give code units of any value.
Source characters from 0x80 up, and universal character names, give code
points, which the elaborator encodes for the literal's prefix. -/
inductive StrElem where
  | unit (value : Nat)
  | codePoint (value : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

structure CharLit where
  pfx : EncPrefix
  elems : Array StrElem
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A string literal, after the concatenation of adjacent literals
(translation phase 6) when it appears in the syntax tree. -/
structure StrLit where
  pfx : EncPrefix
  elems : Array StrElem
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive TokKind where
  | ident (name : String)
  | kw (k : Keyword)
  | int (lit : IntLit)
  | float (lit : FloatLit)
  | char (lit : CharLit)
  | str (lit : StrLit)
  | punct (p : Punct)
  /-- A `#pragma` line from the preprocessor; the text after `pragma`. -/
  | pragma (text : String)
  | eof
  deriving DecidableEq, Repr, Inhabited, BEq

structure Token where
  kind : TokKind
  pos : SrcPos
  /-- The token is in a system header (line-marker flag 3). -/
  sysHeader : Bool := false
  /-- The token's presumed file is a system header by its include context
  (the line marker that entered it had flag 3), whatever the token's own
  flag: a token of a system header's macro expanded in a program's file is
  `sysHeader` but not `sysFile`, and one of a predefined or program's macro
  expanded in a system header is `sysFile` but not `sysHeader`. -/
  sysFile : Bool := false
  /-- A GNU spelling outside the GNU dialects (a binary constant before
  C23, the `\e` escape), or a C11 keyword in `c99` (which GCC accepts as an
  extension there): the diagnostic ID and message to report unless
  GNU syntax is allowed where the token is consumed, under `__extension__`
  or in a system header. The lexer cannot tell, so the parser reports it. -/
  gnuOnly : Option (String × String) := none
  /-- The byte offset of the token in the text the lexer read (the
  preprocessed translation unit), where `pos.offset` is its offset in its
  file's text (`SrcPos.offset`). -/
  start : Nat := 0
  /-- The byte offset just after the token in the text the lexer read
  (`start` is where it starts): with `--cpp=external`, the token's
  range in the preprocessed text. 0 for the end-of-file token. -/
  stop : Nat := 0
  /-- With the built-in preprocessor: 1 + the index of the preprocessor's
  output token that this token is, in the tables of its provenance
  (`InternalCpp.Provenance`), which give its spelling range
  (`Provenance.spelling?`, see `SpellKind`) and its macro-expansion record;
  0 with `--cpp=external`, and for a `#pragma` line. -/
  pp : Nat := 0
  /-- With the built-in preprocessor's provenance, for a token produced by
  a macro invocation that ends at a closing `)` in the file: the presumed
  line and column of that `)` (`InternalCpp.Provenance.ends`), where GCC 14
  reports a diagnostic about an escape in a literal at the token
  (`Token.litAt`, #634); none otherwise. -/
  invEnd : Option (Nat × Nat) := none
  /-- With the built-in preprocessor's provenance, for a constant with a
  GNU spelling (`gnuOnly`) produced by macro replacement from a token
  spelled in a macro's arguments: the presumed line and column of that
  spelling (`InternalCpp.Provenance.written`), where GCC 14 reports the
  diagnostic (`Parser.gnuStep`, #642); none otherwise. -/
  writtenAt : Option (Nat × Nat) := none
  deriving Repr, Inhabited, BEq

/-- Where a diagnostic about an escape in a literal (or about the value of
a character constant) is reported, at the token `t`: the character
constant, or the token after a string literal and the literals
concatenated with it (docs/DIALECTS.md, *Escape sequences*). As GCC 14
reports it, that is the token's place, or for a token produced by a
function-like macro invocation, the closing `)` where the outermost
invocation ends (`Token.invEnd`, #634), with the token's file and offset,
so that the diagnostic keeps the token's expansion notes. -/
def Token.litAt (t : Token) : SrcPos :=
  match t.invEnd with
  | some (line, col) => { t.pos with line, col }
  | none => t.pos

/-- The system headers of a lexed translation unit: the presumed files of
its tokens that are system headers by their include context
(`Token.sysFile`). Where the tokens of a file come from macros does not
matter: a program's file that expands a system header's macros (`NULL`,
`EOF`, glibc's `__REDIRECT`), even as its last tokens, is not one, and a
system header that expands predefined macros (`__SIZE_TYPE__`) or the
program's, even as its last tokens, still is. (`#pragma GCC system_header`
in a header that is not one marks only the tokens after it, `sysHeader`.) -/
def systemFiles (toks : Array Token) : Std.HashSet String :=
  toks.foldl (fun acc t => if t.sysFile then acc.insert t.pos.file else acc) {}

/-- The sections of a lexed translation unit (`Ast.Program.sections`,
#402): its runs of consecutive tokens of one presumed file, in order, each
as its file and the offset of its first token (`SrcPos.offset`). The
end-of-file token is in none. -/
def sectionsOf (toks : Array Token) : Array (String × Nat) :=
  toks.foldl (init := #[]) fun acc t =>
    if t.kind == .eof then acc
    else match acc.back? with
      | some (f, _) => if f == t.pos.file then acc else acc.push (t.pos.file, t.pos.offset)
      | none => acc.push (t.pos.file, t.pos.offset)

end LeanCFrontend.Syntax
