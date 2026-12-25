/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend
import LeanCFrontendTests.Harness

/-! Unit tests for the lexer and parser. -/

namespace LeanCFrontendTests.SyntaxTests
open LeanCFrontend LeanCFrontend.Syntax

def kinds (d : Dialect) (s : String) : List TokKind :=
  ((lex d "t.c" s).1.toList.map (·.kind)).filter (· != .eof)

def one (s : String) (d : Dialect := Dialect.default) : Option TokKind :=
  match kinds d s with
  | [k] => some k
  | _ => none

def errId (s : String) (d : Dialect := Dialect.default) : Option String :=
  (lex d "t.c" s).2[0]?.map (·.id)

def int (v : Nat) (b : IntBase) (u : Bool := false) (l : LongSuffix := .none) : Option TokKind :=
  some (.int { value := v, base := b, unsigned := u, long := l })

def flt (hex : Bool) (m : Nat) (e : Int) (s : FloatSuffix := .none) (im : Bool := false) :
    Option TokKind :=
  some (.float { hex, mantissa := m, exponent := e, suffix := s, imaginary := im })

def c23 : Dialect := ⟨.c23, false⟩
def c17 : Dialect := ⟨.c17, false⟩

def lexerTests : List TestCase :=
  [checkEq "decimal" (one "42") (int 42 .decimal),
   checkEq "zero is octal" (one "0") (int 0 .octal),
   checkEq "zero with suffix is octal" (one "0u") (int 0 .octal true),
   checkEq "non-ASCII is not a hex digit" (match parsePPNumber Dialect.default "0xı" with
     | .ok _ => none | .error (id, _) => some id) (some "lex.bad-number"),
   checkEq "non-ASCII in a hex fraction" (match parsePPNumber Dialect.default "0x1.ıp0" with
     | .ok _ => none | .error (id, _) => some id) (some "lex.bad-number"),
   checkEq "separator before a float suffix" (errId "0x1p2'f" c23) (some "lex.digit-separator"),
   checkEq "separator in an exponent" (one "0x1p2'0" c23) (flt true 1 20),
   checkEq "separator in a decimal exponent" (one "1e1'0" c23) (flt false 1 10),
   checkEq "separator in a fraction" (one "1.0'5" c23) (flt false 105 (-2)),
   checkEq "separator in octal" (one "0'7" c23) (int 7 .octal),
   checkEq "separator between hex digits" (one "0x1'f" c23) (int 0x1f .hex),
   checkEq "separator after the point" (errId "1.'5" c23) (some "lex.digit-separator"),
   checkEq "separator before the exponent marker" (errId "1'e5" c23) (some "lex.digit-separator"),
   checkEq "separator after the prefix" (errId "0x'1" c23) (some "lex.digit-separator"),
   checkEq "separator after the exponent marker" (errId "1e'1" c23) (some "lex.digit-separator"),
   checkEq "separator before an integer suffix" (errId "1'u" c23) (some "lex.digit-separator"),
   checkEq "separator after a hex point" (errId "0x1.'8p0" c23) (some "lex.digit-separator"),
   checkEq "octal" (one "0777") (int 511 .octal),
   checkEq "octal zero" (one "00") (int 0 .octal),
   checkEq "hex" (one "0xDEADbeef") (int 0xDEADBEEF .hex),
   checkEq "binary gnu" (one "0b1011") (int 11 .binary),
   checkEq "binary c23" (one "0B1011" c23) (int 11 .binary),
   checkEq "binary c17 is tagged" ((lex c17 "t.c" "0b1").1[0]?.map (·.gnuOnly.map (·.1)))
     (some (some "lex.binary-constant")),
   checkEq "u" (one "1u") (int 1 .decimal true),
   checkEq "UL" (one "1UL") (int 1 .decimal true .long),
   checkEq "lu" (one "1lu") (int 1 .decimal true .long),
   checkEq "ll" (one "1ll") (int 1 .decimal false .longLong),
   checkEq "LLU" (one "0x1LLU") (int 1 .hex true .longLong),
   checkEq "mixed-case ll rejected" (errId "1lL") (some "lex.bad-suffix"),
   checkEq "big value kept exactly" (one "123456789012345678901234567890")
     (int 123456789012345678901234567890 .decimal),
   checkEq "digit separators c23" (one "1'000'000" c23) (int 1000000 .decimal),
   checkEq "digit separator in hex" (one "0xFF'FF" c23) (int 0xFFFF .hex),
   checkEq "8 in octal" (errId "08") (some "lex.bad-number"),
   checkEq "wb suffix" (errId "1wb" c23) (some "unsupported.bitint"),
   checkEq "float" (one "1.5") (flt false 15 (-1)),
   checkEq "float exp" (one "1.5e3") (flt false 15 2),
   checkEq "float leading dot" (one ".25") (flt false 25 (-2)),
   checkEq "float trailing dot" (one "5.") (flt false 5 0),
   checkEq "float f" (one "2.0f") (flt false 20 (-1) .f),
   checkEq "float L" (one "1e10L") (flt false 1 10 .l),
   checkEq "float neg exp" (one "1E-5") (flt false 1 (-5)),
   checkEq "hex float" (one "0x1.8p1") (flt true 0x18 (1 - 4)),
   checkEq "hex float no frac" (one "0x1p-2") (flt true 1 (-2)),
   checkEq "hex float frac only" (one "0x.8p0") (flt true 8 (-4)),
   checkEq "hex float needs exponent" (errId "0x1.8") (some "lex.bad-number"),
   checkEq "imaginary" (one "1.0i") (flt false 10 (-1) .none true),
   checkEq "imaginary float" (one "2.5Fj") (flt false 25 (-1) .f true),
   checkEq "imaginary iF" (one "1.0iF") (flt false 10 (-1) .f true),
   checkEq "imaginary tagged in c17" ((lex c17 "t.c" "1.0i").1[0]?.map (·.gnuOnly.map (·.1)))
     (some (some "lex.imaginary-constant")),
   checkEq "two imaginary letters" (errId "1.0ij") (some "lex.bad-suffix"),
   checkEq "imaginary long double rejected" (errId "1.0il") (some "unsupported.complex"),
   checkEq "integer imaginary rejected" (errId "2i") (some "unsupported.complex"),
   checkEq "decimal float rejected" (errId "1.0df") (some "unsupported.decimal-float"),
   checkEq "char" (one "'a'") (some (.char { pfx := .none, elems := #[.unit 97] })),
   checkEq "char escapes" (one "'\\n'") (some (.char { pfx := .none, elems := #[.unit 10] })),
   checkEq "char octal" (one "'\\377'") (some (.char { pfx := .none, elems := #[.unit 255] })),
   checkEq "char hex" (one "L'\\x1234'") (some (.char { pfx := .wide, elems := #[.unit 0x1234] })),
   checkEq "multichar" (one "'ab'") (some (.char { pfx := .none, elems := #[.unit 97, .unit 98] })),
   checkEq "ucn" (one "u'\\u00e9'") (some (.char { pfx := .utf16, elems := #[.codePoint 0xE9] })),
   checkEq "utf-8 source char" (one "U'é'") (some (.char { pfx := .utf32, elems := #[.codePoint 0xE9] })),
   checkEq "bad ucn" (errId "'\\u0041'") (some "lex.bad-ucn"),
   -- As in GCC, one identifier, with one error (#583).
   checkEq "a bad ucn stays in its identifier"
     ((kinds Dialect.default "a\\u0001b \\u0002", (lex Dialect.default "t.c" "a\\u0001b \\u0002").2.size))
     ([.ident "a\\u0001b", .ident "\\u0002"], 2),
   checkEq "gnu escape \\e" (one "'\\e'") (some (.char { pfx := .none, elems := #[.unit 27] })),
   checkEq "\\e tagged in c17" ((lex c17 "t.c" "'\\e'").1[0]?.map (·.gnuOnly.map (·.1)))
     (some (some "lex.bad-escape")),
   -- GCC 14's other GNU escapes (#591): the character itself, tagged
   -- outside the GNU dialects as `\e` is.
   checkEq "gnu escapes \\( \\[ \\{ \\%" (one "\"\\(\\[\\{\\%\"")
     (some (.str { pfx := .none, elems := #[.unit 40, .unit 91, .unit 123, .unit 37] })),
   checkEq "\\% tagged in c17" ((lex c17 "t.c" "'\\%'").1[0]?.map (·.gnuOnly.map (·.2)))
     (some (some "the escape sequence '\\%' requires a GNU dialect or '__extension__'")),
   checkEq "\\) is not a GNU escape" (errId "'\\)'") (some "lex.bad-escape"),
   -- As GCC 14, an unknown escape in a system header is its character,
   -- without a diagnostic (#591).
   checkEq "an unknown escape in a system header"
     ((lex Dialect.default "t.c" "# 1 \"/usr/include/x.h\" 1 3\n'\\q' \"\\ \"").1.toList.map (·.kind)
       |>.take 2, (lex Dialect.default "t.c" "# 1 \"/usr/include/x.h\" 1 3\n'\\q' \"\\ \"").2.size)
     ([.char { pfx := .none, elems := #[.unit 113] }, .str { pfx := .none, elems := #[.unit 32] }], 0),
   -- Not a malformed `\o` or `\N`, which GCC 14 reads as delimited and
   -- named escapes (#591, #600); a well-formed `\o{101}` is accepted.
   checkEq "\\o and \\N in a system header"
     (((lex Dialect.default "t.c" "# 1 \"/usr/include/x.h\" 1 3\n\"\\o{101}\" '\\o' '\\N'").2.map (·.id)).toList)
     ["lex.bad-escape", "lex.bad-escape"],
   -- GCC 14's delimited escapes (#600): in every dialect, tagged outside
   -- the GNU dialects as `\e` is (also in a system header: the parser
   -- lets it through there).
   checkEq "delimited escapes"
     (one "\"\\o{101}\\x{42}\\x{0043}\\u{e9}\\u{24}\"")
     (some (.str { pfx := .none, elems := #[.unit 65, .unit 66, .unit 67, .codePoint 0xE9, .unit 36] })),
   checkEq "a delimited escape in a wide character constant"
     (one "L'\\x{1234}'") (some (.char { pfx := .wide, elems := #[.unit 0x1234] })),
   checkEq "delimited escapes are tagged in c17, with the first one"
     ((lex c17 "t.c" "\"\\n\\x{41}\\o{7}\" '\\u{e9}'").1.toList.take 2 |>.map (·.gnuOnly.map (·.2)))
     [some "the escape sequence '\\x{41}' requires a GNU dialect or '__extension__'",
      some "the escape sequence '\\u{e9}' requires a GNU dialect or '__extension__'"],
   checkEq "delimited escapes are not tagged in gnu17"
     ((lex Dialect.default "t.c" "\"\\x{41}\" '\\o{7}'").1.toList.take 2 |>.map (·.gnuOnly))
     [none, none],
   checkEq "malformed delimited escapes, as GCC 14"
     (((lex Dialect.default "t.c" ("\"\\x{}\" \"\\x{41\" \"\\o{8}\" \"\\o\" \"\\u{}\" \"\\u{41}\" " ++
         "\"\\u{e9\" \"\\N\" \"\\N{}\" \"\\N{a\" \"\\x{4 1}\"")).2.map fun d => (d.id, d.message)).toList)
     [("lex.bad-escape", "empty delimited escape sequence"),
      ("lex.bad-escape", "'\\x{' not terminated with '}' after \\x{41"),
      ("lex.bad-escape", "'\\o{' not terminated with '}' after \\o{"),
      ("lex.bad-escape", "'\\o' not followed by '{'"),
      ("lex.bad-ucn", "empty delimited escape sequence"),
      ("lex.bad-ucn", "invalid universal character name"),
      ("lex.bad-ucn", "'\\u{' not terminated with '}' after \\u{e9"),
      ("lex.bad-escape", "'\\N' not followed by '{'"),
      ("lex.bad-escape", "empty named universal character escape sequence"),
      ("lex.bad-escape", "'\\N{' not terminated with '}' after \\N{a"),
      ("lex.bad-escape", "'\\x{' not terminated with '}' after \\x{4")],
   checkEq "a named universal character is not supported"
     (errId "\"\\N{LATIN SMALL LETTER E WITH ACUTE}\"") (some "unsupported.named-escape"),
   -- The diagnostics about an escape are where GCC 14 reports them
   -- (#625): in a string literal, at the token after it and the literals
   -- concatenated with it (or the end of the text); in a character
   -- constant, at the constant.
   checkEq "an escape's diagnostic is where GCC 14 reports it"
     (((lex Dialect.default "t.c" "int s = u8\"ab\\q\" \"\\x\";\n  'x\\u12';").2.map
       fun d => (d.pos.line, d.pos.col, d.pos.offset, d.start)).toList)
     [(1, 22, 21, 21), (1, 22, 21, 21), (2, 3, 25, 25)],
   checkEq "an escape's diagnostic after a string literal on another line, and at the end of the text"
     (((lex Dialect.default "t.c" "f(\"\\q\"\n\n  \"a\"\n  ) \"\\q\"").2.map
       fun d => (d.pos.line, d.pos.col, d.start)).toList)
     [(4, 3, 16), (4, 9, 22)],
   -- A stray character between the literal and the next token: the
   -- diagnostics stay in text order.
   checkEq "an escape's diagnostic after a stray character"
     (((lex Dialect.default "t.c" "\"\\q\" @ ;").2.map fun d => (d.id, d.pos.col)).toList)
     [("lex.stray-character", 6), ("lex.bad-escape", 8)],
   -- Every literal of a run shares the token after it; a pragma the parser
   -- ignores is no part of the run's end (GCC 14 concatenates the literals
   -- on either side of it), a positional one is.
   checkEq "the escape diagnostics of a run of literals, across an ignored pragma"
     (((lex Dialect.default "t.c" "\"\\q\" \"\\q\"\n#pragma foo\n\"\\q\" ;\n\"\\q\"\n#pragma pack(1)\n;").2.map
       fun d => (d.pos.line, d.pos.col)).toList)
     [(3, 6), (3, 6), (3, 6), (5, 1)],
   checkEq "an escape's diagnostic in an unterminated literal is at the literal"
     (((lex Dialect.default "t.c" "x = \"\\q\n;").2.map fun d => (d.id, d.pos.col)).toList)
     [("lex.bad-escape", 5), ("lex.unterminated-string", 5)],
   -- `\é` (`\` and a character from 0x80) in a system header is that
   -- character in a literal without a prefix or with `u8`, as GCC 14
   -- (#626); elsewhere, and with another prefix, an error, about the
   -- whole character.
   checkEq "\\é in a system header"
     (((lex Dialect.default "t.c" "# 1 \"s.h\" 3\n\"\\é\" u8\"\\é\" '\\é'").1.toList.take 3).map (·.kind),
      ((lex Dialect.default "t.c" "# 1 \"s.h\" 3\n\"\\é\" u8\"\\é\" '\\é'").2.size))
     ([.str { pfx := .none, elems := #[.codePoint 0xE9] }, .str { pfx := .utf8, elems := #[.codePoint 0xE9] },
       .char { pfx := .none, elems := #[.codePoint 0xE9] }], 0),
   checkEq "\\é elsewhere, and in a wide literal in a system header"
     (((lex Dialect.default "t.c" "\"\\é\";\n# 1 \"s.h\" 3\nL\"\\é\" u\"\\é\";").2.map fun d => (d.id, d.message)).toList)
     [("lex.bad-escape", "unknown escape sequence '\\é'"), ("lex.bad-escape", "unknown escape sequence '\\é'"),
      ("lex.bad-escape", "unknown escape sequence '\\é'")],
   -- A combining mark (C11 Annex D.2) first in an identifier, as GCC 14
   -- in every dialect (#626); after the first character it is allowed.
   checkEq "a combining mark first in an identifier"
     (((lex Dialect.default "t.c" "\\u0301 \\u{301}a \\U000020D0 \u0301b a\\u0301 a\u0301 \\u0300\\u0301").2.map
       fun d => (d.id, d.pos.col, d.message)).toList)
     [("lex.bad-ident-start", 1, "universal character \\u0301 is not valid at the start of an identifier"),
      ("lex.bad-ident-start", 8, "universal character \\u{301} is not valid at the start of an identifier"),
      ("lex.bad-ident-start", 17, "universal character \\U000020D0 is not valid at the start of an identifier"),
      ("lex.bad-ident-start", 28, "extended character \u0301 is not valid at the start of an identifier"),
      ("lex.bad-ident-start", 44, "universal character \\u0300 is not valid at the start of an identifier")],
   -- A character outside C11 Annex D.1 in an identifier (6.4.2.1p3), as
   -- GCC 14 in every dialect (#628): an error as a universal character
   -- name (in a pp-number too); in UTF-8, a stray character, whole.
   checkEq "a universal character name outside Annex D.1 in an identifier or pp-number"
     (((lex Dialect.default "t.c" "a\\u00a0 \\u00d7 b\\u{3000} 1\\uFE45 c\\u0040").2.map
       fun d => (d.id, d.pos.col, d.message)).toList)
     [("lex.bad-ucn", 1, "universal character \\u00a0 is not valid in an identifier"),
      ("lex.bad-ucn", 9, "universal character \\u00d7 is not valid in an identifier"),
      ("lex.bad-ucn", 16, "universal character \\u{3000} is not valid in an identifier"),
      ("lex.bad-ucn", 26, "universal character \\uFE45 is not valid in an identifier"),
      ("lex.bad-suffix", 26, "invalid suffix '\\uFE45' on integer constant '1\\uFE45'"),
      ("lex.bad-ucn", 34, "universal character \\u0040 is not valid in an identifier")],
   checkEq "the ends of Annex D.1's ranges, U+FD3E and $ in identifiers"
     ((lex Dialect.default "t.c" "a\\u00a8 a\\u00ff \\u2054 \\uFD3E \\uFE47 \\U000EFFFD a\\u0024 a¨").2.size) 0,
   checkEq "a UTF-8 character outside Annex D.1 is a stray character"
     ((lex Dialect.default "t.c" "a\u00a0b 1\u00d7").1.toList.map (·.kind),
      ((lex Dialect.default "t.c" "a\u00a0b 1\u00d7").2.map fun d => (d.id, d.pos.col)).toList)
     ([.ident "a", .ident "b", .int { value := 1, base := .decimal, unsigned := false, long := .none }, .eof],
      [("lex.stray-character", 2), ("lex.stray-character", 7)]),
   -- U+110000 to U+7FFFFFFF in a literal: GCC 14 accepts them in the GNU
   -- dialects with a warning, which is not among the frontend's (#628).
   checkEq "universal character names outside the UCS codespace in literals"
     (((lex Dialect.default "t.c" "\"\\U00110000\" \"\\u{110000}\" '\\u{7FFFFFFF}' \"\\U80000000\" \"\\u{FFFFFFFFFF}\" ;").2.map
       fun d => (d.id, d.message)).toList)
     [("lex.bad-ucn", "\\U00110000 is outside the UCS codespace"),
      ("lex.bad-ucn", "\\u{110000} is outside the UCS codespace"),
      ("lex.bad-ucn", "\\u{7FFFFFFF} is outside the UCS codespace"),
      ("lex.bad-ucn", "invalid universal character name"),
      ("lex.bad-ucn", "invalid universal character name")],
   checkEq "U+10FFFF in literals"
     ((lex Dialect.default "t.c" "\"\\U0010FFFF\" \"\\u{10FFFF}\" '\\u{0010FFFF}'").2.size) 0,
   -- The escapes of a literal from the built-in preprocessor are read with
   -- the rules of its expansion site (`sites`), not of the file it was
   -- spelled in (#628): a system header's literal used in the program, and
   -- the program's used in a system header.
   checkEq "a literal's escapes are read by its expansion site"
     (let text := "# 1 \"s.h\" 3\n\"\\q\" \"\\e\";\n# 3 \"t.c\"\n\"\\q\" '\\e';\n"
      let at_ (sub : String) : Nat := (text.splitOn sub)[0]!.utf8ByteSize
      let o1 := at_ "\"\\q\" \"\\e\";"
      let o2 := at_ "\"\\q\" '\\e';"
      let outs := #[o1 * 16777216 + 4, (o1 + 5) * 16777216 + 4, (o1 + 9) * 16777216 + 1,
        o2 * 16777216 + 4, (o2 + 5) * 16777216 + 4, (o2 + 9) * 16777216 + 1]
      let (toks, ds) := lex c17 "t.c" text #[0, 0, 0, 0, 0, 0] outs (sites := #[2, 2, 2, 3, 3, 3])
      (ds.map (·.id) |>.toList, (toks.filterMap (·.gnuOnly)).size,
       toks.toList.filterMap fun t => match t.kind with
         | .str l => some l.elems | .char l => some l.elems | _ => none))
     (["lex.bad-escape"], 1, [#[], #[.unit 27], #[.unit 113], #[.unit 27]]),
   -- A string literal's escapes are read with the rules of the place of
   -- the token after it and the literals concatenated with it, where GCC 14
   -- reports their diagnostics (#634): by that token's expansion site with
   -- the built-in preprocessor, by the line markers' flag from the text
   -- alone, as GCC 14 reads its own preprocessed output.
   checkEq "a string literal's escapes are read where the token after it is"
     (let text := "# 1 \"s.h\" 3\n\"\\q\" \"\\e\";\n# 3 \"t.c\"\n\"\\q\" \"\\e\";\n"
      let at_ (sub : String) : Nat := (text.splitOn sub)[0]!.utf8ByteSize
      let o1 := at_ "\"\\q\" \"\\e\";\n#"
      let o2 := text.utf8ByteSize - 11
      let outs := #[o1 * 16777216 + 4, (o1 + 5) * 16777216 + 4, (o1 + 9) * 16777216 + 1,
        o2 * 16777216 + 4, (o2 + 5) * 16777216 + 4, (o2 + 9) * 16777216 + 1]
      -- The program's literals before a system header's `;`, and a system
      -- header's before the program's.
      let (toks, ds) := lex c17 "t.c" text #[0, 0, 0, 0, 0, 0] outs (sites := #[2, 2, 3, 3, 3, 2])
      (ds.map (fun d => (d.id, d.pos.line)) |>.toList, (toks.filterMap (·.gnuOnly)).size,
       toks.toList.filterMap fun t => match t.kind with
         | .str l => some l.elems | _ => none))
     ([("lex.bad-escape", 3)], 1, [#[.unit 113], #[.unit 27], #[], #[.unit 27]]),
   checkEq "without a provenance, by the line markers' flag of the token after the literal"
     (let text := "# 1 \"t.c\"\nconst char *s = \"\\q\"\n# 1 \"s.h\" 3\n;\n# 2 \"t.c\"\nconst char *t =\n# 2 \"t.c\" 3\n\"\\e\" \"\\q\"\n# 2 \"t.c\"\n;\n"
      let (toks, ds) := lex c17 "t.c" text
      (ds.map (fun d => (d.id, d.pos.line, d.pos.col)) |>.toList, (toks.filterMap (·.gnuOnly)).size,
       toks.toList.filterMap fun t => match t.kind with
         | .str l => some l.elems | _ => none))
     ([("lex.bad-escape", 2, 1)], 1, [#[.unit 113], #[.unit 27], #[]]),
   checkEq "the other characters may start an identifier"
     ((lex Dialect.default "t.c" "\\u02FF \\u0370 \\u1DBF \\u1E00 \\u20CF \\u2100 \\uFE1F \\uFE30 \\u0E31 \\u0660").2.size) 0,
   -- The GNU extension diagnostic of an escape (`Token.gnuOnly`), where
   -- GCC 14's -pedantic-errors reports it, as the lexer's (#625).
   checkEq "a GNU escape's diagnostic in a string literal is at the token after it"
     (((parseText c17 "t.c" "const char *s = \"\\e\" \"x\";\nint c = '\\e';").2.map
       fun d => (d.id, d.range.map (·.start.line), d.range.map (·.start.col))).toList)
     [("lex.bad-escape", some 1, some 25), ("lex.bad-escape", some 2, some 9)],
   checkEq "GNU escapes' diagnostics in a run of string literals"
     (((parseText c17 "t.c" "const char *s = \"\\e\" \"\\(\" \"x\" \"\\%\";").2.map
       fun d => (d.id, d.range.map (·.start.col))).toList)
     [("lex.bad-escape", some 35), ("lex.bad-escape", some 35), ("lex.bad-escape", some 35)],
   checkEq "no delimited universal character name, so no error, in c17"
     (((lex c17 "t.c" "\\u{301}").2.map (·.id)).toList) ["lex.stray-character"],
   -- In identifiers and pp-numbers GCC 14 reads delimited and named
   -- universal character names in the GNU dialects only (#600).
   checkEq "a delimited universal character name in an identifier"
     (kinds Dialect.default "a\\u{e9} \\u{E9}b a\\u00e9")
     [.ident "aé", .ident "éb", .ident "aé"],
   checkEq "a bad delimited universal character name in an identifier"
     (kinds Dialect.default "a\\u{41}b", ((lex Dialect.default "t.c" "a\\u{41}b").2.map (·.id)).toList)
     ([.ident "a\\u{41}b"], ["lex.bad-ucn"]),
   checkEq "an empty delimited universal character name ends an identifier"
     ((lex Dialect.default "t.c" "a\\u{}").2.map (·.id)).toList ["lex.stray-character"],
   checkEq "a named universal character in an identifier"
     ((lex Dialect.default "t.c" "a\\N{LATIN SMALL LETTER E WITH ACUTE}").2.map (·.id)).toList
     ["unsupported.named-escape"],
   checkEq "no delimited universal character name in a c17 identifier"
     ((lex c17 "t.c" "a\\u{e9}").2.map (·.id)).toList ["lex.stray-character"],
   checkEq "1\\u{e9} is one constant in gnu17, not in c17"
     ((kinds Dialect.default "1\\u{e9}").length, (kinds c17 "1\\u{e9}").length,
      ((lex Dialect.default "t.c" "1\\u{e9} 1\\u{41}").2.map (·.id)).toList)
     (1, 5, ["lex.bad-suffix", "lex.bad-ucn", "lex.bad-suffix"]),
   -- A universal character name continues a pp-number, as in GCC (#591):
   -- one token, an invalid suffix, and for one that is not valid in an
   -- identifier, also that error.
   checkEq "1\\u00e9 is one invalid constant"
     ((kinds Dialect.default "1\\u00e9 1\\U000000e9u").length,
      ((lex Dialect.default "t.c" "1\\u00e9").2.map (·.id)).toList,
      ((lex Dialect.default "t.c" "1\\u00e9").2.map (·.message)).toList)
     (2, ["lex.bad-suffix"], ["invalid suffix '\\u00e9' on integer constant '1\\u00e9'"]),
   checkEq "1\\u0041 and 1.0\\u00e9i"
     (((lex Dialect.default "t.c" "1\\u0041 1.0\\u00e9i 1\\u00e9j").2.map (·.id)).toList)
     ["lex.bad-ucn", "lex.bad-suffix", "lex.bad-suffix", "lex.bad-suffix"],
   checkEq "an incomplete universal character name ends the pp-number"
     ((kinds Dialect.default "1\\u12").length) 2,
   -- As GCC 14 (#591): a sign after a universal character name ending in
   -- `e` continues the pp-number; a suffix with one is never a `_BitInt`
   -- or imaginary suffix; and a backslash at the end of the text after a
   -- number is a stray character.
   checkEq "1\\u00ee+2 is one constant" ((kinds Dialect.default "1\\u00ee+2").length) 1,
   checkEq "1wb\\u00e9, 0x1\\u00e9 and 0x1wb\\u00e9"
     (((lex Dialect.default "t.c" "1wb\\u00e9 0x1\\u00e9 0x1wb\\u00e9").2.map (·.id)).toList)
     ["lex.bad-suffix", "lex.bad-suffix", "lex.bad-suffix"],
   checkEq "a number then a backslash at the end"
     (((lex Dialect.default "t.c" "1\\").2.map (·.id)).toList) ["lex.stray-character"],
   checkEq "u8 char c17" (errId "u8'a'" c17) (some "lex.u8-char"),
   checkEq "u8 char c23" (one "u8'a'" c23) (some (.char { pfx := .utf8, elems := #[.unit 97] })),
   checkEq "empty char" (errId "''") (some "lex.empty-char"),
   -- A rejected constant or literal is still a token (#583).
   checkEq "a rejected number is a token" (kinds Dialect.default "08 1abc 0x 1.0e 1'0")
     [errorConstant, errorConstant, errorConstant, errorConstant, errorConstant],
   checkEq "an empty char is a token" (one "''") (some (.char { pfx := .none, elems := #[.unit 0] })),
   checkEq "a char with a bad escape is a token" ((one "'\\q'").isSome) true,
   checkEq "a string with a bad escape is a token" ((one "\"a\\qb\"").isSome) true,
   checkEq "an unterminated string is not" (kinds Dialect.default "\"abc") [],
   checkEq "string" (one "\"a\\tb\"") (some (.str { pfx := .none, elems := #[.unit 97, .unit 9, .unit 98] })),
   checkEq "u8 string" (one "u8\"x\"") (some (.str { pfx := .utf8, elems := #[.unit 120] })),
   checkEq "L prefix needs adjacency" (kinds Dialect.default "L \"x\"")
     [.ident "L", .str { pfx := .none, elems := #[.unit 120] }],
   checkEq "unterminated" (errId "\"abc") (some "lex.unterminated-string"),
   -- Only with the external preprocessor, whose output the lexer reads,
   -- can these reach it.
   checkEq "unterminated char" (errId "'a") (some "lex.unterminated-char"),
   checkEq "unterminated comment" (errId "a /* b") (some "lex.unterminated-comment"),
   checkEq "directive in preprocessed input" (errId "#define A 1\nA") (some "lex.directive"),
   checkEq "keyword" (one "while") (some (.kw .while)),
   checkEq "gnu keyword" (one "__attribute__") (some (.kw .attribute)),
   checkEq "typeof is gnu-only before c23" (one "typeof" c17) (some (.ident "typeof")),
   checkEq "typeof in gnu17" (one "typeof") (some (.kw .typeof)),
   -- C23 `typeof` is lexed apart from `__typeof__`, which GCC types
   -- differently for a qualified function type (#384), also in gnu23.
   checkEq "typeof in c23" (one "typeof" c23) (some (.kw .typeofStd)),
   checkEq "typeof in gnu23" (one "typeof" ⟨.c23, true⟩) (some (.kw .typeofStd)),
   checkEq "__typeof__ in gnu23" (one "__typeof__" ⟨.c23, true⟩) (some (.kw .typeof)),
   checkEq "bool in c23" (one "bool" c23) (some (.kw .bool)),
   checkEq "bool in c17" (one "bool" c17) (some (.ident "bool")),
   checkEq "asm in c11" (one "asm" ⟨.c11, false⟩) (some (.ident "asm")),
   checkEq "ucn identifier" (one "caf\\u00e9") (some (.ident "café")),
   checkEq "dollar identifier" (one "$x") (some (.ident "$x")),
   checkEq "punctuators" (kinds Dialect.default "a->b++<<=c...")
     [.ident "a", .punct .arrow, .ident "b", .punct .inc, .punct .shlAssign, .ident "c",
      .punct .ellipsis],
   checkEq "digraphs" (kinds Dialect.default "<: :> <% %> %: %:%:")
     [.punct .lbracket, .punct .rbracket, .punct .lbrace, .punct .rbrace, .punct .hash,
      .punct .hashhash],
   checkEq ":: only in c23" (kinds Dialect.default "::") [.punct .colon, .punct .colon],
   checkEq ":: in c23" (kinds c23 "::") [.punct .coloncolon],
   checkEq "comments" (kinds Dialect.default "a /* x */ b // y\nc") [.ident "a", .ident "b", .ident "c"],
   checkEq "pragma" (kinds Dialect.default "#pragma once\nx") [.pragma "once", .ident "x"],
   checkEq "stray" (errId "`") (some "lex.stray-character"),
   checkEq "line marker positions"
     (((lex Dialect.default "t.c" "# 7 \"f.h\" 1 3\n  x\n").1[0]?).map fun t => (t.pos, t.start, t.sysHeader))
     (some (⟨"f.h", 7, 3, 2⟩, 16, true)),
   -- Offsets in the files' texts (#402): without the line markers and the
   -- blank lines, each file's text continuing where it stopped.
   checkEq "offsets in the files' texts"
     ((lex Dialect.default "m.c" ("# 1 \"m.c\"\nint a;\n# 1 \"h.h\" 1\n\n  \nint b;\n# 5 \"h.h\"\n" ++
        "int c;\n# 2 \"m.c\" 2\n\nint d;\n")).1.toList.filterMap fun t =>
        if let .ident n := t.kind then some (n, t.pos.file, t.pos.offset) else none)
     [("a", "m.c", 4), ("b", "h.h", 4), ("c", "h.h", 11), ("d", "m.c", 11)],
   -- Blank lines in a comment, and a last line of white space, are not
   -- in the file's text either (#402 review).
   checkEq "blank lines in a comment"
     (let off (src : String) := ((lex Dialect.default "m.c" src).1.toList.filterMap fun t =>
        if let .ident n := t.kind then some (n, t.pos.offset) else none)
      (off "/* c\n\n  \n*/\nint a;\n", off "/* c\n*/\nint a;\n"))
     ([("a", 12)], [("a", 12)]),
   checkEq "a last line of white space"
     (let eof (src : String) := ((lex Dialect.default "m.c" src).1.back?).map (·.pos.offset)
      (eof "int a;\n  ", eof "int a;\n", eof "int a;\n\n\t"))
     (some 7, some 7, some 7),
   checkEq "sections"
     (Syntax.sectionsOf (lex Dialect.default "m.c" ("# 1 \"m.c\"\nint a;\n# 1 \"h.h\" 1\nint b;\n" ++
        "# 2 \"m.c\" 2\nint d;\n")).1).toList
     [("m.c", 0), ("h.h", 0), ("m.c", 7)],
   -- The program's file uses a system header's macro (its tokens marked
   -- system); the header expands a predefined macro (its tokens not).
   checkEq "system files"
     (let text := "# 1 \"m.c\"\n# 1 \"s.h\" 1 3\nint\n# 2 \"s.h\"\nlong\n# 2 \"s.h\" 3\nx;\n" ++
        "# 2 \"m.c\" 2\nvoid *p =\n# 3 \"m.c\" 3\n((void *)0)\n# 3 \"m.c\"\n;\n"
      (Syntax.systemFiles (lex Dialect.default "m.c" text).1).toList)
     ["s.h"],
   checkEq "line 0 clamped"
     (((lex Dialect.default "t.c" "# 0 \"f.h\"\nx").1[0]?).map (·.pos.line)) (some 1),
   checkEq "line marker without a number"
     (errId "#line \"f.c\"\nx") (some "lex.bad-line-marker"),
   checkEq "malformed line marker keeps the location"
     (((lex Dialect.default "t.c" "#line \"f.c\"\nx").1[0]?).map (·.pos)) (some ⟨"t.c", 2, 1, 12⟩),
   checkEq "line marker with a bad number"
     (errId "# 5x \"f.c\"\nx") (some "lex.bad-line-marker"),
   checkEq "escaped file name"
     (((lex Dialect.default "t.c" "# 2 \"a\\\\b\\\"c\"\nx").1[0]?).map (·.pos.file)) (some "a\\b\"c"),
   -- GCC writes a newline in a file name as `\n` (lean-c-frontend#345),
   -- other bytes as they are; the built-in preprocessor writes octal.
   checkEq "file name with a simple escape"
     (((lex Dialect.default "t.c" "# 2 \"a\\n\\tb\"\nx").1[0]?).map (·.pos.file)) (some "a\n\tb"),
   checkEq "file name with an octal escape"
     (((lex Dialect.default "t.c" "# 2 \"a\\012\\033b\"\nx").1[0]?).map (·.pos.file)) (some "a\n\x1bb")]

def parse1 (s : String) (d : Dialect := Dialect.default) : Option ExternalDecl :=
  let (tu, ds) := parseText d "t.c" s
  if ds.isEmpty then tu.decls.back? else none

def parseErr (s : String) (d : Dialect := Dialect.default) : Option String :=
  (parseText d "t.c" s).2[0]?.map (·.id)

/-- The expression initialising the last declared object. -/
def initOf (s : String) : Option Expr :=
  match parse1 s with
  | some (.decl (.mk _ _ #[.mk _ _ _ _ _ (some (.expr e))])) => some e
  | _ => none

def isCast : Option Expr → Bool
  | some (.cast ..) => true
  | _ => false

def isBinary (op : BinaryOp) : Option Expr → Bool
  | some (.binary _ o _ _) => o == op
  | _ => false

def parserTests : List TestCase :=
  [check "typedef cast" (isCast (initOf "typedef int T; int *p; int x = (T)*p;")),
   check "parenthesised object is multiplication"
     (isBinary .mul (initOf "int a, *p; int x = (a)*p;")),
   check "shadowed typedef is an object"
     (match parse1 "typedef int T; void f(void) { int T = 1; T * 2; }" with
      | some (.func _) => true
      | _ => false),
   check "precedence" (match initOf "int x = 1 + 2 * 3;" with
      | some (.binary _ .add _ (.binary _ .mul _ _)) => true
      | _ => false),
   check "left associativity" (match initOf "int x = 1 - 2 - 3;" with
      | some (.binary _ .sub (.binary _ .sub _ _) _) => true
      | _ => false),
   check "assignment is right associative" (match parse1 "int a, b; void f(void) { a = b = 1; }" with
      | some (.func f) => match f.body with
        | .compound _ #[.stmt (.expr _ _ (some (.assign _ none _ (.assign ..))))] => true
        | _ => false
      | _ => false),
   check "conditional" (match initOf "int a; int x = a ? 1 : a ? 2 : 3;" with
      | some (.cond _ _ _ (.cond ..)) => true
      | _ => false),
   check "sizeof type vs expression" (match initOf "int a; int x = sizeof(int) + sizeof a;" with
      | some (.binary _ .add (.sizeofType ..) (.sizeofExpr ..)) => true
      | _ => false),
   check "sizeof compound literal" (match initOf "int x = sizeof (int){1};" with
      | some (.sizeofExpr _ (.compoundLit ..)) => true
      | _ => false),
   check "string concatenation" (match initOf "char *s = \"ab\" L\"c\";" with
      | some (.string _ s) => s.pfx == .wide && s.elems.size == 3
      | _ => false),
   checkEq "string prefix mismatch" (parseErr "void *s = u\"a\" U\"b\";")
     (some "parse.string-prefix-mismatch"),
   check "K&R definition" (match parse1 "int f(a, b) int a; char b; { return a; }" with
      | some (.func f) => f.krDecls.size == 2
      | _ => false),
   check "function returning function pointer"
     (match parse1 "int (*f(int a))(int b) { return 0; }" with
      | some (.func _) => true
      | _ => false),
   check "parenthesised name definition"
     (match parse1 "int (g)(int a) { return a; }" with
      | some (.func _) => true
      | _ => false),
   check "abstract function parameter" (parse1 "typedef int T; void f(int (T));").isSome,
   check "label named like a typedef"
     (parse1 "typedef int T; void f(void) { T: ; }").isSome,
   check "for scope" (parse1 "typedef int T; void f(void) { for (int T = 0; T < 3; T++) ; T x; }").isSome,
   check "enumerator shadows typedef" (parse1 "typedef int A; void f(void) { enum { A }; int x = A; }").isSome,
   check "parameter shadows typedef in body"
     (parse1 "typedef int T; int f(int T) { return T + 1; }").isSome,
   check "a parameter is visible in a later parameter"
     -- `n` shadows the typedef: `sizeof (n)` is of the parameter, not the type.
     (match parse1 "typedef int n; void f(int n, int a[sizeof (n)]);" with
      | some (.decl (.mk _ _ #[.mk _ _ (.mk #[] (.func _ _ (.prototype #[_,
          .mk _ _ (.mk #[] (.array _ _ _ _ (.expr (.sizeofExpr _ (.paren _ (.ident _ "n")))) _)) _] _) _)) _ _ _])) => true
      | _ => false),
   checkEq "recovery continues" ((parseText Dialect.default "t.c"
       "int a = ; int b; int c = (; int d;").1.decls.size) 2,
   checkEq "recovery reports each error" ((parseText Dialect.default "t.c"
       "int a = ; int b; int c = (; int d;").2.size) 2,
   checkEq "recovery inside a block keeps later statements"
     ((parseText Dialect.default "t.c" "void f(void) { int x = ; x = 1; } int g;").2.size) 1,
   checkEq "scope restored after an error"
     ((parseText Dialect.default "t.c"
       "typedef int T; void f(void) { { int T; T = ; } T y; } T z;").2.size) 1,
   checkEq "too deep" (parseErr ("int x = " ++ "".pushn '(' 5000 ++ "1" ++ "".pushn ')' 5000 ++ ";"))
     (some "parse.too-deeply-nested"),
   check "asm statement operands" (match parse1
       "void f(int x) { int y; __asm__ volatile (\"\" : \"=r\"(y) : \"r\"(x) : \"memory\"); }" with
      | some (.func f) => match f.body with
        | .compound _ #[_, .stmt (.asm (.mk _ qs _ true outs ins cl _))] =>
          qs == #[.volatile] && outs.size == 1 && ins.size == 1 && cl.size == 1
        | _ => false
      | _ => false),
   check "asm ::: in C23" (match parse1 "void f(void) { asm (\"\" ::: \"memory\"); }" ⟨.c23, true⟩ with
      | some (.func f) => match f.body with
        | .compound _ #[.stmt (.asm (.mk _ _ _ true #[] #[] cl _))] => cl.size == 1
        | _ => false
      | _ => false),
   check "asm label" (match parse1 "int f(void) __asm__(\"g\");" with
      | some (.decl (.mk _ _ #[.mk _ _ _ (some _) _ _])) => true
      | _ => false),
   check "attribute after struct body" (match parse1 "struct S { char c; } __attribute__((packed));" with
      | some (.decl (.mk _ #[.type (.struct _ (.mk _ #[] _ _ as _))] #[])) => as.size == 1
      | _ => false),
   check "the closing brace, or the keyword without a body"
     (let cols (src : String) : Option (Nat × Nat) := match parse1 src with
        | some (.decl (.mk _ #[.type (.struct k (.mk _ _ _ _ _ c))] _)) => some (k.pos.col, c.pos.col)
        | some (.decl (.mk _ #[.type (.enum k (.mk _ _ _ _ _ c))] _)) => some (k.pos.col, c.pos.col)
        | _ => none
      cols "struct S { int a; };" == some (1, 19) && cols "struct S;" == some (1, 1) &&
        cols "union U;" == some (1, 1) && cols "enum E { A };" == some (1, 12) &&
        cols "enum E x;" == some (1, 1)),
   check "C23 attributes" (parse1 "[[nodiscard, gnu::cold]] int f(void);" ⟨.c23, false⟩).isSome,
   checkEq "C23 attributes rejected in C17" (parseErr "[[nodiscard]] int f(void);" ⟨.c17, false⟩)
     (some "parse.expected-declaration"),
   check "designators" (match parse1 "struct { int a[3]; } s = { .a[1] = 2, .a = { [0 ... 1] = 3 } };" with
      | some (.decl (.mk _ _ #[.mk _ _ _ _ _ (some (.list _ #[
          .mk #[.field _ "a", .index _ (.int _ i1)] (.expr (.int _ v1)),
          .mk #[.field _ "a"] (.list _ #[.mk #[.range _ (.int _ lo) (.int _ hi)] (.expr (.int _ v2))])]))])) =>
        i1.value == 1 && v1.value == 2 && lo.value == 0 && hi.value == 1 && v2.value == 3
      | _ => false),
   check "statement expression" (match initOf "int x = ({ int y = 1; y; });" with
      | some (.stmtExpr _ (.compound _ items)) => items.size == 2
      | _ => false),
   check "case range" (parse1 "void f(int x) { switch (x) { case 1 ... 3: break; } }").isSome,
   check "generic" (match initOf "int a; int x = _Generic(a, int: 1, default: 2);" with
      | some (.generic _ _ as) => as.size == 2
      | _ => false),
   check "offsetof" (match initOf "struct S { int a[2]; } s; unsigned long x = __builtin_offsetof(struct S, a[1]);" with
      | some (.offsetof _ _ p) => p.size == 2
      | _ => false),
   check "va_arg" (parse1 "int f(__builtin_va_list ap) { return __builtin_va_arg(ap, int); }").isSome,
   check "typeof" (parse1 "int a; __typeof__(a) b; typeof(int *) c;").isSome,
   check "_Atomic specifier and qualifier" (parse1 "_Atomic(int) a; _Atomic int b; int *_Atomic c;").isSome,
   check "bit-fields" (parse1 "struct S { int a : 3, : 0, b : 1; };").isSome,
   check "anonymous members" (parse1 "struct S { union { int a; float b; }; struct { int c; }; };").isSome,
   check "file-scope asm" (match parse1 "__asm__(\".text\");" with
      | some (.asm ..) => true
      | _ => false),
   check "pragma at file scope" (match parse1 "#pragma weak foo\n" with
      | some (.pragma _ t) => t == "weak foo"
      | _ => false),
   check "implicit int parses" (parse1 "f(void) { return 0; }").isSome,
   check "extra semicolon in GNU" (parse1 "int a;;").isSome,
   checkEq "extra semicolon in ISO" (parseErr "int a;;" ⟨.c11, false⟩) (some "parse.empty-declaration"),
   check "compound literal after prefix increment" (match initOf "int x = ++(int){1};" with
      | some (.unary _ .preInc (.compoundLit ..)) => true
      | _ => false),
   checkEq "cast after prefix increment" (parseErr "int y; int x = ++(int)y;") (some "parse.expected"),
   check "parameter-list enumerator visible in the body"
     (match parse1 "typedef int E; int f(enum { E = 42 } arg) { return E; }" with
      | some (.func f) => match f.body with
        | .compound _ #[.stmt (.return _ (some (.ident _ "E")))] => true
        | _ => false
      | _ => false),
   check "prototype scope of a declaration is discarded"
     (parse1 "typedef int E; int f(enum { E = 1 } a); E y;").isSome,
   check "attributes before a later declarator are kept"
     (match parse1 "static int x, __attribute__((used)) y;" with
      | some (.decl (.mk _ _ #[.mk _ #[] _ _ #[] _, .mk _ #[.mk _ none "used" .none false] _ _ #[] _])) => true
      | _ => false),
   check "leading attributes are read once"
     (match parse1 "typedef long E; void f(void) { __attribute__((aligned(sizeof(E) * sizeof(enum { E })))) int v; }" with
      | some (.func f) => match f.body with
        | .compound _ #[.decl (.mk _ specs _)] => match specs[0]? with
          | some (DeclSpec.attr (.mk _ _ "aligned" (.exprs #[.binary _ .mul (.sizeofType ..) (.sizeofType ..)]) _)) => true
          | _ => false
        | _ => false
      | _ => false),
   check "C23 label attributes are kept"
     (match parse1 "void f(void) { [[maybe_unused]] L: ; }" ⟨.c23, false⟩ with
      | some (.func f) => match f.body with
        | .compound _ #[.stmt (.labeled _ "L" #[.mk _ none "maybe_unused" .none true] _)] => true
        | _ => false
      | _ => false),
   check "GNU label attributes after the colon"
     (match parse1 "void f(void) { L: __attribute__((unused)); }" with
      | some (.func f) => match f.body with
        | .compound _ #[.stmt (.labeled _ "L" #[.mk _ none "unused" .none false] (.expr _ #[] none))] => true
        | _ => false
      | _ => false),
   check "C23 attributes after a pointer star"
     (match parse1 "int * [[gnu::aligned(16)]] p;" ⟨.c23, false⟩ with
      | some (.decl (.mk _ _ #[.mk _ _ (.mk #[.mk _ #[] #[.mk _ (some "gnu") "aligned" _ true]] _) _ _ _])) => true
      | _ => false),
   check "__extension__ declaration in a for initialiser"
     (parse1 "void h(void) { for (__extension__ int i = 0; i < 1; ++i) {} }").isSome,
   check "pragmas in a member list are kept"
     (match parse1 "struct S {
#pragma GCC diagnostic push
 int a;
};" with
      | some (.decl (.mk _ #[.type (.struct _ (.mk _ _ _ (some #[.pragma _ t, .field ..]) _ _))] #[])) =>
        t == "GCC diagnostic push"
      | _ => false),
   checkEq "statement expression in C17" (parseErr "int f(void) { return ({ 1; }); }" c17)
     (some "parse.gnu-extension"),
   checkEq "case range in C17" (parseErr "void f(int x) { switch (x) { case 1 ... 2: ; } }" c17)
     (some "parse.gnu-extension"),
   checkEq "range designator in C17" (parseErr "int a[3] = { [0 ... 1] = 1 };" c17)
     (some "parse.gnu-extension"),
   checkEq "empty member list in C17" (parseErr "struct S { };" c17) (some "parse.gnu-extension"),
   checkEq "extra member semicolon in C17" (parseErr "struct S { int a;; };" c17)
     (some "parse.gnu-extension"),
   check "GNU syntax under __extension__ in C17"
     (parse1 "int f(int x) { return __extension__ ({ int y = x; switch (y) { case 1 ... 2: ; } y; }); }" c17).isSome,
   check "GNU syntax in a system header in C17"
     (parse1 "# 1 \"/usr/include/x.h\" 1 3\nint a[2] = { [0 ... 1] = 1 };" c17).isSome,
   checkEq "unnamed parameter in a C17 definition" (parseErr "int f(int) { return 0; }" c17)
     (some "parse.param-name"),
   check "unnamed parameter in a C23 definition" (parse1 "int f(int) { return 0; }" c23).isSome,
   check "unnamed parameters in a C17 prototype" (parse1 "int f(int, char *);" c17).isSome,
   check "(void) and a lone typedef parameter in C17 definitions"
     (parse1 "int f(void) { return 0; } typedef void V; int g(V) { return 0; }" c17).isSome,
   checkEq "hex escape then a hex digit in a character constant"
     (Print.charLit { pfx := .wide, elems := #[.unit 0x1234, .unit 0x61] }) "L'\\x1234\\141'",
   check "character constant with a hex escape round-trips"
     (match parseText Dialect.default "t.c" "int c = L'\\x1234\\141';" with
      | (tu@{ decls := #[.decl (.mk _ _ #[.mk _ _ _ _ _ (some (.expr (.char _ c)))])], .. }, #[]) =>
        c.elems == #[.unit 0x1234, .unit 0x61] && (checkRoundTrip Dialect.default tu).isNone
      | _ => false),
   checkEq "a lone zero prints as 0" (Print.intLit { value := 0, base := .octal, unsigned := false, long := .none }) "0",
   -- As in GCC (#583): the declarator was read, so `T` is an object, and
   -- `T y;` is a genuine error.
   checkEq "failed block declaration still shadows a typedef"
     ((parseText Dialect.default "t.c" "typedef int T; void f(void) { int T = ; T y; }").2.map (·.id))
     #["parse.expected-expression", "parse.expected"],
   checkEq "failed file-scope declaration still shadows a typedef"
     ((parseText Dialect.default "t.c" "typedef int T; int T = ; T y;").2.map (·.id))
     #["parse.expected-expression", "parse.expected"],
   checkEq "rollback restores an earlier binding in an enclosing scope"
     ((parseText Dialect.default "t.c"
       "typedef int T; void f(void) { int T; { typedef int T; } T = 1; { typedef long T; int q = ; } T = 2; }").2.size) 1,
   checkEq "token stream without an end-of-file token"
     ((parse Dialect.default ((lex Dialect.default "t.c" "int a; int b;").1.pop)).1.decls.size) 2,
   checkEq "empty token stream" ((parse Dialect.default #[]).1.decls.size) 0,
   checkEq "generic selection needs an association" (parseErr "int x = _Generic(1);")
     (some "parse.expected"),
   checkEq "enum definition needs an enumerator" (parseErr "enum E { };") (some "parse.expected"),
   check "enum trailing comma" (parse1 "enum E { A, };").isSome,
   checkEq "static assertion message is a literal" (parseErr "_Static_assert(1, (\"m\"));")
     (some "parse.expected"),
   checkEq "mismatched attribute delimiters" (parseErr "[[v::a(([)])]] int x;" c23)
     (some "parse.expected"),
   check "nested attribute delimiters" (parse1 "[[v::a(([]){}), v::b]] int x;" c23).isSome,
   checkEq "missing semicolon keeps the next declaration"
     ((parseText Dialect.default "t.c" "int a\nint b = ;").2.map (·.id))
     #["parse.expected", "parse.expected-expression"],
   checkEq "missing semicolon in a block keeps the next declaration"
     ((parseText Dialect.default "t.c" "void f(void) { int a\nint b = ; }").2.map (·.id))
     #["parse.expected", "parse.expected-expression"],
   checkEq "too deep: nested calls"
     (parseErr ("int f(int); int x = " ++ String.join (List.replicate 1100 "f(") ++ "1" ++
       "".pushn ')' 1100 ++ ";")) (some "parse.too-deeply-nested"),
   checkEq "too deep: nested subscripts"
     (parseErr ("int a[1]; int x = " ++ String.join (List.replicate 1100 "a[") ++ "0" ++
       "".pushn ']' 1100 ++ ";")) (some "parse.too-deeply-nested"),
   checkEq "too deep: nested typeof"
     (parseErr (String.join (List.replicate 1100 "__typeof__(") ++ "int" ++ "".pushn ')' 1100 ++ " x;"))
     (some "parse.too-deeply-nested")]

/-- Parses cleanly and passes the parser-level round trip. -/
def roundTrips (s : String) (d : Dialect := Dialect.default) : Bool :=
  match parseText d "t.c" s with
  | (tu, #[]) => (checkRoundTrip d tu).isNone
  | _ => false

def rep (s : String) (n : Nat) : String := String.join (List.replicate n s)

/-- The number of diagnostics. -/
def diagCount (s : String) (d : Dialect := Dialect.default) : Nat := (parseText d "t.c" s).2.size

/-- The body of the last function definition. -/
def bodyOf (s : String) (d : Dialect := Dialect.default) : Option (Array BlockItem) :=
  match parse1 s d with
  | some (.func { body := .compound _ items, .. }) => some items
  | _ => none

/-- Tests for the findings of the second review of the parser. -/
def reviewTests : List TestCase :=
  [checkEq "too deep: designators in compound literals"
     (parseErr ("int a[1] = {" ++ rep "[sizeof(int[1]){" 1100 ++ "0" ++ rep "}] = 0" 1100 ++ "};"))
     (some "parse.too-deeply-nested"),
   check "designators in compound literals within the limit"
     (roundTrips ("int a[1] = {" ++ rep "[sizeof(int[1]){" 100 ++ "0" ++ rep "}] = 0" 100 ++ "};")),
   check "the definition's parameter scope, not a later declarator's"
     (match bodyOf "typedef int T; int (*f(int T))(int g(int q)) { (void)T; return 0; }" with
      | some #[.stmt (.expr _ _ (some (.cast _ _ (.ident _ "T")))), _] => true
      | _ => false),
   checkEq "recovery inside a member list does not declare the members"
     (diagCount "typedef int T; struct S { int broken\n int T; }; T ok;") 1,
   checkEq "recovery inside a nested member list"
     (diagCount "typedef int T; struct A { struct B { int broken\n int x; } b; int T; }; T ok;") 1,
   checkEq "recovery inside a member list in a block"
     (diagCount "typedef int T; void f(void) { struct S { int broken\n int T; } s; T ok; }") 1,
   checkEq "recovery inside parentheses does not declare the parameters"
     (diagCount "typedef int T; void f(int a int T); T ok;") 1,
   check "a pragma before a sub-statement does not take its place"
     (match bodyOf "void f(int a) {\n if (a)\n#pragma GCC diagnostic push\n a = 1;\n else a = 2;\n}" with
      | some #[.stmt (.if _ _ (.withPragma _ "GCC diagnostic push" (.expr ..)) (some _))] => true
      | _ => false),
   check "a pragma before a sub-statement round-trips"
     (roundTrips "void f(int a) {\n while (a)\n#pragma GCC unroll 4\n a--;\n L:\n#pragma GCC diagnostic pop\n a = 4;\n}"),
   check "a pragma GCC ignores, inside a declaration, is kept after it"
     (match parseText Dialect.default "t.c" "int\n#pragma foo\nx = 1 +\n#pragma bar\n2;\nint y;" with
      | ({ decls := #[.decl _, .pragma _ "foo", .pragma _ "bar", .decl _], .. }, #[]) => true
      | _ => false),
   check "a pragma GCC ignores, inside an if, round-trips"
     (roundTrips "void f(int a) {\n if (a)\n#pragma baz\n a = 1;\n else a = 2;\n}\nint\n#pragma foo\nx;"),
   checkEq "a positional pragma inside a declaration is an error, as in GCC"
     (parseErr "int\n#pragma GCC diagnostic push\nz;") (some "parse.expected"),
   check "attributes after a struct body keep their place"
     (roundTrips "void f(void) { typedef long E; { struct S { enum { E } a; } __attribute__((aligned(sizeof(E)))) x; } }"),
   check "leading and trailing struct attributes are kept apart"
     (match parse1 "struct __attribute__((packed)) S { char c; } __attribute__((aligned(4)));" with
      | some (.decl (.mk _ #[.type (.struct _ (.mk _ #[.mk _ _ "packed" _ _] _ _ #[.mk _ _ "aligned" _ _] _))] #[])) => true
      | _ => false),
   check "attributes before a later declarator keep their place"
     (roundTrips "void f(void) { typedef char E; { int a, __attribute__((aligned(sizeof(enum { E })))) b[sizeof(E)]; } }"),
   check "a long unary chain round-trips" (roundTrips ("int x = " ++ rep "!" 600 ++ "1;")),
   check "a long negation chain round-trips" (roundTrips ("int x = " ++ rep "-" 600 ++ "1;")),
   check "a long cast chain round-trips" (roundTrips ("int x = " ++ rep "(int)" 600 ++ "1;")),
   check "a long assignment chain round-trips"
     (roundTrips ("int a; void f(void) { " ++ rep "a = " 600 ++ "1; }")),
   check "a long conditional chain round-trips"
     (roundTrips ("int a; int x = " ++ rep "a ? 1 : " 600 ++ "2;")),
   checkEq "printing adds the needed parentheses (with the source's erased)"
     ((parse1 "int a, b, c; void f(void) { a = (b, c) * -(-a) - (b - c) + (a = b); }").map fun
        | .func fd => Print.stmt 0 (Erase.eStmt fd.body)
        | _ => "")
     (some "{\n  a = (b, c) * - -a - (b - c) + (a = b);\n}"),
   checkEq "too deep: nested binary chains"
     (parseErr ("int a; int x = " ++ rep "(" 3 ++ "a" ++ rep (rep " + a" 600 ++ ")") 3 ++ ";"))
     (some "parse.too-deeply-nested"),
   checkEq "too deep: nested postfix chains"
     (parseErr ("int a; int x = " ++ rep "(" 3 ++ "a" ++ rep (rep "[0]" 400 ++ ")") 3 ++ ";"))
     (some "parse.too-deeply-nested"),
   checkEq "too deep: nested comma chains"
     (parseErr ("int a; int x = " ++ rep "(" 3 ++ "a" ++ rep (rep ", a" 600 ++ ")") 3 ++ ";"))
     (some "parse.too-deeply-nested"),
   checkEq "too deep: nested declarator suffixes"
     (parseErr ("int " ++ rep "(" 3 ++ "x" ++ rep (rep "[1]" 400 ++ ")") 3 ++ ";"))
     (some "parse.too-deeply-nested"),
   check "nested chains within the limit"
     (roundTrips ("int a; int x = " ++ rep "(" 3 ++ "a" ++ rep (rep " + a" 200 ++ ")") 3 ++ ";")),
   check "an abstract function parameter after a GNU attribute"
     (match parse1 "void f(int (__attribute__((unused)) int));" with
      | some (.decl (.mk _ _ #[.mk _ _ (.mk #[] (.func _ _ (.prototype #[.mk _ _
          (.mk #[] (.func _ .abstract (.prototype #[_] false) _)) #[]] false) _)) _ _ _])) => true
      | _ => false),
   check "GNU attributes after a parameter's declarator belong to the parameter"
     (match parse1 "int f(int p __attribute__((unused)), int (*)(int) __attribute__((a, b)) __attribute__((c)));" with
      | some (.decl (.mk _ _ #[.mk _ _ (.mk #[] (.func _ _ (.prototype #[
          .mk _ _ (.mk #[] (.name _ "p" #[])) #[_],
          .mk _ _ (.mk #[] (.func _ (.paren _ #[] (.mk #[_] .abstract)) _ #[])) #[_, _, _]] false) _)) _ _ _])) => true
      | _ => false),
   check "GNU attributes after a parameter's declarator in a definition"
     (roundTrips "int g(int p __attribute__((unused)), int q[2] __attribute__((unused))) { return p; }"),
   check "an abstract function parameter after a C23 attribute"
     (parse1 "void f(int ([[maybe_unused]] int));" c23).isSome,
   check "a parenthesised declarator after a GNU attribute"
     (parse1 "void f(int (__attribute__((unused)) *p));").isSome,
   check "consecutive C23 attribute specifiers on a declarator"
     (match parse1 "int f [[maybe_unused]] [[deprecated]] (void);" c23 with
      | some (.decl (.mk _ _ #[.mk _ _ (.mk #[] (.func _ (.name _ "f" as) _ _)) _ _ _])) => as.size == 2
      | _ => false),
   check "consecutive C23 attribute specifiers after an array declarator"
     (parse1 "int a[2] [[gnu::unused]] [[maybe_unused]];" c23).isSome,
   check "an enum bit-field in C23"
     (parse1 "enum E : unsigned { A }; struct S { enum E : 1; int x; };" c23).isSome,
   check "a binary constant under __extension__ in C17"
     (parse1 "int x = __extension__ 0b101;" c17).isSome,
   check "\\e under __extension__ in C17" (parse1 "int c = __extension__ '\\e';" c17).isSome,
   checkEq "a binary constant in C17" (parseErr "int x = 0b101;" c17) (some "lex.binary-constant"),
   checkEq "\\e in C17" (parseErr "int c = '\\e';" c17) (some "lex.bad-escape"),
   check "\\( \\[ \\{ \\% under __extension__ in C17"
     (parse1 "const char *s = __extension__ \"\\(\\[\\{\\%\";" c17).isSome,
   checkEq "\\[ in C17" (parseErr "const char *s = \"\\[\";" c17) (some "lex.bad-escape"),
   check "a binary constant in a system header in C17"
     (parse1 "# 1 \"/usr/include/x.h\" 1 3\nint x = 0b101;" c17).isSome,
   checkEq "a binary expression is not an assignment operand"
     (parseErr "void f(int a, int b) { a + b = 1; }") (some "parse.assignment-operand"),
   checkEq "a conditional expression is not an assignment operand"
     (parseErr "void f(int a, int b) { a ? a : b = 1; }") (some "parse.assignment-operand"),
   checkEq "a cast expression is not an assignment operand"
     (parseErr "void f(int a) { (int)a = 1; }") (some "parse.assignment-operand"),
   check "parenthesised assignment operands"
     (roundTrips "void f(int a, int b) { (a + b) = 1; (a ? a : b) = 1; ((int)a) = 1; (a) = b; }"),
   check "an opaque attribute string argument stays one token"
     (roundTrips "[[vendor::x(L\"\\x1234\\141\")]] int x;" c23),
   checkEq "static needs an array size" (parseErr "void f(int a[static]);") (some "parse.expected"),
   checkEq "static needs an expression size" (parseErr "void f(int a[static *]);")
     (some "parse.expected"),
   checkEq "C23 attributes need a comma" (parseErr "[[deprecated maybe_unused]] int f(void);" c23)
     (some "parse.expected"),
   checkEq "GNU attributes need a comma" (parseErr "int x __attribute__((aligned(8) unused));")
     (some "parse.expected"),
   check "empty attribute entries" (parse1 "[[, deprecated,, maybe_unused,]] int f(void);" c23).isSome,
   check "__extension__ before a static assertion in a block"
     (parse1 "void f(void) { __extension__ _Static_assert(1, \"ok\"); }" c17).isSome,
   check "__extension__ before a static assertion in a member list"
     (parse1 "struct S { int a; __extension__ _Static_assert(1, \"ok\"); };" c17).isSome,
   check "an empty C23 attribute declaration" (roundTrips "[[]];" c23),
   check "an empty GNU attribute declaration" (roundTrips "__attribute__(());" c17),
   check "an empty attribute declaration in a for clause"
     (roundTrips "void f(void) { for ([[]];;) break; }" c23),
   -- Fuzzing (nightly, seed 15365632): the empty GNU specifier makes these
   -- declarations without specifiers; printed without it they re-parsed as
   -- expression statements.
   check "an empty GNU attribute specifier alone before block declarators"
     (roundTrips "void f(int x) { switch (x) { case 1: x++; __attribute__ ( ( ) ) fallthrough ; case 2: x++; } __attribute__(()) y = 1, z; }"),
   check "an empty GNU attribute specifier alone in a for clause"
     (roundTrips "void f(void) { for (__attribute__(()) i = 0; i < 2; i++) ; }"),
   check "an empty GNU attribute specifier with C23 attributes before block declarators"
     (roundTrips "void f(void) { __attribute__(()) [[maybe_unused]] x; [[maybe_unused]] __attribute__(()) [[deprecated]] y = 1; }" ⟨.c23, true⟩),
   check "an empty GNU attribute specifier alone gives a declaration"
     (match bodyOf "void f(void) { __attribute__(()) y; }" with
      | some #[.decl (.mk _ #[] #[_])] => true
      | _ => false)]

/-- The diagnostics' IDs. -/
def diagIds (s : String) (d : Dialect := Dialect.default) : Array String :=
  (parseText d "t.c" s).2.map (·.id)

/-- Recovery gives no follow-on errors (PLAN.md, *Diagnostics*: later
diagnostics are genuine; #583). The syntax errors are GCC 14's (which adds
errors of its own where it types the broken code, and for which `\q` is
only a warning), but in an `if` or `while` body after an error in its
condition, where GCC 14 reports no error in a declaration's initialiser. -/
def recoveryTests : List TestCase :=
  [checkEq "an error in a for declaration's initialiser"
     (diagIds "void f(void) { for (int i = ; i < 2; i++) {} }") #["parse.expected-expression"],
   checkEq "an error in a for condition"
     (diagIds "void f(void) { for (int i = 0; i < ; i++) {} }") #["parse.expected-expression"],
   checkEq "an error in a for's first expression"
     (diagIds "void f(void) { int i; for (i = ; i < 2; i++) {} }") #["parse.expected-expression"],
   checkEq "an error in a for's last declarator"
     (diagIds "void f(void) { for (int i = 0, ; i < 2; i++) {} }") #["parse.expected"],
   checkEq "a for's body is parsed after an error in its header"
     (diagIds "void f(void) { for (int i = ; i < 2; i++) { int x = ; } }")
     #["parse.expected-expression", "parse.expected-expression"],
   checkEq "a for declaration's name is declared after an error in its initialiser"
     (diagCount "typedef int T; void f(void) { for (int T = ; T < 2; T++) T++; }") 1,
   checkEq "and goes out of scope after the for"
     (diagCount "typedef int T; void f(void) { for (int T = 0; T < ; T++) T++; T x; }") 1,
   checkEq "an error in a for's first clause, then a missing ';' in its second"
     (diagIds "void f(void) { for (int i = ; i < 2 i++) {} }")
     #["parse.expected-expression", "parse.expected"],
   checkEq "a for's later clauses are read after an error in its first"
     (diagCount "typedef int T; int f(void) { for (int i = ; sizeof (enum { T }); ) { return T; } return 0; }") 1,
   checkEq "a for's later clause under __extension__ after an error in its first"
     (diagIds "void f(void) { for (int i = ; __extension__ 0b1; i++) {} }" c17)
     #["parse.expected-expression"],
   -- GCC 14 reports a GNU spelling in the tokens it skips, even after an
   -- `__extension__`.
   checkEq "a GNU spelling in skipped tokens is reported, as by GCC"
     (diagIds "void f(int a) { if (a b __extension__ 0b1) {} if (a b 0b1) {} }" c17)
     #["parse.expected", "lex.binary-constant", "parse.expected", "lex.binary-constant"],
   checkEq "recovery does not cross a bracket opened outside"
     (diagIds "int a[sizeof (int[1)]; int b;") #["parse.expected"],
   checkEq "a header that cannot be skipped ends the statement"
     (diagCount "void f(void) { for (int i = (1 + ; i < 2; i++) {} } int g;") 2,
   checkEq "an if's, a while's and a switch's body are parsed after an error in the header"
     (diagIds "void f(void) { if (1 + ) { int x; x = ; } while (1 + ) { int y; y = ; } switch (1 + ) { case 1: ; int z = ; } }")
     #["parse.expected-expression", "parse.expected-expression", "parse.expected-expression",
       "parse.expected-expression", "parse.expected-expression", "parse.expected-expression"],
   checkEq "an if header with a missing ')'"
     (diagIds "void f(int a) { if (a a) { int x = ; } }") #["parse.expected", "parse.expected-expression"],
   checkEq "a block declaration shadows a typedef after an error in its initialiser"
     (diagCount "typedef int T; void f(void) { int T = ; T = 1; T++; }") 1,
   checkEq "after an error in a later declarator's initialiser"
     (diagCount "typedef int T; void f(void) { int T = 1, U = ; T++; U++; }") 1,
   checkEq "a typedef with an initialiser still declares a typedef name"
     (diagCount "void f(void) { typedef int T, = ; T x; }") 1,
   checkEq "an error in an array declarator's bound still declares the name"
     (diagCount "typedef int T; void f(void) { int T[1 + ]; T[0]++; }") 1,
   checkEq "an error in an array declarator's bound at file scope"
     (diagCount "int a[1 + ], b = 1; int c = sizeof a;") 1,
   checkEq "an error in a parameter's array bound"
     (diagCount "void g(int n[1 + ]); int h;") 1,
   checkEq "an error in a sizeof's array bound"
     (diagCount "int a = sizeof (int[1 + ]); int b;") 1,
   checkEq "an expression statement"
     (diagCount "void f(int a) { a = ; a++; f(a + ); a++; a = a[1 + ]; a++; }") 3,
   checkEq "initialisers"
     (diagCount "int a[] = { 1, , 3 }; int b = 1 +, c = 2; struct S { int x; } s = { .x = }; int d;") 3,
   checkEq "a rejected number gives no parse error"
     (diagIds "void f(void) { int n = 08 + 09; switch (n) { case 08: break; } } int m = 1abc;")
     #["lex.bad-number", "lex.bad-number", "lex.bad-number", "lex.bad-suffix"],
   checkEq "a bad universal character name gives no parse error"
     (diagIds "int a\\u0001b = 1; int c = a\\u0001b, \\u0002;") #["lex.bad-ucn", "lex.bad-ucn", "lex.bad-ucn"],
   checkEq "a rejected character constant gives no parse error"
     (diagIds "int c = ''; int d = '\\q'; char *s = \"\\q\";")
     #["lex.empty-char", "lex.bad-escape", "lex.bad-escape"]]

def suites : List (String × List TestCase) :=
  [("lexer", lexerTests), ("parser", parserTests), ("review", reviewTests),
   ("recovery", recoveryTests)]

end LeanCFrontendTests.SyntaxTests
