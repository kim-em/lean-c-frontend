# Interface between the frontend and the compiler core

This document is `LeanCFrontend`'s side of the contract with the
downstream compiler core (`kim-em/lean-verified-c-compiler`). It states who
supplies each fact that crosses the interface. The elaborated AST itself is
documented in `docs/AST.md`, including its JSON encoding (section *JSON
encoding*).

## How the core consumes the frontend

- **As a Lean library.** The core depends on this repository through Lake,
  pinned by commit in its `lake-manifest.json`, and calls
  `LeanCFrontend.elaborate : Env → String → (file : String := "<input>") →
  Except (Array Diagnostic) Elaborated`, a pure function, or its IO
  wrapper `LeanCFrontend.elaborateIO` (*The Lean API* below). The program in
  the result has passed `Check.checkWellTyped`.
- **As JSON.** `lean-cfront --emit=json` writes the same `Program` in a
  documented, versioned encoding, for backends in other languages: see
  `docs/AST.md` (*JSON encoding*) and the JSON Schema
  `docs/ast.schema.json`. Decoding gives back the identical `Program`
  (`LeanCFrontend.Ast.JsonCodec.decode`, or `lean-cfront --decode-json
  FILE`). The core may use either route; they carry the same information.
  Integers beyond 2^53 - 1 in magnitude are decimal strings and floating
  bit patterns are hexadecimal strings, so a consumer whose JSON library
  reads numbers as doubles still gets every value exactly.
- **Without enumerated types.** `lean-cfront --emit=json --erase-enums`
  writes the program with every complete enumerated type replaced by its
  compatible integer type (`LeanCFrontend.Ast.Program.eraseEnums`, from
  the Lean API), for a core whose semantics of types has no enum table.
  The erased program is checked again before it is written (it is well
  typed: `Check.WellTyped.eraseEnums`), and has the same layout and
  static data; an incomplete enumerated type stays, and so does one with
  underlying type `bool`. The flag is accepted with `--emit=json`,
  `--emit=json-roundtrip`, `--emit=data` and `--run` only. With `--run`, undefined behaviour that
  only the identity of two enumerated types with the same compatible type
  shows (an incompatible call, say) is no longer reported (docs/AST.md,
  *Erasing enumerated types*).
- **The adapter** that turns the elaborated AST into the core's input
  language lives in the core's repository. Nothing in this repository's
  public types depends on the core.
- **Versioning.** Breaking changes to the public types or the JSON
  encoding are announced under *Notes for consumers* in `STATUS.md` before
  they land. The JSON encoding carries a format version (currently 1) and
  decoders refuse unknown versions; so does the JSON form of diagnostics.
  Every AST and typed source tree document also carries, after `version`,
  the producer's `capabilities` (docs/AST.md, *Versioning*), an array of
  strings that grows without a new version: a consumer checks the raw
  document for the one it needs before decoding, and treats a document
  without the member as older than all of them. The decoder accepts
  documents with and without it, and a decoded document is encoded again
  with only the capabilities it declared (`--decode-json --emit=json`). The first capability,
  `"sizeof-erased-vm"` (#386), says that every `sizeofType` and
  `alignofType` node whose operand had a size expression of a variably
  modified type name that the AST does not keep is marked (`erasedVM`,
  `"erasedVM": true`): in `int n = 0; (void)sizeof(((int (*)[++n])0) ==
  0); return 1/n;` and `(void)sizeof(int (*)[++n]);` the `++n`, whose
  evaluation C17 6.7.6.2p5 leaves unspecified and which neither GCC nor
  the AST evaluates, is gone, and the node says so (docs/AST.md,
  *Variably modified types*). A consumer that must not depend on that
  choice refuses a marked node, and a document without the capability. The
  second, `"used-externals"` (#335), says that the program's
  `usedExternals` member lists every external symbol the unit uses in the
  sense of C11 6.9p5 (C23 6.9.1p5 in the C23 dialects), including those
  whose references constant folding or an unevaluated operand removed from
  the AST (docs/AST.md, *Used external identifiers*), which a link check
  needs.
  The environment, diagnostics, manifest and record formats have no
  expressions and are unchanged.
- **Frontend capabilities.** The options and behaviours that a consumer
  may test for before relying on them are listed by `lean-cfront
  --capabilities`, one per line (`LeanCFrontend.frontendCapabilities`).
  They are properties of the frontend, not of a program, so unlike the
  document capabilities above they are not written into any document: a
  document says what holds of its program, whatever the options were. The
  first, `empty-ident-list-as-void` (#430), is the option
  `--empty-params-as-void` (*Empty parameter lists* below), which since
  #460 only refuses programs (the calls with arguments of a function
  defined with `()`), and no longer gives the definition a prototype. The
  second, `warning-options` (#473), is the options `-Werror=NAME`,
  `-Wno-error=NAME`, `-WNAME` and `-Wno-NAME` with the warning names
  `lean-cfront --warning-names` lists (*Warning options* below).

## The Lean API

`import LeanCFrontend` (modules `LeanCFrontend.Env` and `LeanCFrontend.Elaborate`):

```lean
structure Elaborated where
  program : Ast.Program            -- accepted by Check.checkWellTyped
  diagnostics : Array Diagnostic   -- the warnings and their notes, in order

def elaborate (env : Env) (source : String) (file : String := "<input>") :
    Except (Array Diagnostic) Elaborated

def elaborateIO (env : Env) (source : String) (file : String := "<input>") :
    IO (Except (Array Diagnostic) Elaborated × Env)

def elaborateBytes (env : Env) (source : ByteArray) (file : String := "<input>") :
    Except (Array Diagnostic) Elaborated
def elaborateBytesIO (env : Env) (source : ByteArray) (file : String := "<input>") :
    IO (Except (Array Diagnostic) Elaborated × Env)

def elaborateOpts (opts : Options) (source : String) : Except (Array Diagnostic) Ast.Program
def Env.ofOptions (opts : Options) : Env

def Env.probe (opts : Options := {}) : IO (Except Diagnostic Env)
def ExternalCpp.CheckedEnv.toEnv (checked : ExternalCpp.CheckedEnv) (opts : Options) :
    IO (Except Diagnostic Env)

def Env.forTarget (t : Target) (systemIncludeDirs : Array String)
    (includeDirs : Array String := #[]) : Env
def Env.x86_64LinuxGlibc (systemIncludeDirs : Array String) (includeDirs : Array String := #[]) : Env
def Env.aarch64LinuxGlibc (systemIncludeDirs : Array String) (includeDirs : Array String := #[]) : Env
def Env.addFile (env : Env) (path : String) (contents : ByteArray) : Env
def Env.addTextFile (env : Env) (path text : String) : Env
def Env.toJson : Env → Except String Json    def Env.ofJson : Json → Except String Env
def Env.render : Env → Except String String  def Env.parse : String → Except String Env
```

`elaborate env source file` runs the built-in preprocessor, the lexer, the
parser, the elaborator and the checker on the text `source`, as the main
file named `file`. It returns the checked program with its warnings, or,
if there is any error, every diagnostic (errors, warnings and notes, in
order). A program that the checker refuses (a bug in the elaborator) is
the error `internal.check`. It is pure: it reads no file and no clock.
With `noWarnings`, the warnings (and their notes) are left out of the
result whether elaboration succeeds or fails, a failure of the
preprocessor included.

`elaborateOpts opts source` is the `Options`-based form: `elaborate` in the
environment `Env.ofOptions opts` (the options' target, dialect, profile,
macros, `-include` files, `-I` directories as user directories,
`-fpermissive`, `-w`, `-fcommon`, `--empty-params-as-void` and output limit; no system directories and no files,
so only the frontend's own headers can be included), giving the program
alone. Options that select the external preprocessor (`cpp := .external`)
give the single error `cpp.external-unavailable`, since running a host
compiler needs IO; `elaborateIO` on `Env.probe opts` is the IO form.

**The environment.** An `Env` holds everything besides the source text that
determines the result:

| field | meaning |
|---|---|
| `target` | the `Target` record (`x86_64-linux`, `aarch64-linux` or `x86_64-linux-ldbl64`) |
| `dialect` | the `Dialect` (`-std=`) |
| `profile` | the elaboration profile (*Elaboration profiles* below) |
| `macros` | the user's `-D` and `-U`, in order |
| `preIncludes` | the `-include` files, in order |
| `searchDirs` | the `#include` search list, in order; each directory a path and whether it is a system directory |
| `frontendIncludeDir` | the directory under which the frontend's own headers (`docs/PREPROCESSING.md`, *The frontend's headers*) are found |
| `files` | the other files: a map from path to `FileEntry` (the contents, an optional canonical name and `__TIMESTAMP__`, and `readable`: a file with `readable := false` exists, so `__has_include` finds it, but cannot be read, so `#include` does not) |
| `date`, `time` | `__DATE__` and `__TIME__`, quotes included (default `"Jan  1 1970"` and `"00:00:00"`) |
| `permissive`, `noWarnings` | `-fpermissive` and `-w` |
| `fcommon` | `-fcommon` (default false, GCC's `-fno-common`): external tentative definitions are common symbols (*Tentative definitions* below) |
| `emptyParamsAsVoid` | `--empty-params-as-void` (default false): a call with arguments of a function whose definition has an empty identifier list is refused; the definition's type is unchanged (*Empty parameter lists* below) |
| `maxPreprocessedBytes` | the largest preprocessed text (`cpp.output-limit`) |
| `builtins` | the embedder's builtins (*Embedder builtins* below) |
| `elementwiseBuiltins` | `--elementwise-builtins`: Clang's elementwise minimum and maximum builtins are accepted, and `__has_builtin` is 1 for them (docs/AST.md, *Builtins*) |
| `minimalMath` | `--minimal-math`: the minimal `<math.h>` in place of the frontend's, with `isnan` and `signbit` alone, on functions that read the bits, with no pragma and no builtin, in a header directory of its own; `__LEAN_C_FRONTEND_MINIMAL_MATH__` is predefined (docs/PREPROCESSING.md, *The frontend's headers*) |

The predefined macros follow from the target, the dialect and the profile
(`Env.predefined`: the standard macros, then `predefinedMacros`), as for
`lean-cfront`. `Env.predefines` gives the whole set that the built-in
preprocessor has defined at the main file's first line, before any
`-include` file, `-D` and `-U` applied, as directives (*The predefined macros* under *Embedding C in
Lean*). The search list is used as given (`#include "..."` searches
the including file's directory first, `#include_next` continues after the
directory where the current file was found; a file found in a system
directory is a system header). The preprocessor looks a file up by the
path it forms: the directory, `/` and the name as written (or the name
alone, for an absolute name, a `-include` file and a file in the
including file's directory). It finds the frontend's own headers in
memory under `frontendIncludeDir`, and every other file in `files`;
nothing else exists. The directory `frontendIncludeDir` is exclusive
(#243): a path in it names a bundled header by its name (with `.` and
empty components dropped and `..` taken back, so `dir/./stddef.h` is the
bundled `stddef.h`, with `dir/stddef.h` as its canonical name) or nothing,
and `elaborateIO` and `elaborateBytesIO` never look for it on the disk,
nor for a path that reaches that directory by another spelling (a
relative search directory, a symbolic link): before a file is read from
the disk, the real path of the path, or of its nearest ancestor that
exists, must be outside the directory's real path (`Env.onDiskIO`). So a
file placed in that directory on the disk (`site-length.h`, or a `host/`
of an older layout) is never found. The frontend's headers wrap the compiler's and the C
library's (`#include_next`), so the compiler's own header directory (with
`stddef.h`, `stdarg.h`, `float.h`, `limits.h`, `stdatomic.h`) belongs on
the list.

**Embedder builtins.** An embedder declares its own builtins in
`Env.builtins` (and `Options.builtins`), each an `Ast.BuiltinDecl`: a
`name`, its parameters and its result, and whether it is `variadic`. A parameter is `typed t` (the
argument is converted to `t` as by assignment), `scalar` (any scalar
argument, unconverted) or `common`; the result is `typed t` or `common`.
The arguments of the `common` parameters are converted to their common
type: their usual arithmetic conversions (C11 6.3.1.8) when they are all
arithmetic, and otherwise their composite pointer type, as for the second
and third operands of `?:` (6.5.15p6): a null pointer constant such as
`(void *)0` takes the type of the other pointers (when every argument
is one, those of pointer type form the type; at least one pointer is
needed). A `common` result has that type; a `long double` (or `long
double _Complex`) result or argument is `unsupported.long-double`, except a `long double`
one on a target whose `long double` values are supported (every target:
`x86_64-linux`, x87 extended, `aarch64-linux`, binary128, and the 64-bit
`long double` target `x86_64-linux-ldbl64`). The
types `t` are `Ast.BuiltinType`s: `void`, the integer (GCC's types of a
width, `IntKind.bits`, among them), real floating and
complex types, and pointers to them whose pointees have C qualifiers only
(`Ast.BuiltinQuals`: `const`, `volatile`, `restrict`; no alignment). For
example, a
select builtin `__builtin_sel(c, a, b)`, whose value is that of `c ? a :
b` but which evaluates all three operands, is `{ name := "__builtin_sel",
params := #[.scalar, .common, .common], result := .common }`. A call
`name(args)` of a declared name is a `builtin .embedder args name` node
(`docs/AST.md`, *Builtins*), whatever else the name denotes (a
declaration of the name in scope does not hide an embedder's builtin, as
one hides GCC's builtins, #477), and the
program records the declarations (`Program.builtins`); the checker checks
the call against the declaration. A `variadic` builtin takes any number
of further arguments after its parameters, each given the default
argument promotions (C11 6.5.2.2p6, as for the `...` of a prototype: a
`float` is passed as a `double`, a `char` as an `int`): an annotation
`__builtin_note(fmt, ...)` is `{ name := "__builtin_note", params :=
#[.typed (.pointer (.int .char) { const := true })], result := .typed
.void, variadic := true }`. Wrong arguments are `expr.builtin-args`
(`expr.type` for a `scalar` one that is not, `expr.void-argument` for a
further argument of type `void`). The interpreter does not run
them (`embedder-builtin`), and `--emit=c` prints them as calls, so a
compiler for the output needs to know them too.

**Building an environment without a host compiler.** `Env.x86_64LinuxGlibc
dirs` (and `Env.aarch64LinuxGlibc`, `Env.forTarget`) gives the search list
`includeDirs` (user directories), then `frontendIncludeDir`
(`<cfrontend-include>`, a name no file on the disk has), then `dirs`
(system directories), with empty `files`. For example, with GCC 13 and
glibc on Debian: `Env.x86_64LinuxGlibc #["/usr/lib/gcc/x86_64-linux-gnu/13/include",
"/usr/local/include", "/usr/include/x86_64-linux-gnu", "/usr/include"]`.
The files are then added (`addFile`, `addTextFile`, or `files` directly),
or read from the disk by `elaborateIO`.

**From the host.** `Env.probe opts` probes the host compiler of `opts`
exactly as `lean-cfront` does (`ExternalCpp.probeChecked`; a failure is its
diagnostic, `cpp.probe` or `cpp.target`) and gives the environment that
`lean-cfront` itself uses for those options (`CheckedEnv.toEnv`): the
search list of the external command line (`-I` directories, `CPATH`,
`C_INCLUDE_PATH`, the frontend's header directory and the host compiler's
directories, with GCC's rules for missing and repeated directories), the
target, dialect, profile, macros and `-include` files of `opts`, and the
current `__DATE__` and `__TIME__` (or those of `SOURCE_DATE_EPOCH`). Its
`files` are empty. `CheckedEnv.toEnv` refuses options with another target,
host compiler or dialect than the probe's (`cpp.target`, `cpp.compiler`,
`cpp.dialect`).

**Reading the disk.** `elaborateIO env source file` is `elaborate`, except
that a file the environment lacks is read from the disk (relative names
from the working directory) when the preprocessor first asks for it. It
returns the result and the environment with every file it read added
(including files that `__has_include` found, the main file when the
preprocessor asked for its canonical name or `__TIMESTAMP__` (its disk
contents are recorded with them, but the text read is `source`), and the
canonical names and `__TIMESTAMP__` that the preprocessor asked for; a file
that exists but cannot be read is recorded with `readable := false`), so `elaborate` on
that environment, with the same text and file name, gives the same result.
`lean-cfront` preprocesses in the same way.

**JSON.** `Env.toJson` (and `Env.render`) writes an environment as one JSON
object, and `Env.ofJson` (and `Env.parse`) reads it back, so a result can
be reproduced elsewhere: `{"format":"cfrontend/env","version":1,
"target":S,"dialect":S,"reject":[S...],"macros":[{"define":S}|{"undef":S}...],
"preIncludes":[S...],"searchDirs":[{"path":S,"system":B}...],
"frontendIncludeDir":S,"date":S,"time":S,"permissive":B,"noWarnings":B,
"maxPreprocessedBytes":N,"files":[{"path":S,("text":S|"hex":S|"readable":false),
"realPath":S?,"timestamp":S?}...],"builtins":[{"name":S,"params":[P...],"result":R,"variadic":true?}...],
"elementwiseBuiltins":B,"minimalMath":B,"fcommon":true?,"emptyParamsAsVoid":true?}`,
where a builtin's parameter `P` is `"scalar"`, `"common"` or `{"type":S}`,
and its result `R` `"common"` or `{"type":S}`, `S` the type's C spelling
(`const char * const *`: qualifiers and a base type, then `*`s each
followed by the qualifiers of the pointer it forms; GCC's integer type of
a width that no C type has, `IntKind.bits`, is spelled as GCC names it,
`<unnamed-signed:40>` or `<unnamed-unsigned:5>`, and one of a width no
bit-field type has is not encoded, #487). Every member is
required except the optional `realPath` and `timestamp` of a file,
a builtin's `variadic` (absent, false; written only when true),
`elementwiseBuiltins` and `minimalMath` (absent, false; they are always written),
`fcommon` and `emptyParamsAsVoid` (absent, false; each written only when
true, so that the documents without `-fcommon` and `--empty-params-as-void`
are unchanged) and
`builtins` (absent, none; it is always written); unknown members (of the
environment, of a search directory and of a file), an unknown target,
dialect or feature class, and another `version` are refused. A file that
cannot be read has `"readable":false` and no contents. The target is
given by name, so only the built-in targets can be written and read back:
`toJson` and `render` fail for an environment whose target is not a
built-in target in every fact (`Target.sameFacts`), even if it has a
built-in target's name, rather than write a name that reads back as a
different target. A file's contents are a string when they are UTF-8 and
lower-case hexadecimal otherwise; files are in the order of their paths,
so equal environments give equal text.

**Purity.** The built-in preprocessor runs in `EST IO.Error ω`
(`InternalCpp.PPM`) and reads files through a `Host ω` record of
actions. For `elaborate` the actions only look up `Env.files` and the
preprocessor is run with `runEST`, so `elaborate` is an ordinary function;
for `elaborateIO` and `lean-cfront`, `ω` is `IO.RealWorld` and the actions
read the disk.

**Staged elaboration** (milestone 18; PLAN.md, *Staged elaboration*;
`docs/AST.md`, *The typed source tree*). Each entry point above is typing,
then lowering and the checker, on the same input bytes:

```lean
structure Typed where
  program : TypedSource.Program    -- the typed source tree
  diagnostics : Array Diagnostic   -- the warnings and their notes, in order

def typeSource (env : Env) (source : String) (file : String := "<input>") :
    Except (Array Diagnostic) Typed
def typeSourceBytes (env : Env) (source : ByteArray) (file : String := "<input>") :
    Except (Array Diagnostic) Typed
def typeSourceIO (env : Env) (source : String) (file : String := "<input>") :
    IO (Except (Array Diagnostic) Typed × Env)
def typeSourceBytesIO (env : Env) (source : ByteArray) (file : String := "<input>") :
    IO (Except (Array Diagnostic) Typed × Env)
def typeSourceBytesWith (host : InternalCpp.Host IO.RealWorld) (env : Env) (source : ByteArray)
    (file : String := "<input>") (digests : IO (String → Option String) := pure fun _ => none) :
    IO (Except (Array Diagnostic) Typed)
def typePreprocessed (opts : Options) (name text : String) (prov? : Option InternalCpp.Provenance)
    (cppDiags : Array Diagnostic := #[]) (known : String → Option String := fun _ => none) :
    Except (Array Diagnostic) Typed

structure TypedSource.LowerError where
  msg : String
  loc : Option SrcPos
def TypedSource.lower : TypedSource.Program → Except TypedSource.LowerError Ast.Program

def finishTyped (r : Except (Array Diagnostic) Typed) : Except (Array Diagnostic) Elaborated
```

`typeSource` returns the typed source tree with the warnings, or every
diagnostic when there is an error, and for the IO forms the same
recorded environment as the corresponding `elaborate` form. `finishTyped`
is the rest: an error from typing is returned as it is; otherwise
`lower`, whose failure is the internal diagnostic `internal.lower` (a
frontend bug) after the warnings, then `Check.checkWellTyped`, whose
failure is `internal.check` as before; on success the program, with
typing's warnings. Lowering reports no diagnostic of its own. Typing
gives each declaration its provenance and scope (`Ast.DeclLoc.provenance`,
`scopeStart`, `scopeEnd`) as it declares it, from the tokens and the
preprocessor's record (`Elab.DeclSource`, `Frontend.declSource`; docs/AST.md,
*The typed source tree*), and `lower` copies declaration locations as
they are: so the program the theorems below speak of is the program an
entry point returns. By
definition (`elaborate_eq`, `elaborateBytes_eq`, `elaborateIO_eq`,
`elaborateBytesIO_eq`, `elaborateBytesWith_eq`, `elaboratePreprocessed_eq`)
each `elaborate` form is `finishTyped` of its `typeSource` form, and the
theorems `elaborate_lower`, `elaborateBytes_lower`,
`elaboratePreprocessed_lower` and `elaborateOpts_lower` state the
consequence a proof uses:

```lean
theorem elaborate_lower {env : Env} {source : String} {file : String} {e : Elaborated}
    (h : elaborate env source file = .ok e) :
    ∃ t, typeSource env source file = .ok t ∧ TypedSource.lower t.program = .ok e.program ∧
      e.diagnostics = t.diagnostics
```

(and so for the others, with `typeSourceBytes` and `typePreprocessed`;
`elaborateOpts_lower` has no diagnostics, which `elaborateOpts` drops).
`finishTyped_error`, `finishTyped_lowerError`, `finishTyped_checkError`
(the checker's failure, `internal.check` after the warnings,
`checkErrorDiagnostic`) and `finishTyped_checked` give `finishTyped` on
each outcome, and `finishTyped_ok` the converse used above.

What an IO form returns depends on what it reads from the disk, through
opaque IO primitives, so no theorem can say that it equals a pure
function of its arguments. Its theorem is about a *run* instead: the
action applied to a state of the world `w` (`IO α` is a function from the
state, `EST IO.Error IO.RealWorld α`), ending in `w'`. For a successful
run, the run of the typing form from the same state ends in the same
state, with the same recorded environment, with a tree `t` whose lowering
is the program, with typing's warnings; and the conclusion says what that
run did. `TypedRun host env source file digests w w' t`: the
preprocessor's run (`InternalCpp.runCore` through `host`, with the
environment's configuration, macros and `-include` files, on `source`)
from `w` succeeded with a result `r`, the digests' action then gave
`known`, ending in `w'`, and `t` is `typePreprocessed env.toOptions
(displayName file) r.1.text r.1.provenance r.1.diagnostics known`, the
pure typing of that run's output (which gives the declarations their
scopes and provenance from the tokens it lexes, and `known`:
`declSource`, so `TypedRun` needs no other argument). `RecordedRun` adds, for the recording
forms, the record they made, the run of `typeSourceBytesWith` through the
disk host recording into it (`InternalCpp.ioHost`, as a `TypedRun`), the
record read at the end, and the returned environment, `env` with the
recorded files added:

```lean
theorem elaborateBytesIO_lower {env env' : Env} {source : ByteArray} {file : String}
    {w w' : ST.Internal.Void IO.RealWorld} {e : Elaborated}
    (h : elaborateBytesIO env source file w = .ok (.ok e, env') w') :
    ∃ t, typeSourceBytesIO env source file w = .ok (.ok t, env') w' ∧
      TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics ∧
      RecordedRun env source file w w' t env'
```

(`elaborateIO_lower` is the same with `typeSourceIO`, and
`elaborateBytesWith_lower` with `typeSourceBytesWith` and a `TypedRun`,
without the environment; `typeSourceBytesWith_run` and
`typeSourceBytesIO_run` give the runs of the typing forms alone). That
`t` is also `typeSourceBytes` on the returned environment, with the same
bytes and file name (the recording forms' contract above), is not proved:
it depends on what the disk gave. It is tested: the unit tests of the IO
forms (`tests/LeanCFrontendTests/Api.lean`) compare the typed source trees
(their exact encodings, parentheses, spans and typedef names included)
and the warnings of `typeSourceIO` and `typeSourceBytesIO` with those of
the pure forms on the returned environment, and the programs of
`elaborateIO` and `elaborateBytesIO` with those of `elaborate` and
`elaborateBytes`; and `Pinned.checkRun` compares, on every run in a
pinned environment, the elaboration with that of `elaborateBytes` on the
recorded environment (`sameElaborated`, by their encodings).
`lean-cfront --emit=typed-json` prints the tree (`TypedSource.JsonCodec`,
`docs/typed-source.schema.json`). In it the lowering of an atomic compound
assignment names the operands it shares with the assignment as written
(`{"kind":"compoundOperand","operand":"lhs"}` or `"rhs"`, `docs/AST.md`,
*The typed source tree*), which a consumer resolves to the `lhs` or `rhs`
of the innermost `atomicCompound` whose `value` it is in (#660).

**The pinned environments** (*Embedding C in Lean* below). A pinned run's
result is what `elaborateBytesWith` gave through the run's host, in the
manifest's environment, on the run's bytes and file name
(`Pinned.runFrom_result`), so it is the lowering of the tree of that run
of `typeSourceBytesWith`, a `TypedRun` (`Pinned.runFrom_lower`).
`Pinned.checked_lower` states it for `include_c` (`Pinned.checked`: `run`,
then `checkRun`), with the pinned host, and `Pinned.runInline_checkRun_lower`
for `inline_c` (`Pinned.runInline`, then `Pinned.checkRun`), with the
inline unit's host: for the program returned, `lower t.program = .ok
e.program`. `Pinned.checkRun_lower` states the replay check besides:
`elaborateBytes` on the recorded environment gives an elaboration `e'`
with `sameElaborated e' e`, the lowering of `typeSourceBytes`'s tree
there. That relates `e'` to `e` only by the comparison, which is not
proved to be equality: `Pinned.sameProgram` compares the programs' JSON
encodings, and that equal encodings are equal programs (the decoder
inverts the encoder) is tested, not proved; its fallbacks and the
diagnostics are compared with `BEq` instances that are not proved lawful.

A proof can unfold `lower`: every constant it depends on, in the kernel's
terms, has a definition (no `partial def` or `opaque` of this
repository), which the test module `tests/LeanCFrontendTests/LowerTotal.lean`
checks when it is compiled, by walking the constants that `lower` reaches
through definitions and recursors' rules. That is about the kernel's
definitions, not the code that runs, where the compiler replaces some of
them (core's unsafe implementations, `@[csimp]` lemmas). The only `opaque`
constants reached are three primitives of core, listed there:
`String.Internal.append` (string concatenation), `String.hash` and
`System.Platform.getNumBits`. The last two are reached through the hash
maps and sets `lower` uses (whose bucket index is a `USize`): the memo of
array chains of `layoutWith` (`TypeMemo.ChainMemo`, at the layout of any
array of fixed length in a static initialiser), the bytes of the
bit-fields of a static initialiser (`FlatState.bitBytes`, a `Std.HashMap`
by offset, in `flattenInto`), the range temporaries of an automatic
initialiser (`initSteps`) and the address-taken objects of a function
body (`ToAst.lean`), and the maps of `Link.fixAtomics` when `earlyAtomics`
is set. So passing the check means a proof can unfold `lower` and reason
about these maps through their lemmas, which hold whatever the hash and
the word size are; it does not mean the kernel can evaluate `lower` on a
concrete program: `decide` or `rfl` gets stuck at the first lookup or
insertion into such a map (and at any concatenation of strings, as in a
`LowerError`'s message), which most programs reach, `earlyAtomics` or
not.

**Lower-level entry points.** `LeanCFrontend.elaborateFile` (a probed
`ExternalCpp.CheckedEnv`, options and a file name; it runs either
preprocessor, as `--cpp=` selects, and not the checker), which is
`LeanCFrontend.typeFile` (preprocessing, parsing and typing, giving the
diagnostics and the typed source tree) then `LeanCFrontend.finishFile`
(lowering, `internal.lower` on failure), by `elaborateFile_eq`.
`lean-cfront --run` (and `--emit=json` and `--emit=json-roundtrip`) on
several files elaborates each with it; on one file
`lean-cfront` runs the same phases itself, to time them, and annotates
the declarations' provenance only for the JSON outputs, so
`elaborateFile`'s theorems do not speak of that path, whose lowering
`Elab.lowerOrReport_lower` states. The theorem `finishFile_lower` states
that a program `finishFile` gives is `lower` of the tree, with typing's
diagnostics, unless lowering failed, and `elaborateFile_lower` the same of
a run of `elaborateFile`, with the run of `typeFile` from the same state,
adding that a lowering failure leaves an error among the diagnostics
(typing's, or `internal.lower`); so for a result without an error,
`elaborateFile_lower_ok` gives `lower t = .ok p`. `Elab.elaborate` and
`Elab.elaborateFull` (on a parsed translation unit, typing then
`Elab.lowerOrReport`) have the same statements, for every `Elab.DeclSource`
the caller passes (the tokens and provenance typing gives the declarations
from), in `Elab.elaborate_lower`,
`Elab.elaborateFull_lower` and `Elab.lowerOrReport_lower`, and their
error-free forms `Elab.elaborate_lower_ok`, `Elab.elaborateFull_lower_ok`
and `Elab.lowerOrReport_ok`. Also `LeanCFrontend.parseFile`, `LeanCFrontend.preprocessFile`, and
`InternalCpp.runPure` (the built-in preprocessor alone on an `Env`).

**Bytes.** Files are bytes, and the built-in preprocessor reads them as
bytes. `elaborateBytes env bytes file` is `elaborate` on a `ByteArray`
source (`elaborate` is `elaborateBytes` on the text's UTF-8 bytes), and
`elaborateBytesIO` is its recording form, as `elaborateIO` is for
`elaborate`: `elaborateBytes` on the environment it returns, with the same
bytes, gives the same result. So a source with a byte that is not UTF-8 in
a comment hashes and elaborates the same way on both. An embedder whose
main file need not be UTF-8 (C11 5.2.1 leaves the source character set to
the implementation, and older code has Latin-1 comments) passes its bytes
to `elaborateBytesIO` rather than decoding them for `elaborateIO`: the main
file's bytes are then read exactly as an included header's are. A byte
that is not UTF-8 where it reaches the preprocessed text (or in an
evaluated `#if` operand or a header name) is the error
`unsupported.non-utf8`, in the main file and in headers alike, so a string
literal with a raw Latin-1 byte is refused rather than given a different
value (GCC keeps the byte; docs/PREPROCESSING.md, *Source bytes*). `elaborateBytesWith
host env bytes file` runs the same with the preprocessor reading through
another `InternalCpp.Host` (the pinned environments' host, below).

## Embedding C in Lean

Milestone 16 (PLAN.md, *Outputs*). Two parts: pinned environments, in
`LeanCFrontend` (`LeanCFrontend/Pinned.lean`, `import LeanCFrontend`), and `include_c`
with the freeze, in the separate library `LeanCFrontendEmbed`, which imports
`Lean` (`LeanCFrontend` does not).

**Manifests.** A pinned environment is an `Env` built from a manifest
(`Pinned.Manifest`), a JSON file checked in with the C sources:

```json
{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"gnu17",
 "reject":["vla"], "macros":[{"define":"NDEBUG"}],
 "roots":[{"name":"src","package":"src","search":false},
          {"name":"inc","package":"include"},
          {"name":"lean","system":true,"toolchain":"include"},
          {"name":"frontend"},
          {"name":"usr","system":true}],
 "source":"src",
 "date":"\"Jan  1 1970\"","time":"\"00:00:00\"","timestamp":"\"Thu Jan  1 00:00:00 1970\""}
```

It gives the target, the dialect, the profile (`reject`) and the macros
(`-D`/`-U`), as `Env` has them; fixed `__DATE__`, `__TIME__` and
`__TIMESTAMP__` (the last for every file; each optional, defaulting to
`Env`'s and to the unknown timestamp); the primary files' root,
`source`; and the roots, in manifest order. A root has a `name` (a path
component), is a user root or a system root (`system`, default false), is
on the `#include` search list or not (`search`, default true; the search
list is the roots that are, in manifest order) and is bound one of four
ways: `frontend`, the frontend's own headers, served from memory, a system
root that every manifest has once, where the search list gives it (it
wraps the compiler's headers, which come after it); `toolchain`, a
directory of the Lean toolchain in use (its sysroot, `include` for
`lean/lean.h`); `package`, a directory relative to the manifest's own,
part of the checkout; and otherwise a directory of the machine, from the
local binding. The manifest names the roots and their roles, never a disk
path, so another checkout elsewhere, or another user's machine with the
same toolchain, gives the same environment. Other members and versions
are refused. The local binding of a manifest `M.json` is in its binding
files, each `{"format":"cfrontend/roots","version":1,"roots":{"usr":"/usr/include"}}`,
never checked in and never compared:

- the file `M.local.json` next to the manifest (a relative directory in it
  is relative to the current directory);
- when the manifest has machine roots, a roots file
  `cfrontend-roots.local.json` in the manifest's directory or a directory
  above it, up to the Lake workspace's root and no further: for a manifest
  under `W/.lake/packages/P`, the workspace's root `W`, and otherwise the
  manifest's own package's directory, the nearest one with a
  `lakefile.lean` or `lakefile.toml` (the manifest's directory if there is
  none). The search starts from the manifest's real directory, with
  symbolic links resolved, and so does the test for `.lake/packages`. A
  relative directory in a roots file is relative to the file's own
  directory; roots that the manifest does not have are ignored; the file
  `M.local.json` of a manifest named `cfrontend-roots.json` is read once,
  as its local binding;
- then the machine's roots file, which the environment variable
  `CFRONTEND_ROOTS` names, if set and not empty (a relative directory in it
  is relative to its directory; a file it names that does not exist is an
  error). It is the only source of machine-wide bindings: no directory
  above the workspace and no home directory is searched. (Lake's sandbox
  does not pass it on.)

So the root package of a Lake workspace binds the machine roots of its
dependencies' manifests, in `.lake/packages`, with a roots file in its own
directory, and writes nothing into their checkouts. (A dependency required
by a path outside the workspace's directory has its own package as its
scope: it is bound by its own `M.local.json` or roots file, or by
`CFRONTEND_ROOTS`.) A binding file is read only if it is a regular file
(after symbolic links) of at most 1 MiB, in UTF-8. The directory of a
machine root is the real path of the nearest binding file's directory, in
the order above; every directory that a binding file gives it must
resolve (one that does not is an error naming the file and the directory),
and all must have the same real path, or the binding is ambiguous, an
error naming both files; a machine root that no binding file binds is an
error naming the files looked at. Every root's directory is used through
its real path, for lookups as for canonical identities. The binding is not
part of the manifest or of the record, so the record and its digest do not
depend on which file binds a root or where the directory is, only on the
files read through it; in the lakefile pattern below, `check` loads the
binding too, so a binding that changes, disappears or becomes ambiguous
is seen by Lake's next build. The optional member `"elementwiseBuiltins":true` (default false;
written only when true, so a manifest without it keeps its canonical form
and digest) sets `Env.elementwiseBuiltins`: Clang's
`__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}` on `float`
and `double` (docs/AST.md, *Builtins*), which `lean.h` uses when
`__has_builtin` reports them, are accepted and `__has_builtin` is 1 for
them, in both preprocessors. It is part of the manifest, so of its digest
in the record, and turning it on or off changes the record. So is the
optional member `"minimalMath":true` (default false; written only when
true), which sets `Env.minimalMath`: the root `frontend` then serves the
minimal `<math.h>`, `isnan` and `signbit` alone, on functions that read
the bits, with no pragma and no builtin, and glibc's definitions of the
other macros (docs/PREPROCESSING.md, *The frontend's headers*), whose
SHA-256 a record's read of `frontend/math.h` has (`lean-cfront-embed
headers --minimal-math --out DIR` writes the root's files). It also
predefines `__LEAN_C_FRONTEND_MINIMAL_MATH__` (1), so the manifest's
predefined-macro set, and the record's digest of it, change with it. The
optional member `"fcommon":true` (default false; written only when true)
sets `Env.fcommon`, so `-fcommon` (*Tentative definitions* below): part of
the manifest and its digest, so of the record, but not of the predefined
macros (GCC defines none for it). The optional member
`"emptyParamsAsVoid":true` (the same) sets `Env.emptyParamsAsVoid`, so
`--empty-params-as-void` (*Empty parameter lists* below), with the same
effect on the digest and the record, and none on the predefined macros.

**Logical paths.** Elaboration in a pinned environment sees logical paths
only: a root's name, `/`, and a path in the root (`inc/a.h`). The
environment's search list is the roots' names, the primary file `f.c` is
`src/f.c`, and a quoted include searches the including file's directory,
so every path the preprocessor forms is logical; these are the names in
source locations, `__FILE__`, `__BASE_FILE__` and the canonical names that
`#pragma once` compares. The pinned host (`Pinned.host`) maps a logical
path to the disk through the binding (`Pinned.resolve`): an absolute name,
a path whose first component is no root, a path that leaves every root
through `..` (lexically: `src/../include/a.h` from `project/src` is in the
root of `project/include`), a frontend path that leaves the root
`frontend`, and a file whose real path is in no root (through a symbolic
link) are the error `pinned.path`, for a query that only asks whether the
file exists as for one that reads it. Frontend paths are normalized
(`<./stddef.h>` is the frontend's `stddef.h`). The primary file is checked
before it is opened: it must be a relative path that stays in the source
root, and a regular file whose real path is in some root. Only regular
files are files (by their metadata): a directory, a FIFO or a device is
never opened. The
external preprocessor is never used. A `#line` directive's file name is
source text, kept as written.

**The record.** `Pinned.run` elaborates a primary file and records
(`Pinned.Record`) what the preprocessor observed of the disk, each
observation once, in the order first made (the primary file's read
first): every lookup, whether a regular file is at a path a query looked
at (misses included); every read, with the SHA-256 of the file's raw
bytes (or that it could not be read); and the canonical identity of every
file found or read, the logical path of its real path in the first root,
in manifest order, that contains it (roots may overlap; two paths to one
file get one identity). A file's bytes are read only when the
preprocessor reads it: one that a query only finds (`__has_include`) is
in `Run.env` as an existence marker (`readable` false, no contents).
Every query of every route (`#include`, `#include_next`, `#import`,
`#embed`, `__has_include`, `__has_include_next`, `__has_embed`, `#pragma
GCC dependency`, existence-only ones included) reaches the disk only
through these observations (the preprocessor's `Host`), and the record
also keeps each effective query once, with its parameters and its answer
(`InternalCpp.FileQuery`, which the preprocessor reports through
`Host.onQuery`): a search for a header name (the operation, the name,
quoted or angled, the including file's directory, the search list entry
it starts from, and the path found or none), and the availability of a
resource for `__has_embed` or `#embed` (its `limit` and whether every
parameter is supported, and the answer). So `__has_embed("d.bin"
limit(0))` and `limit(1)` are two records, with answers 2 and 1. The
frontend's own headers are hashed like any file. The record also has the manifest's SHA-256 (of its canonical
form, `Manifest.toJson`), the primary file, the SHA-256 of the
predefined-macro set (`predefines`, below; #279), and the SHA-256 of the
feature-query table (`queries`, below; #330). Its JSON form,
`{"format":"cfrontend/record","version":1,"manifest":H,"main":P,"predefines":H,"queries":H,"events":[E...]}`,
has one event per line: `{"lookup":P,"found":B}`, `{"read":P,"sha256":H}`
or `{"read":P,"readable":false}`, `{"identity":P,"canonical":P}`, and the
queries `{"query":OP,"name":N,"quoted":B,"dir":D,"start":K,"found":P|null}`
(`dir` omitted when the including file's directory is not searched) and
`{"query":OP,"path":P,"limit":K,"supported":B,"answer":K|null}` (`limit`
omitted when there is none; `answer` null when `#embed` cannot read the
resource), with `OP` the directive or operator (`#include`,
`__has_embed`).
`Run.env` is the environment with every file read or found added under
its logical path, and `elaborateBytes` on it, with `Run.source` and
`Run.file`, gives `Run.result`.

**The frontend root on the disk** (#248). The root `frontend` has no
directory: its files are the frontend's headers, served from memory
(`Pinned.frontendHeaders`: each name in the root and its bytes, which
`Headers.headers` gives as text). So that a C compiler compiles exactly
the header bytes that the pinned environment elaborated, and not its own,

    lake exe lean-cfront-embed headers [--minimal-math] --out DIR

writes them (for a manifest with `"minimalMath":true`, with
`--minimal-math`: its root serves the minimal `<math.h>`,
`Pinned.frontendHeadersFor true`) into `DIR`, which must not exist or be empty (so it then holds
them alone), and prints one line per file, `SHA-256  NAME`, as `sha256sum`
does (`Pinned.writeFrontendHeaders` from Lean). The files are written and
flushed in a private sibling directory, which one rename then publishes as
`DIR`; the rename fails if another writer has filled `DIR` meanwhile, so
`DIR` is never seen partly written and of two concurrent commands only
one succeeds. The digests printed are those of the files read back from
`DIR`. A record's read of
`frontend/N` has the SHA-256 of the file `DIR/N'`, with `N'` the
normalized `N` (`frontend/./stddef.h` is `stddef.h`), so a consumer checks
each against the record, and runs the compiler with `-nostdinc` and the
manifest's search list in order, `DIR` in the place of `frontend` (as
`-isystem`), each other root's directory for the others (`-I` for a user
root, `-isystem` for a system root; a compiler searches every `-I` before
every `-isystem`, so this keeps the manifest's order when its user roots
come before its system roots, as in the example above), with the
environment variables `CPATH` and `C_INCLUDE_PATH` (and
`CPLUS_INCLUDE_PATH`, `OBJC_INCLUDE_PATH`) unset: `-nostdinc` drops the
compiler's default directories but not those, which GCC and Clang add to
the search list (`CPATH` before the `-isystem` directories), so they would
search directories the record does not have, and could shadow the
frontend's headers:

    env -u CPATH -u C_INCLUDE_PATH -u CPLUS_INCLUDE_PATH -u OBJC_INCLUDE_PATH \
      clang -nostdinc -isystem DIR -isystem "$SYSROOT/include/clang" -c src/f.c

The compiler's headers are then in the trusted base only through the
roots that the manifest names, whose files the record hashes too. The
pinned environment resolves a path in the root `frontend` lexically
(`frontend/sub/../stddef.h` is `stddef.h`, whether or not a directory
`sub` exists), while a compiler resolves the same spelling in `DIR` on the
disk, where `DIR` holds the headers alone, flat, and no directory: so a
spelling that passes through a directory (`<sub/../stddef.h>`) is found
by the frontend and not by the compiler, which then fails to compile the
unit. That is the one difference, and it fails closed: since `DIR` holds
nothing else, every spelling the compiler does resolve in `DIR` names the
bundled header the frontend read, with the record's digest. Write such
includes without `..` through a directory. `tests/embed/run.sh`
compiles a unit that includes `<stddef.h>`, `<stdarg.h>`, `<float.h>` and
`<limits.h>` with the Clang of the Lean toolchain this way, against the
root `clang` (`"toolchain":"include/clang"`), and checks that Clang's
dependency list is the set of files the record read.

**The predefined macros** (#279). The macros that every unit of a manifest
elaborates under, at the first line of its main file, are

    lake exe lean-cfront-embed predefines M.json

(`Pinned.Manifest.predefines` from Lean, `Env.predefines` for any `Env`),
as directives, each ended by a line break:

- first one `#define` line per macro, sorted by name (by the name's
  lookup key, in byte order), written as the frontend defines it: the
  name, a function-like macro's parameters (`(a, b)`, `...` for
  `__VA_ARGS__`), and the replacement list as spelled, one space where
  white space separated two tokens, nothing after the name when it is
  empty. A name is written with its ASCII letters, digits, `_` and `$` as
  themselves and every other character as a universal character name
  (`-DA\u00C0B=7` gives `#define A\u00c0B 7`; a name with one that is
  not valid in an identifier, such as `\u000A`, is an error, as in GCC 14);
- then one `#undef` line, sorted, for each macro name that the C standard
  reserves for the implementation (C11 6.10.8, C23 6.10.10: `__STDC__`,
  `__STDC_VERSION__`, `__STDC_UTF_16__`, `__STDC_EMBED_FOUND__`,
  `__STDC_NO_VLA__`, ...; `InternalCpp.standardMacroNames`) or that a `-U`
  option of the manifest names, and that the set does not define. A C
  compiler may keep those defined even under `-undef` (Clang keeps
  `__STDC__`, `__STDC_HOSTED__`, `__STDC_VERSION__`, `__STDC_UTF_16__`,
  `__STDC_UTF_32__` and the `#embed` macros in every dialect, and
  `__FLT_EVAL_METHOD__`, which its `-dM` does not list), so a consumer
  that starts a compiler from the set must remove them; these lines do.

The set is read from the built-in preprocessor's own macro table after it
has defined everything it defines before the main file (on an empty main
file), so it is the set it uses: the standard macros, the target's and the
frontend's (`predefinedMacros`), the C23 `#embed` result macros where the
dialect has `#embed` (C23 and the GNU dialects), the manifest's `-D` and
`-U` options applied in order (a `-D` of a predefined macro replaces it, a
`-U` removes it, a later `-D` of the same name defines it again), and
`__building_module(X)` (0). It is the set before any `-include` file:
`Env.predefines` does not read `Env.preIncludes`, whose files may define
more (a manifest has none). It follows from the manifest's target,
dialect, `reject` list and `macros`, and from the frontend's version, not
from the roots or the files. Not in it: the dynamic macros and operators,
which have no definition (`__FILE__`, `__LINE__`, `__COUNTER__`,
`__DATE__`, `__TIME__`, `__TIMESTAMP__`, `__INCLUDE_LEVEL__`,
`__BASE_FILE__`, `__FILE_NAME__`, `_Pragma`, `__has_include`,
`__has_include_next`, `__has_embed`, `__has_attribute`,
`__has_c_attribute`, `__has_cpp_attribute`, `__has_builtin`,
`__has_feature`, `__has_extension`; a manifest's fixed `date`, `time` and
`timestamp` give the first ones' values; the answers of `__has_builtin`
and `__has_extension` follow the target, the `reject` list (`libc-builtin`,
`alloca`, `atomics`) and `elementwiseBuiltins`, which are in the manifest and so in
its digest). The command reads the manifest
only; it binds no roots.

The text is checked to read back as the same set: the frontend's
preprocessor, with no predefined macros and no options, reads it as a main
file in the manifest's dialect and must end with the same macros, each
with the same parameters and replacement list, spellings and white space
included. A set that does not is refused, naming the macros, and no text
or digest is given: in a dialect with trigraphs (`c99`, `c11`, `c17`), a
`-D` whose text has one (`-DTRI="??="`, which a `-D` keeps and a header
would read as `"#"`); a replacement list ending in `\`, which would splice
the next line; a name that is not UTF-8. So is a manifest whose `-D` the
preprocessor refuses (`BAD(x=3`, `cpp.macro-params`), which no unit of it
elaborates. A unit of a manifest whose set cannot be written is refused
(`pinned.predefines`; the preprocessor's own errors when it has some), and
`update` writes no record for it.

The record keeps the SHA-256 of that text (`Record.predefines`, the
member `predefines`), so a frontend whose set differs for the manifest (a
new version, which changes `__LEAN_C_FRONTEND_MINOR__`, or a changed
predefined macro) is a drift (`pinned.drift`, "the predefined macros
differ"), as a changed header is; `replay` and `check` report it. `check`'s
line hashes the digest of each manifest's set computed now (`check --text`
prints the text it hashes, with a line `predefines H`), so the lakefile
pattern's trace changes with the set. A record written before #279 has no
`predefines`: it is still read, in version 1, and compared without it,
and the next `update` adds it (a reader older than #279 refuses a record
with the member, as an unknown member).

**The feature queries** (#330). The answers that the built-in
preprocessor gives from itself, `__has_builtin`, `__has_attribute`,
`__has_c_attribute`, `__has_feature` and `__has_extension`, are not
macros, so not in the set; they follow from the manifest's target, its
`reject` list (`libc-builtin`, `alloca`, `atomics`) and `elementwiseBuiltins`, and
from the frontend's version. Their table (`Env.featureQueries`: one line
per name whose answer is not 0, `__has_builtin(B) 1`,
`__has_attribute(A) 1`, `__has_c_attribute(A) 202311`, then
`__has_extension(c_atomic)` with its answer, also when 0) has its SHA-256
in the record (`Record.queries`, the member `queries`), so a frontend that
answers otherwise for the manifest is a drift (`pinned.drift`, "the
answers of the feature queries ... differ"); `check`'s line hashes the digest
computed now (`check --text` prints a line `queries H`). A record written
before #330 has no `queries`: it is read, and compared as made with the
table of then (`Env.legacyFeatureQueriesDigest`, the same but
`__has_extension(c_atomic)` 1 whatever the profile), so a record of a
manifest that rejects atomics is a drift then, even when the manifest
removes GCC's atomics macros with `-U` and so has the predefined-macro
set of then, and the next `update` writes the member; a record of any
other manifest is accepted as it is.

A consumer that compiles a unit with a C compiler compares the set with
the compiler's own (`clang -dM -E` at its flags: Clang at `-O2` defines
`__OPTIMIZE__`, which the frontend does not, so a unit that tests it would
be compiled down another `#if` branch than the one elaborated), or starts
the compiler from exactly this set: `-undef`, which drops the compiler's
target and optimisation macros, and the set as an `-include` file, whose
`#undef` lines remove the macros that `-undef` keeps and the set lacks,

    lake exe lean-cfront-embed predefines M.json > predefines.h
    clang -O2 -fPIC -std=gnu17 -nostdinc -undef -include predefines.h \
      -Wno-builtin-macro-redefined -isystem DIR ... -c src/f.c

Clang warns there (`-Wbuiltin-macro-redefined`) that the set redefines or
undefines the standard macros it keeps under `-undef`,
`__FLT_EVAL_METHOD__` and `__building_module`; the set's definitions are
the ones that hold. A consumer that writes its own header from the set
must keep the `#undef` lines, and must `#undef` any other macro its
compiler keeps under `-undef` that the set lacks. `tests/embed/run.sh`
checks with the Clang of the Lean toolchain that `clang -dM -E` so gives
exactly the set's `#define` lines (Clang writes a space after the name of
an empty macro), in `gnu17`, in `c99` and with `-U__STDC__`, and compiles
the unit of the previous paragraph so.

**Provenance.** Each declaration of an object or function records its
provenance (`DeclLoc.provenance`, docs/AST.md, *Declaration provenance*,
#194): the SHA-256 of the file read at its identifier's expansion site,
which is the record's hash of that file, and whether that site is in a
system header by its include context (a file found through a system root,
a sibling of one, or the rest of a file after `#pragma GCC
system_header`), so a consumer can tell which declarations came from
which pinned header. The literal of `include_c` keeps it exactly.

**The expected record** of the primary file `f.c` of manifest `M.json` is
`M.records/f.c.json`, checked in. Only the update command writes it:

    lake exe lean-cfront-embed update M.json f.c [g.c ...]

`Pinned.checked` elaborates against it: an error, in this order, for a
path refused (`pinned.path`), no expected record (`pinned.record-missing`,
naming the update command), and an actual record that differs from it
(`pinned.drift`, naming the first file or lookup that differs: a file
whose bytes differ, line endings included; a lookup that now finds a
file, such as a file added earlier in the search list or a missing
resource that has appeared; a canonical identity that differs, such as a
symbolic link retargeted to a byte-identical copy; or the manifest);
then the program's own diagnostics; then a check that `elaborateBytes` on
the returned environment gives the same program and diagnostics
(`pinned.equivalence`, a bug if it fails). Host headers are not vendored:
on a host whose headers differ, re-elaboration fails naming the file.

**`include_c`.** `import LeanCFrontendEmbed`; then

```lean
noncomputable def prog : LeanCFrontend.Embed.Included := include_c "f.c" using "c/M.json"
```

elaborates the primary file `f.c` (in the source root) with the manifest
`c/M.json` (relative to the directory of the Lean file), the toolchain
roots bound under the running Lean's sysroot (the directory above its
executable's, not the `lean` on the `PATH` or `LEAN_SYSROOT`), with
`Pinned.checked`, and gives a literal of type `Embed.Included`: `elaborated
: Elaborated` (the checked program and its warnings), `record :
Pinned.Record` and `manifestPath : String`, the manifest's locator (#247):
its real path relative to the real path of the root of the Lean file's
Lake package (the nearest directory, from the file's, with a
`lakefile.lean` or `lakefile.toml`), `/`-separated, with no `.` or `..`
(`c/M.json`, however `using` spells it). So from the constant alone a
consumer (a Lake facet that compiles the unit, say) finds the manifest in
the module's package, checks it against `record.manifest`, finds the
expected record (`Pinned.recordPath`, `c/M.records/f.c.json`) and the
package roots, and checks every hash. A manifest outside the Lean file's
package, and a Lean file in no Lake package, are errors of `include_c`,
since their location would depend on the checkout; so is a manifest named
through a symbolic link to it (`using "c/alias.json"`), since its package
roots and expected records are found from the path that names it, and
the locator would name another file (a symbolic link among the
directories above it is fine: the system resolves it alike for all). The
fourth field, `manifest : Pinned.Manifest` (#463), is the manifest
itself, frozen as the record is (its target as the constant of its name,
`Embed.targetConsts`): `include_c` checks that its digest is
`record.manifest` and that it passes `Manifest.validate`
(`Embed.frozenManifest`), so a consumer uses it (lvcc's
`SystemFiles.intake u.manifest u.record u.elaborated.program`) without the
file and without hashing it again. The kernel computes the digest as
well (`Json.renderTo` and `Sha256.digest` are structural): `example :
u.manifest.digest = u.record.manifest := by decide +kernel` takes about
0.6 s per 64-byte block of the manifest's canonical JSON (3 s for one of
300 bytes). `Manifest.validate` does not reduce in the kernel (it uses
`String.contains`, `String.splitOn` and subarrays); the elaboration-time
check stands for it. The freeze of a target by its name is right only for
a manifest read from a file, so it is a scoped instance
(`Embed.ManifestFreeze`), used for `Included` alone. The manifest's arrays
are balanced trees, as a program's are; like a large program, a manifest
of more than about 2000 options needs `noncomputable def` (or a larger
`maxRecDepth`) for the compiler. The fifth field, `source : ByteArray`, is the primary file's bytes exactly as
elaborated (#220), whose SHA-256 is the record's first read, frozen as a
byte array literal (for `inline_c`, the unit's bytes): a consumer that compiles the unit itself takes them
from the constant. Its errors are the
diagnostics above. The literal is the
freeze of the value (`LeanCFrontendEmbed/Freeze.lean`, `Embed.freezeLit`): a
`let` for each distinct type, in the order the freeze first meets it, each
built from earlier ones, around the value's literal, which refers to its
types through them; the rest is built constructor by constructor
(`derive_freeze`, or a derived `ToExpr` for the types without types
inside), and arrays as `Array.mk` of a balanced tree of `List.append`s of
list literals of at most 32 elements (which the kernel reduces in linear
time). The types are told apart as the JSON encoder's type table tells
them apart, exactly (typedef names and alignment included) and in time
linear in the size of shared types, so a type exponentially larger as a
tree than in memory (a chain of typedefs of function pointer types) is
written once per distinct type. Evaluating the literal gives back an
equal value (with equal types shared); it has no disk path in it, so the
same input and record give a byte-identical literal, in two runs, at two
thread counts, and in two checkouts at different paths
(`tests/embed/run.sh`). Consumers compile and prove that literal; they
never re-elaborate. The equivalence check of `Pinned.checked` compares
the programs by their JSON encodings (`Pinned.sameProgram`), exact and
linear in shared types too. Measured on `#include <lean/lean.h>` (with
the host's glibc headers: 1534 functions, 341 observations and queries;
v4.38.0-rc1): the literal is 8.1 MB as text; as a `noncomputable def`
the module builds in 10 s (4.2 s of them the pinned run, which hashes
every file it reads, 2.7 s the equivalence check's second elaboration)
with a 7.2 MB `.olean`; as a computable `def` the compiler needs `set_option
maxRecDepth 100000 in` and the module takes 33 s, with a 101 MB `.olean`.
A toolchain update changes `lean.h`, which the next build
reports as a drift until the record is updated.

**Proofs by reduction.** The kernel reduces the literal, so `decide
+kernel` decides properties of it without `native_decide` (and so without
the axiom `Lean.ofReduceBool`), and the checker runs in the kernel too
(#253), which gives `WellTyped` (`Check.wellTyped_of_isOk`, in
`LeanCFrontend.Check.Soundness`):

```lean
example : prog.elaborated.program.functions.size = 3 := by decide +kernel
theorem ok : LeanCFrontend.Check.WellTyped .x86_64_linux prog.elaborated.program :=
  LeanCFrontend.Check.wellTyped_of_isOk (by decide +kernel)
```

`set_option maxHeartbeats N in` bounds the kernel's work. Equality (`=`
and `==`) of types and of the declarations' parts reduces; `==` of
expressions, statements and static initialisers (and so of whole
functions and programs) is a derived `partial` function, which does not;
the structural equalities `same` of `LeanCFrontend.Check.Same` (#273) do,
with `same_sound : same a b = true → a = b`.

A large program can be proved in parts instead
(`LeanCFrontend.Check.Parts`, #269): `Check.checkProgramFacts t p` checks
everything but the objects and functions, `Check.checkGlobalsFrom t p i n`
and `Check.checkFunctionsFrom t p i n` the objects and functions `i` to
`i + n - 1` (and `checkSharedGlobalsFrom`, `checkSharedFunctionsFrom` the
other names of the symbols), and `Check.wellTyped_of_parts` assembles
`WellTyped` from them, a chunk at a time (`functionsFrom_step`, ending
with `functionsFrom_done` once `i` reaches the size). Each part is a
`decide +kernel` of its own, so the parts can go in separate
declarations or modules, which Lean checks in parallel:

```lean
open LeanCFrontend.Check

-- For a frozen program `P` of at most 64 objects and 128 functions:
theorem facts : checkProgramFacts .x86_64_linux P = true := by decide +kernel
theorem g0 : checkGlobalsFrom .x86_64_linux P 0 64 = true := by decide +kernel
theorem f0 : checkFunctionsFrom .x86_64_linux P 0 64 = true := by decide +kernel
theorem f1 : checkFunctionsFrom .x86_64_linux P 64 64 = true := by decide +kernel
theorem wt : WellTyped .x86_64_linux P :=
  wellTyped_of_parts facts
    (globalsFrom_step g0 (globalsFrom_done (by decide +kernel)))
    (functionsFrom_step f0 (functionsFrom_step f1 (functionsFrom_done (by decide +kernel))))
    (sharedGlobalsFrom_done (by decide +kernel)) (sharedFunctionsFrom_done (by decide +kernel))
```

(`tests/LeanCFrontendTests/Kernel.lean` compiles this example, for a
program of 6 functions.)

Each part builds the program's symbol table again in the kernel, which
costs about a third of a second for a program the size of the one below
(the compiled code builds it once for each chunk; a unit on a header
program, below, takes the header's tables frozen instead). `tests/perf/kernel-wt.sh`
measures both entries on a unit that includes `<lean/lean.h>` (1534
functions, 650 of them with bodies, 236 string literals) and defines
FNV-1a, each run alone under a 32 GB cap (x86_64, a shared 192-core host;
the wall time varies with the load, the user time less). The rows marked
"before #424" were measured with the ones after them, one run after the
other on the same host, and are the ones to compare them with (#410 had
brought one `decide +kernel` from 53 s to 35 s, measured the same way):

| entry | wall | user | peak RSS |
|---|---|---|---|
| one `decide +kernel` (`wellTyped_of_isOk`), before #269 | 149 s | 138 s | 23.6 GB |
| one `decide +kernel` (`wellTyped_of_isOk`), before #424 | 34 s | 32 s | 5.0 GB |
| one `decide +kernel` (`wellTyped_of_isOk`) | 26 s | 25 s | 3.4 GB |
| in parts of 64 functions (`wellTyped_of_parts`): the largest part, before #424 | 6.2 s | 5.4 s | 1.4 GB |
| in parts of 64 functions: the largest part | 4.9 s | 4.2 s | 1.2 GB |
| in parts of 64 functions: the sum of the 26 modules, before #424 | 87 s | | |
| in parts of 64 functions: the sum of the 26 modules | 72 s | | |

Each time includes starting Lean and loading the frozen unit, which the
script elaborates beforehand (a part of 64 functions without bodies takes
about 1.5 s). The time of one `decide +kernel` grows about
linearly with the functions' bodies (about 1.5 ms a statement or expression
node), and its memory with the time: the kernel keeps every reduction it
caches until the declaration is checked, which is what the parts bound.

Units that include the same header can share the proof of the header's
parts (`LeanCFrontend.Check.Extends`, #273). `p ≤ q` (`Check.Extends p q`)
says that `q` extends `p`: the same type tables (composites, enums and
embedder builtins), `p`'s objects, functions, string literals and other
names of symbols as prefixes of `q`'s, and nothing that `q` adds is
thread-local or an undefined weak symbol. The judgements are monotone
under it: `FunctionWT.extend : FunctionWT t p f → p ≤ q → FunctionWT t q
f`, and `GlobalWT.extend`, which needs `Check.ConstsExtend p q` too (no
added object is a `const` one with an initialiser, which an address
constant of `p`'s could read). `Check.checkExtends p q` and
`Check.checkConstsExtend p q` decide the two by reduction
(`extends_of_check`, `constsExtend_of_check`). The parts follow
(`globalsFrom_extend` and so on): a consumer proves the parts of a
*header program* `H` (a unit that only includes the header) once, and
for each unit `U`:

```lean
open LeanCFrontend.Check

-- Once, for the header program `H` (here of at most 64 objects and 64
-- functions):
theorem hg : GlobalsFrom .x86_64_linux H 0 :=
  globalsFrom_step (n := 64) (by decide +kernel) (globalsFrom_done (by decide +kernel))
theorem hf : FunctionsFrom .x86_64_linux H 0 :=
  functionsFrom_step (n := 64) (by decide +kernel) (functionsFrom_done (by decide +kernel))
theorem hsg : SharedGlobalsFrom .x86_64_linux H 0 := sharedGlobalsFrom_done (by decide +kernel)
theorem hsf : SharedFunctionsFrom .x86_64_linux H 0 := sharedFunctionsFrom_done (by decide +kernel)

-- For each unit `U`: its parts after the end of `H`'s lists (`i` is
-- `H.globals.size` and so on), here at most 64 more functions.
theorem wtU : WellTyped .x86_64_linux U :=
  wellTyped_of_extends (extends_of_check (by decide +kernel))
    (constsExtend_of_check (by decide +kernel)) (by decide +kernel) hg hf hsg hsf
    (globalsFrom_done (by decide +kernel))
    (functionsFrom_step (n := 64) (by decide +kernel) (functionsFrom_done (by decide +kernel)))
    (sharedGlobalsFrom_done (by decide +kernel)) (sharedFunctionsFrom_done (by decide +kernel))
```

(`tests/LeanCFrontendTests/KernelExtends.lean` does this for two units,
and has units that do not extend the header program.) What `checkExtends
H U` asks is of the two elaborated programs:
* the type tables are equal: the same composites, enums and embedder
  builtins, in the same order, their recorded positions (`defRange`)
  included. They are equal, not extended, because the judgements rely
  on facts about every composite and enum, some negative (an incomplete
  type, a type with no `const` member), which an added or completed one
  could change;
* `H`'s lists of objects, functions, string literals and other names of
  symbols are prefixes of `U`'s: each of `H`'s declarations is in `U`
  unchanged, at the same index, with its recorded positions (`loc`,
  `declLocs`, and the positions within its type and body) and its
  declaration list (`declLocs`, one entry per declaration);
* nothing `U` adds to those lists is thread-local or an undefined weak
  symbol (and, for `GlobalWT.extend`, `checkConstsExtend`: no `const`
  object with an initialiser).

A unit gets there when the header's declarations are elaborated alike in
both and nothing in the unit changes them. One way, which the tests and
the measurements below use:
* `U` includes the header before any declaration of its own (an object
  or function declared before it would come before the header's in the
  program's lists). What else precedes the `#include`, and the name of
  `U`'s file, do not matter (#402): a position's `offset` counts bytes of
  its own file's text (docs/AST.md, *Source positions*), so the header's
  positions are the same in every unit that preprocesses it alike.
  Comments, blank lines, a `#define`, or the `#include` of a header that
  the header includes first (whose later `#include` the guard then skips)
  leave them as they are (a macro the header uses may of course change
  it). `tests/LeanCFrontendTests/KernelExtends.lean` checks units of other
  names with such text before the header, and `<lean/lean.h>` from
  `fnv.c` and `h.c` against `hdr.c`.
* After the header, `U` adds no struct, union or enum and completes none
  (a redeclaration such as `struct pair;` of a complete one changes
  nothing), and does not redeclare what the header declares: a
  definition replaces the declaration in the program's lists, and a
  second declaration such as `int ext(int);` adds an entry to its
  `declLocs`.

The kernel decides `checkExtends` in time linear in the program (it
compares every declaration of `H` with `U`'s, and arrays through their
lists, a string of 6400 code units in 0.26 s): on the unit above that
includes `<lean/lean.h>` (as `fnv.c`, against `H` as `hdr.c`), alone
under a 32 GB cap (user time and peak RSS of each `lean` run),
`checkExtends` takes 12.5 s and 2.5 GB, `checkConstsExtend` 0.7 s, the
unit's `checkProgramFacts` 2.9 s and 1.2 GB, and its one chunk of
functions 1.5 s and 1.0 GB: about 18 s for the unit, once `H`'s parts
are proved, against the 94 s (wall) of the 26 modules of all its parts.
Freezing the unit on the header program (*Units on a header program*,
below) leaves about 1 s, and no `checkExtends`.
A false property and one that does not reduce give the same error (the
kernel's "application type mismatch", or `decide`'s "failed to reduce"),
so evaluate it (`#eval`) first. `tests/LeanCFrontendTests/Kernel.lean`
and `tests/embed/run.sh` have examples.

**Units on a header program** (#409). Freezing each unit whole leaves
the kernel to compare it with the header program (`checkExtends` above,
which walks both). Instead, a unit can be frozen as the header program
`H`, a constant of its own, extended by its own declarations, its *tail*:
`H.extend T` (`Ast.Program.extend`; `Ast.Tail` has the eight lists a
unit adds to: objects, functions, string literals, typedefs, file-scope
`asm`s, pragmas and the other names of objects and functions; and the
unit's used external identifiers, `usedExternals`, which replace the
header program's, being a sorted set rather than a list the unit adds
to). Then
`H ≤ H.extend T` holds by construction (`Check.extends_extend`, given
that no tail object is thread-local or weak and no tail function weak),
and the facts of the unit split into `H`'s, proved once, and the tail's,
decided over the tail alone:

```lean
import LeanCFrontendEmbed
import LeanCFrontend.Check.Header
open LeanCFrontend LeanCFrontend.Check

-- Once: the header program (a primary file that only includes the
-- header). `hdr : Embed.Included` and `hdr.summary : HeaderSummary`,
-- both noncomputable.
c_header hdr := include_c "hdr.c" using "../c/m.json"

theorem hdr_ok : HeaderOK .x86_64_linux hdr.elaborated.program hdr.summary :=
  headerOK_of_parts (by decide +kernel) (by decide +kernel)
    (globalsFrom_done (by decide +kernel))
    (functionsFrom_step (n := 64) (by decide +kernel) (functionsFrom_done (by decide +kernel)))
    (sharedGlobalsFrom_done (by decide +kernel)) (sharedFunctionsFrom_done (by decide +kernel))

-- Each unit: its value is `TailIncluded.toIncluded hdr.elaborated.program x`,
-- whose program is `hdr.elaborated.program.extend x.tail`.
noncomputable def fnv : Embed.Included := include_c "fnv.c" using "../c/m.json" extending hdr

theorem fnv_wt : WellTyped .x86_64_linux fnv.elaborated.program :=
  wellTyped_extend hdr_ok (by decide +kernel) (by decide +kernel)
    (tailGlobalsFrom_done (by decide +kernel))
    (tailFunctionsFrom_step (n := 64) (by decide +kernel) (tailFunctionsFrom_done (by decide +kernel)))
    (tailSharedGlobalsFrom_done (by decide +kernel)) (tailSharedFunctionsFrom_done (by decide +kernel))
```

The pieces (`LeanCFrontend.Check.Header`, imported by `LeanCFrontend`;
the commands in `LeanCFrontendEmbed.Header`):
* `c_header hdr := include_c "f" using "m"` freezes the header program as
  `include_c` does, as the constant `hdr`, and its summary as
  `hdr.summary` (`HeaderSummary.of`: search trees, `HTree Unit`, of the
  names of `H`'s objects, functions and string literals, of its entries'
  names and of its other names; and `H`'s two symbol tables, `HTree
  Check.Sym`, of a summary of each symbol's declaration, #421), and
  records the program for `extending` in the environment (so in the
  module's `.olean`).
* `include_c "f" using "m" extending hdr` elaborates the unit, splits it
  into `hdr`'s program and a tail by compiled code (`Check.tailOf?`:
  equal target and type tables, `hdr`'s lists as prefixes of the
  unit's, each declaration compared by `same`), checks that `H.extend
  tail` is the elaborated unit (`Pinned.sameProgram`), and freezes only
  the tail. A unit that is not the header program extended is frozen
  whole, as by `include_c`, with a warning that says why (`include_c:
  the unit does not extend the header program 'hdr': ...`): it adds or
  completes a struct, union or enum, it defines or redeclares what the
  header declares, or it adds a thread-local object or an undefined weak
  object or function. Turn the warning into an error with `set_option
  warningAsError true`.

  The split is stricter than `checkExtends` above: `U` must be exactly
  `H.extend T`, so `H`'s target, and each of its eight lists (the
  typedefs, file-scope `asm`s and pragmas too, which `checkExtends` does
  not compare) must be prefixes of `U`'s. A unit for which `checkExtends
  H U` holds but which is not `H` extended (one that drops or changes a
  header typedef, say) is frozen whole, and its proofs can still go
  through `wellTyped_of_extends`. The other way round, every unit on the
  header program has `H ≤ U` (`extends_extend`).
* `HeaderOK t H S`: `WellTyped t H`, `S = HeaderSummary.of H`, and that
  the objects `H`'s functions use as VM statics are `H`'s.
  `headerOK_of_parts` builds it from `checkProgramFacts t H`,
  `checkHeader H S` (the summary, by comparing the trees, the symbol
  tables entry by entry with `Check.Sym.beqK`) and `H`'s
  parts; `headerOK_of_wellTyped` from `WellTyped`.
* `checkTail t S H T`: the facts of `WellTyped (H.extend T)` that concern
  the tail (no tail object thread-local or weak and no tail function
  weak; the tail's symbols and other names distinct and none of them
  `H`'s, looked up in `S`; its string literals, typedefs, file-scope
  `asm`s and other names well formed, the last naming an entry of the
  tail's or one of `S`'s; its VM statics none of `H`'s objects), decided
  over `T` and `S`: it never walks `H`'s objects, functions, string
  literals or other names. It reads `H`'s type tables (composites and
  enums) for the tail's typedefs (`tyOK`: an index within the tables;
  the layout of an `_Atomic` type), which grow with the header's types,
  not with its declarations. `checkTailConsts T`: no tail
  object is `const` with an initialiser (else use
  `wellTyped_extend_of_globals`, below).
* The tail's judgements in chunks, as in *Proofs by reduction*:
  `tailGlobalsFrom_step`/`_done` and the same for the functions and the
  other names (`checkTailGlobalsFrom t H T i n` decides the tail's
  objects `i` to `i + n` in `H.extend T`). The tail's functions are
  checked against `H`'s symbol tables as frozen in `S`
  (`checkTailFunctionsFrom t S H T i n`, and `TailFunctionsFrom t S H T i`
  holds given `S = HeaderSummary.of H`, which `HeaderOK` has), with the
  tail's symbols added: a chunk does not build `H`'s tables again.
* `wellTyped_extend hH hT hc hg hf hsg hsf : WellTyped t (H.extend T)`.
  `wellTyped_extend_of_globals` drops `checkTailConsts` for the judgements
  of `H`'s objects and other names of objects in the unit
  (`headerGlobalsFrom_step`/`_done`, `headerSharedGlobalsFrom_step`/`_done`),
  re-proved there: a tail `const` object with an initialiser may be read
  by an address constant of `H`'s.

The header program and `hdr_ok` are best in a module of their own, which
the units' modules import: the program is recorded for `extending` in
the module's `.olean`. `tests/LeanCFrontendTests/KernelHeader.lean`
proves three units on a header program and has units `tailOf?` refuses
and tails `checkTail` refuses; `tests/embed/run.sh`, section 12, has the
commands with the header in an imported module, the warnings, each
value as emitted against `include_c`'s, and two checkouts with equal
literals.

What is left per unit is the tail's facts and the tail's chunks. On the
FNV-1a unit on `<lean/lean.h>` and, to see how they grow with the
header, on a larger header (`<lean/lean.h>` and 600 more `static inline`
functions and 600 more declarations: 2730 functions, 1249 with bodies,
against 1530 and 649), each with two units (`fnv1a.c`, one function, and
`xor64.c`, one static object and two functions; the header program is
`leanh.c`), alone under a 32 GB cap,
kernel time (the profiler's type checking and `decide`, summed over the
theorem's declarations) of the unit's theorem, the second of two runs,
and the run's peak RSS. The rows marked "before" are the unit frozen
whole (#422's measurements); those marked "before #424" were measured
with the rows after them, one run after the other:

| | `<lean/lean.h>` | larger header |
|---|---|---|
| before: `checkExtends` | 13.1 s, 2.4 GB | 28.3 s, 4.3 GB |
| before: the unit's `checkProgramFacts` | 2.9 s | 4.1 s |
| before: the unit (with its chunk, `fnv1a.c`) | about 17 s | about 34 s |
| `checkTail` and `checkTailConsts`, `fnv1a.c` | 0.022 s | 0.023 s |
| `checkTail` and `checkTailConsts`, `xor64.c` | 0.025 s | 0.028 s |
| the unit, `fnv1a.c` (`wellTyped_extend`, its chunk included), before #424 | 0.09 s, 0.84 GB | 0.08 s, 0.84 GB |
| the unit, `fnv1a.c` | 0.07 s, 0.84 GB | 0.08 s, 0.84 GB |
| the unit, `xor64.c`, before #424 | 0.99 s, 0.98 GB | 1.42 s, 1.08 GB |
| the unit, `xor64.c` | 0.16 s, 0.87 GB | 0.20 s, 0.89 GB |
| once: `checkHeader`, before #424 | 6.1 s, 1.8 GB | 12.0 s, 2.7 GB |
| once: `checkHeader` | 7.0 s, 2.0 GB | 12.7 s, 2.9 GB |
| once: `H`'s `checkProgramFacts`, before #424 | 2.6 s | 4.3 s |
| once: `H`'s `checkProgramFacts` | 2.1 s | 2.9 s |

The tail's facts do not grow with the header's declarations (both
headers have the same type tables). Nor, mostly, do the chunks: a chunk's
context takes `H`'s symbol tables as frozen in the summary
(`HeaderSummary.syms`, #421) and adds the tail's symbols, where before it
built them in the kernel from `H` (`programCtx`): most of the time of
`xor64.c`, whose functions name a symbol (`fnv1a.c`'s name none, and the
kernel never builds the table for them). What is left grows with the
depth of the frozen search trees. `checkHeader` costs a little more, as it
compares the two tables too (entry by entry, `Check.Sym.beqK`).

**Rebuilds.** Lake tracks the Lean file, not the C files. The lakefile
pattern (a `lakefile.lean`; `tests/embed/fixture/lakefile.lean.in` is a
working one) adds a target to the library's `extraDepTargets`, whose
trace is the line `lean-cfront-embed check` prints:

```lean
target cRecords : Unit := do
  let some exe ← findLeanExe? `«lean-cfront-embed» | error "lean-cfront-embed not found"
  let job ← exe.exe.fetch
  let sysroot ← getLeanSysroot
  let dir : System.FilePath := __dir__
  job.mapM fun path => do
    let args := #["check", "--sysroot", sysroot.toString, "c/M.json"]
    let out ← captureProc { cmd := path.toString, args, cwd := dir }
    setTrace (.ofHash (pureHash out) "cfrontend records")

lean_lib Consumer where
  extraDepTargets := #[`cRecords]
```

The check runs in the package's own directory (`__dir__`), where the
manifest's path is relative to, also when the package is a dependency of
another (whose directory Lake runs in), and binds the toolchain roots
under Lake's toolchain (`--sysroot`, which `check` needs for a manifest
with a toolchain root; `update` defaults to `LEAN_SYSROOT`, which `lake
exe` sets). `check [--sysroot DIR] M.json...` replays every expected record of each manifest, every
lookup (misses included), every canonical identity, the raw bytes of
every recorded file (SHA-256, no newline normalization) and every query
(recomputing its answer), with the path errors that gives (a recorded
miss that has become a symbolic link out of every root), and prints a
SHA-256 over the manifests' bytes, each manifest's locator (the path
relative to its package's root that `include_c` freezes, #247: no
absolute path, so the digest is the same in every checkout, and
retargeting a symbolic link above the manifest to an identical copy
changes it), the records' bytes and the observations. Lake mixes a library's `extraDepTargets` traces into each of
its modules' traces, which key both the build directory and the artifact
cache: so the manifest, the expected records and every recorded file are
inputs of the module, and a drift (a header that shadows another, added
after a build, even though no file read before changed) changes the trace
on the next incremental `lake build`; the module is rebuilt instead of
reused or restored from the cache, and `include_c` reports the drift.
The check also prints each drift it sees on the standard error.

**`inline_c`** (#220). The inline form of `include_c`: the C source is in
the Lean file.

```lean
def unit : LeanCFrontend.Embed.Included := inline_c ⸨c|
#include <stdint.h>
#include "helpers.h"
uint64_t vx_double(uint64_t x) { return x + x; }
⸩ using "../cfrontend.json"
```

The unit is the text between `⸨c|` and the first `⸩` (which it cannot
contain), with no escapes; any string literal may stand in their place
(`inline_c r#"…"# using "…"`; a raw string literal has no escapes
either). Its bytes are the UTF-8 of that text as Lean reads the file, so
with line endings normalized to LF: a checkout with CRLF line endings
gives the same unit, and the same record and literal. The manifest is
relative to the Lean file's directory, as for `include_c`, and, as for
`include_c`, must not itself be a symbolic link (one among the
directories above it is resolved alike for its roots, its records and
the locator). The value is an
`Embed.Included` too, made the same way: the pinned run of the bytes
(`Pinned.runInline`, the pinned host and `elaborateBytesWith`, as
`Pinned.run`), the checks of `Pinned.checked` (`Pinned.checkRun`), the
equivalence check with `elaborateBytes` on the returned environment
included, and the freeze; its `source` is the unit's bytes. The choices:

- **The logical name.** The unit is the file `S.D.c` in the logical
  directory of the Lean file `S.lean` in a package root: the first
  package root, in manifest order, whose directory contains the Lean
  file's real directory. A package root is relative to the manifest, so
  the name does not depend on the checkout, as a machine root's binding
  could make it. `D` is the declaration's name (namespaces included, a
  private name's user name), or `_LnCm`, the line and column of
  `inline_c`, outside a named declaration (`example`, `#check`, `#eval`;
  a declaration's name never has that form, since such a name is
  internal). A package root stays inside the manifest's directory, so for
  a package's Lean files under `Lib/`, the manifest is at the package's
  root, with a root `{"name":"Lib","package":"Lib","search":false}`:
  `def unit` in `Lib/Foo.lean` is then `Lib/Foo.unit.c`, the module's
  path and the declaration. That name is in `__FILE__`, `__BASE_FILE__`,
  the program's source locations and the record's `main`, whatever the
  checkout's path. Two units of one declaration are an error. The unit is
  not a file: the record has no observation of it, `Run.env` does not
  have it, its canonical identity is its logical name whatever the disk
  has there, and its `__TIMESTAMP__` is the unknown timestamp (the
  manifest's is that of files); a lookup of its name by the C (`#include
  __FILE__`) is one of the disk, recorded like any other. A Lean file in
  no package root of the manifest is an error, which says so.
- **Quoted includes** search the directory of the unit's logical name
  first, that is the Lean file's directory, then the search list, as for
  a file: through the pinned host, recorded (misses included) and
  replayed like every lookup, so a header next to the Lean file is a
  file of the record (`Lib/helpers.h`) and a drift is reported on it.
- **The expected record** of the unit with the logical name `L` is
  `M.inline-records/L.json` (`Pinned.inlineRecordPath`), apart from the
  primary files' records in `M.records`, so the two never share a path.
  It is checked in and replayed by `check` with the others (its line in
  the digest is `inline-record L H`), so the lakefile pattern is the
  same: list the manifest in the `check` arguments. Its errors are those
  of `include_c`, in the same order, and `pinned.record-missing` names the
  update command:

      lake exe lean-cfront-embed update-inline Lib/Foo.lean [...]

  which runs `lake lean Lib/Foo.lean -- --json` (building its imports)
  with the variable `CFRONTEND_INLINE_REPORT` set to the file's real
  path, for that process only. Then each `inline_c` of that file makes
  every check against its own record, so that every other error is
  reported, and logs an error that carries the record and its path (and
  still gives its value, so that the rest of the file elaborates as it
  would). `update-inline` writes those records, after checking that each
  is a record in a `.inline-records` directory and that no two units
  report one path, but only if Lean reported no other error at all (a C
  diagnostic, a parse error, any error of the file), which it prints,
  failing and writing nothing for that file. So the elaborator never
  writes a file, and it never elaborates a file without an error unless
  every unit has its expected record: a `lake build` with the variable
  set by hand fails, at every unit of the file it names, and writes
  nothing. Lean options cannot carry the request: `lean` refuses an
  option it does not know before the imports that would register it,
  and a registered one could be set in a lakefile, so a build could then
  skip the expected record. The record does not hash the unit's bytes
  (they are in the Lean file, which Lake tracks), so an edit of the unit
  that observes the same files needs no update, and one that observes
  others (a new `#include`) is a drift to update.
- **Positions.** A diagnostic in the unit is reported at its place in the
  Lean file, from the start to the end of its range (columns are bytes),
  when the literal's text is the unit's text as written (`⸨c| … ⸩`, a
  raw string literal, or a string literal without escapes) and the unit
  has no `#line` directive (a line whose first token is `#` or `%:` and
  then `line` or a digit; after one, a diagnostic's position is a
  presumed one, which the frontend's diagnostics give, not a place in the
  literal). Otherwise, and for a diagnostic in a header and the pinned
  errors, it is reported at `inline_c`. Each is the rendered diagnostic,
  with its presumed logical position
  (`Lib/Foo.unit.c:2:22: error: ... [expr.undeclared]`).

## Elaboration profiles

A profile (`Profile`, the field `profile` of `Options` and `Env`;
`lean-cfront --reject=CLASS,...`, repeatable, with `all` for every class)
names feature classes that a consumer does not support. Each use of a
rejected class is an ordinary error with the stable identifier
`profile.CLASS`, at the use, and elaboration fails (the class `annex-f`
has no construct to reject: it changes only the macros); nothing else changes
(the program elaborates as without the profile, so one rejected use does
not cause errors at later uses). In a system header only the first use of
each class is reported, so `#include <stdatomic.h>` gives one diagnostic
(also when the elaborator tries a construct and rolls its state back,
keeping the diagnostics). Three classes do not reject declarations in system
headers at all: `long-double` and `asm-label`, which glibc's headers use in
declarations of functions that a program may still call, and `mode`, which
glibc's `<sys/types.h>` uses for `register_t` (whose declaration the AST
records with the type it gets); every other class
rejects its uses in system headers too. Whether a declaration is in a
system header is decided by where it is written, not by where its tokens'
macros are defined: by the include context of its presumed file, a system
header when the line marker that entered it (or returned to it) has flag
3. So a program's file that expands a system header's macros (`NULL`,
`EOF`, `__REDIRECT`) is not one, even where such an expansion is its last
declaration, and a system header that expands predefined macros
(`__SIZE_TYPE__`) or the program's is one. `#pragma GCC system_header` in
a header that is not found as a system header does not make it one here
(GCC treats the rest of that file as one); the preprocessors pass it on
only as the flag of the tokens after it. For its own reporting by
profile class, a consumer can read each declaration's system-header
context in its provenance (`DeclLoc.provenance`, docs/AST.md,
*Declaration provenance*): that of its identifier's expansion site, which
on the built-in route does include the rest of a file after `#pragma GCC
system_header`.

| class | rejects | macros |
|---|---|---|
| `stmt-expr` | GNU statement expressions `({ ... })` written in the source, including one that disappears from the program (as in the type name of a compound literal that initialises an object as a braced list), and `__builtin_expect` whose operands have side effects, which the AST has as one (`docs/AST.md`, *Builtins*) | |
| `switch` | a `case` or `default` label that is not directly in the top-level statement list of its `switch` body: the body's block items when it is a compound statement, or else the body itself. A top-level statement may be a chain of labels (`case 1: case 2: L: s`), and `#pragma` lines before the body's `{` are skipped; a label anywhere else (in a nested block, loop or `if`, as in Duff's device) is rejected. The labels of a nested `switch` are its own | |
| `vla` | variable length arrays and every variably modified type (C11 6.7.6.2): each array declarator with a size that is not an integer constant expression, `[*]`, and the assignment to a `__vla_bound` object that `--emit=c` writes for a bound | `__STDC_NO_VLA__` 1 |
| `atomics` | `_Atomic` as a qualifier and a specifier, and every atomic builtin (`__atomic_*`, `__c11_atomic_*`, `__sync_*`; reported whatever the arguments, also when the builtin's lowering then fails), so also `<stdatomic.h>` | `__STDC_NO_ATOMICS__` 1; GCC's `__GCC_ATOMIC_*_LOCK_FREE`, `__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` and `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N` not defined (the memory orders `__ATOMIC_RELAXED` ... `__ATOMIC_SEQ_CST` stay); and `__has_extension(c_atomic)` 0 (1 otherwise), with both preprocessors, from the class alone, whatever the user's `-D` and `-U` (`__has_feature(c_atomic)` is always 0), so that code choosing atomic builtins by these tests (SQLite's `SQLITE_ATOMIC_INTRINSICS`, GLib's `<glib/gatomic.h>`) takes its plain path (#330) |
| `thread-local` | `_Thread_local`, C23 `thread_local` and `__thread` | |
| `complex` | `_Complex` and `_Imaginary`, imaginary constants (`2.0i`; also the integer and `long double` ones, `2i` and `2.0Li`, which are never supported: `unsupported.complex` without the profile) and `__builtin_complex`, so also `<complex.h>` and `<tgmath.h>` | `__STDC_NO_COMPLEX__` 1, and `__GCC_IEC_559_COMPLEX` 0 (2 otherwise) |
| `int128` | `__int128` (signed and unsigned), `__int128_t`, `__uint128_t`, `mode(TI)`, a decimal constant too large for `long long` (which GCC gives the type `__int128`), and an enumeration or enumerator that needs a 128-bit type | `__SIZEOF_INT128__` not defined |
| `long-double` | `long double` (and `long double _Complex`) in every type position written in the program, on every target (`x86_64-linux-ldbl64` included): declarations, typedefs, prototypes, members, casts, `sizeof` and `_Alignof` operands, compound literals, `_Generic` associations and `typeof` operands, so also the folded constants whose value depends on its layout (`char a[sizeof(long double)];`, a case label or static initialiser using `sizeof(long double)`), at the first specifier of each `long double` written (a typedef of it is rejected where it is defined, not at each use). Also every `long double` value (constants, conversions, arithmetic, objects, calls), wherever its type was written: values are supported on every target without the profile: `x86_64-linux` (x87 extended), `aarch64-linux` (binary128) and `x86_64-linux-ldbl64` (binary64). The type written in a system header's declarations (glibc's `strtold` and the `l` functions of `<math.h>`, `max_align_t`) is not rejected, so the standard headers elaborate, but a value of it used in the program is (a call of `strtold`). A type that only contains a `long double` member declared in a system header (`max_align_t`) is not rejected, and neither is `<math.h>`, whose `long double` functions are then declared only (on `aarch64-linux` it otherwise defines them in C); the type-generic macros of the frontend's `<math.h>` (`isfinite`, `isless`, ...) and `<tgmath.h>` then have no `long double` association, so their expansion in the program does not write the type | `__LEAN_C_FRONTEND_NO_LONG_DOUBLE__` 1 (the frontend's own; for its `<math.h>`) |
| `bitint` | `_BitInt(N)` and its constants (never supported yet: `unsupported.bitint` without the profile) | |
| `memcpy` | `__builtin_memcpy` whose size is not an integer constant expression, or is one whose evaluation overflows | |
| `asm-label` | assembler names (GCC's asm labels: `extern int x __asm__("y");`, `int f(void) __asm__("g");`) on the declarations written in the program: of objects at file scope (declarations and definitions, `static` included), of block-scope `extern` objects and of functions, at the declared name; also those on a block-scope object that is neither `register` nor `extern` and on a `constexpr` object, which are never supported (`unsupported.asm-label` without the profile). A declaration in a system header is not rejected (glibc's `__REDIRECT` declarations of `__isoc99_scanf`, `__isoc23_strtol` and the like), and neither are the program's uses of what it declares, so the standard headers elaborate and their functions can be called; a declaration in the program written with a system header's macro (`__REDIRECT` itself) is rejected. The label of an explicit register variable is that variable's (`register-variable`), not this class's | |
| `register-variable` | GCC's explicit register variables: a block-scope `register` object with an assembler name (`register long r __asm__("r10");`, `LocalVar.asmRegister`), at its name, and a file-scope one (a global register variable, never supported: `unsupported.global-register` without the profile). Under the profile a local one is elaborated as a plain `register` object, so its uses as `asm` operands give no further errors. Also in system headers (where the first one is reported) | |
| `nonscalar-cast` | a cast to a type that is neither scalar nor `void` (C11 6.5.4p2): to a structure or union type. The frontend accepts, as GCC does, only the cast of a structure or union to its own type (`(struct S)s`, also through a qualified type or a typedef); GCC's cast to a union type from the type of a member (`(union U)1`) is never supported (`expr.cast` without the profile; only `profile.nonscalar-cast` with it). A cast to an array or function type stays `expr.cast`. Also in system headers (where the first one is reported) | |
| `bit-field-type` | GCC's types of bit-field widths (docs/AST.md, *The composite table*), where the program sees them: the operand of `sizeof` or `_Alignof`/`__alignof__` (of an expression), of `typeof` (and `typeof_unqual`, `__typeof__`), the initialiser of an object declared `__auto_type`, and the controlling expression of `_Generic`, when its type as those operators see it is an `IntKind.bits` kind (`sizeof (s.x + 1)` for an `unsigned long x : 40`, done in GCC's 40-bit type) or it is a bit-field value whose type, GCC's type of the field, is not the field's declared type: a `bits` kind (`sizeof ((0, s.f))` for an `unsigned f : 3`, 1 in GCC rather than `sizeof (unsigned int)`; `_Generic (s.f, int: 1, default: 0)` for an `int f : 5`, 0 in GCC) or a narrower standard type (`(0, s.f)` for an `unsigned f : 8` is an `unsigned char`). Declarations, casts, compound literals and `sizeof`/`_Alignof` of a type written with such a `typeof` are rejected at the `typeof`, so under the profile no object, member, typedef, parameter or function has a `bits` type. Reading a bit-field's value is not rejected, nor is arithmetic on it in GCC's type of its width (`s.x + 1`, `s.f * 2`, assignments, comparisons, arguments), nor any of these operators where the type is the declared one (`sizeof ((0, s.w))` for an `int w : 32`) or the promoted `int` (`sizeof (s.f + 0)` for an `int f : 5`). Not covered: the value of a C23 `constexpr` object's bit-field member is its constant, of GCC's type of the field, so when that type is a narrower standard type it is not recognised once the constant is in a comma or statement expression (`sizeof ((0, c.f))`; a `bits` kind is). A dialect option that would give these values their declared type instead (issue #102) is not provided: it would change the meaning of programs that GCC accepts. Also in system headers (where the first one is reported) | |
| `mode` | GCC's `mode` attribute (GCC manual, *Common Variable Attributes*) where it changes the type it applies to, at the attribute: on objects, members, parameters and typedefs, and in type names (`sizeof(int __attribute__((mode(QI))))`, #351), `int x __attribute__((mode(DI)))` (a `long`), `double d __attribute__((mode(SF)))` (a `float`), `long long y __attribute__((mode(DI)))` (a `long`, another type of the same size), `typedef unsigned u8 __attribute__((mode(QI)))` (an `unsigned char`), `char c __attribute__((mode(QI)))` (a `signed char`). A mode that gives the type it applies to is accepted (`int z __attribute__((mode(SI)))`, `float f __attribute__((mode(SF)))`), and so is every mode in a system header's declarations (glibc's `register_t`, an `int` with `mode(word)`, is a `long`); a program's declaration written with a system header's macro is rejected. The modes the frontend does not know (`XF`, vector modes), never supported (`unsupported.attribute` without the profile), are `profile.mode` outside system headers. The AST has no trace of the attribute but the type it gives, which is why the class exists | |
| `machine-constraint` | the machine-specific letters of `asm` operand constraints (GCC manual, *Machine Constraints*), as written, at the operand's constraint: on `x86_64-linux` and `x86_64-linux-ldbl64` the register classes `a`, `b`, `c`, `d`, `S`, `D`, `q` and `x` and the unsigned 8-bit immediate `N` (which the elaborator resolves to `n` or drops, `AsmOutput.written` and `AsmInput.written` keeping the constraint as written; docs/AST.md, *Inline assembly*), so `"Nd"(port)` and `"a"(v)`; on `aarch64-linux` the register class `x` and `N` (never supported there: `unsupported.asm-constraint` without the profile). The generic letters `r`, `m`, `i` and `n` and the matching digits are accepted. The other letters, outside the supported subset, stay `unsupported.asm-constraint` (or `asm.constraint`, for a register class the target does not have). Also in system headers (where the first one is reported) | |
| `libc-builtin` | GCC's libc string and memory builtins (`__builtin_strlen`, `__builtin_memset`, ...: `Ast.libcBuiltinNames`, docs/AST.md, *Builtins*) and its checking builtins (`__builtin___memcpy_chk`, ...: `Ast.chkBuiltinNames`, calls of glibc's `__memcpy_chk` and the rest), which become unknown builtins: each call is rejected, at the call, and `__has_builtin` is 0 for them with both preprocessors. So is glibc's `CPU_ZERO`, which expands to `__builtin_memset`, and so are glibc's fortification wrappers (`-D_FORTIFY_SOURCE=N -D__OPTIMIZE__`), which call the checking builtins. `__builtin_memcpy` is not among them (its node is `Builtin.memcpy`; see `memcpy`), the libc functions called by their own names are accepted, and an embedder builtin (`Env.builtins`) of one of these names is the embedder's and is accepted. Also in system headers (where the first one is reported) | `__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__` 1 (the frontend's own); `__has_builtin` follows the profile, not this macro, so `-U__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__` leaves it 0 for them with both preprocessors |
| `annex-f` | nothing in the program: the class withdraws the claim of Annex F (IEC 60559) conformance, for a consumer whose floating-point semantics differ from Annex F (for example, one for which an out-of-range conversion from a floating type to an integer type is undefined, C11 6.3.1.4p1, where F.4 makes the value unspecified and raises `FE_INVALID`). `float` and `double` keep their IEC 60559 formats, so the C23 `<float.h>` macros `FLT_IS_IEC_60559` and `DBL_IS_IEC_60559` (`__FLT_IS_IEC_60559__`, `__DBL_IS_IEC_60559__`) stay 1 | `__STDC_IEC_559__` not defined, and `__GCC_IEC_559` and `__GCC_IEC_559_COMPLEX` 0 (2 otherwise), so that glibc's `stdc-predef.h`, if a program includes it, defines neither `__STDC_IEC_559__` nor `__STDC_IEC_559_COMPLEX__` (nor C23's `__STDC_IEC_60559_BFP__` and `__STDC_IEC_60559_COMPLEX__`, which newer versions of it define on the same conditions, and which the frontend never predefines) |
| `nested-tag-body` | a stopgap for issue #347: a structure, union or enumeration body (`struct`, `union` or `enum` with `{`), at its keyword, where the elaborator still declares its declarations out of source order: anywhere inside the arguments of the atomic builtins (`__atomic_*` and `__c11_atomic_*`, whose memory order is elaborated before the value), and the operands of `__builtin_va_start` after the first (which C23 discards with their declarations; there a tag reference without a body, which may declare the tag, is rejected too). Everything inside such a position is in it, statement expressions included. The positions that #344, #353 and #347 made correct are not rejected: `_Generic` (associations, type names and the controlling expression), `__builtin_constant_p` and the other builtins, `sizeof` and `_Alignof` operands, casts, `typeof`, compound literals, the bounds of adjacent array dimensions (`sizeof(char[sizeof(enum { N = 2 })][N])`), the arguments of the `aligned` attribute and the specifiers after it, and the initialisers of arrays of unknown size. The class is a scan of the syntax tree (`Syntax.NestedTags`, before each external declaration), so the program elaborates exactly as without it and the AST shows no trace of it. Also in system headers (where the first one is reported) | |
| `array-self-init` | formerly a stopgap for issue #347 (a block-scope array of unknown size whose initialiser's designators name it, `static char a[] = { [sizeof a[0]] = 1 };`). Since #347 the elaborator types such an initialiser with the array in scope, with its incomplete type (C11 6.2.1p7, 6.7.9p22), so the class rejects nothing; it is kept so that `--reject=array-self-init` (and consumers' lists of classes) still parse | |
| `alloca` | GCC's `__builtin_alloca`, `__builtin_alloca_with_align` and `__builtin_alloca_with_align_and_max` (storage that lives until the function returns, `Builtin.alloca`, docs/AST.md, *Builtins*; #365), at the call, and so glibc's `alloca` macro of `<alloca.h>` (`<stdlib.h>` includes it in the GNU dialects); in the GNU dialects also a call of `alloca` that GCC compiles as the builtin (a function `alloca` with external linkage of type `void *(size_t)`). In the ISO dialects a call of a declared `alloca` is an ordinary call and is not rejected. Also in system headers (where the first one is reported) | `__has_builtin` is 0 for the three builtins (1 otherwise), with both preprocessors, from the class alone, whatever the user's `-D` and `-U` |
| `alignof-expr` | GNU `__alignof__` of an indirection or a value whose value depends on how GCC folds its pointer operand in ways the frontend does not follow (#356; docs/AST.md, *Operators*, `alignofType`): through a cast to a pointer to the type of the object it designates (`*(long *)&x`, which GCC folds to `x` only if the cast names the type with the typedef names of `x`'s declaration), with an offset that is not an integer constant expression and may fold to 0 (`*(&x + (i & 0))`, `*((char *)p + i - i)`), or through a pointer whose target GCC's rule does not settle (`*(char *)(c ? p : 0)`), when the readings give different values; and of an expression whose value GCC may give an aligned type (a typedef with `aligned`) the frontend cannot tell it does: an arithmetic or conditional expression with an operand of an aligned type (`t + 1` for `L16 t`), or a call of a function declared with an aligned result type, or through a pointer of a type compatible with one. Never supported: `unsupported.alignof-expr` without the profile. Also in system headers | |

The macros reach both preprocessors: the built-in one defines them among
the predefined macros, and the external one gets them on the command line
(`-D__STDC_NO_VLA__=1`, `-D__GCC_IEC_559=0`; `__SIZEOF_INT128__` and
`__STDC_IEC_559__` are simply not passed, and are undefined with `-U` if
the host compiler keeps them under `-undef`). GCC
itself defines none of the `__STDC_NO_*__` macros and accepts them as
`-D` options without a warning; the user's own `-D` and `-U` still come
after them. The answers of `__has_builtin` under `libc-builtin` and
`alloca` and of `__has_extension(c_atomic)` under `atomics` follow the class itself, with
both preprocessors (the external one gets a macro of its own after the
user's options, which the frontend's features header reads and removes;
docs/PREPROCESSING.md, *Feature queries*). The headers stay consistent with the macros: glibc's
`<complex.h>` (and so `<tgmath.h>`) and GCC's `<stdatomic.h>` do not test
them, and are rejected through the profile's diagnostic at their first
complex or atomic declaration; every other standard header elaborates
under `--reject=all` (`tests/profile/ok/headers.c`, and
`tests/profile/run.sh`, which checks every header of the header smoke
test, `tests/headers/run.sh`, that the host compiler provides, in every
dialect, on `x86_64-linux`, `x86_64-linux-ldbl64` and, with the cross
compiler, `aarch64-linux`; and that `<complex.h>`, `<tgmath.h>` and
`<stdatomic.h>` are rejected only through their class and elaborate when
every other class is rejected). One more header cannot elaborate under
`--reject=all`: on `aarch64-linux`, in the GNU dialects, glibc's
`<signal.h>` includes `<sys/ucontext.h>` and `<sys/user.h>`, whose register
state (the kernel's `struct fpsimd_context`) has `__uint128_t` members; it
is rejected only through `int128`.

`__STDC_NO_THREADS__` is not defined by `thread-local`: C11 6.10.8.3
defines it to say that the implementation does not support `<threads.h>`,
and that header (whose functions are ordinary library functions) needs no
thread-local storage; `_Thread_local` is a core language feature that C11
does not make optional.

What a profile guarantees in the elaborated program of a translation unit
that elaborates under it (`docs/AST.md`): with `vla`, no `ArrayLen.variable`
or `unspecified`, no `vlaBound`, `vlaAlloc`, `vlaFree`, `vlaExit`,
`vmDecl` or `vmStatic` statement and no `vmPtrAdd`, `vmPtrDiff`,
`vmPtrCompoundAssign`, `vmPtrIncDec` or `vlaBoundExpr`; with `atomics`, no
`CType.atomic` and no atomic node; with `thread-local`, no
`GlobalVar.threadLocal`; with `complex`, no `CType.complex` and no
`complexConst`; with `int128`, no `IntKind.int128` or `uint128`; with
`stmt-expr`, no `stmtExpr` node except the one that evaluates a `typeof`
operand of variably modified type in a type name inside an expression (so
none with `vla` as well); with `switch`, no
`case` or `default` statement outside the top-level statements (and their
label chains) of a `switch` body; with `asm-label`, no object or function
with linkage whose `symbol` differs from its `name`, except those declared
in system headers; with `register-variable`, no `LocalVar.asmRegister`;
with `nonscalar-cast`, no `conv cast` marked as a cast expression whose
type is a structure or union; with `bit-field-type`, no `IntKind.bits` in
the type of an object, member, typedef, parameter or function (the type of
an expression may still be one: the promotion of a bit-field's value); with
`machine-constraint`, no `AsmPlace.reg` of a class other than `r` and no
`written` constraint with `N` in an `asm` statement; with `libc-builtin`,
no call written as a libc builtin (the AST has an ordinary call of the libc
function, as for a call by its own name, so this is not visible in it); with
`nested-tag-body`, no tag body written in the positions of its entry (not
visible in the AST either: it records the composites and enumerations, not
where their bodies were written); with `alloca`, no `Builtin.alloca` node;
`alignof-expr` and `array-self-init` guarantee nothing more (the first
rejects only what is never supported, the second nothing). The
type a `mode` attribute gives is the AST's type, so `mode` leaves no trace
there either. A unit test
(`tests/LeanCFrontendTests/Api.lean`, *completeness*) checks this on the test
corpus with a scan of the AST independent of the elaborator's checks (and,
for `asm-label` and `libc-builtin`, of the syntax tree and the preprocessed
text).
`tests/profile/run.sh` has a must-fail program for each class and checks
the macros under both preprocessors.

## Who supplies what

| Fact | Supplied by | Details |
|---|---|---|
| Symbol names | frontend | Every global carries its final symbol name: the C identifier, or the `__asm__("name")` label when one is given. No prefix is added (`__USER_LABEL_PREFIX__` is empty on both targets). The core emits exactly this name. |
| Fresh identifiers | frontend | Block-scope statics, string literals and file-scope compound literals become globals with fresh names. The frontend chooses each fresh name so that it differs from every symbol name in the translation unit: every C identifier with linkage, every other fresh name, and every assembler label given with `__asm__("name")` (which may contain any character, including `.`). The elaborator guarantees this, so the core never has to rename a global. Local variables have names unique within their function. The core may rename locals freely but must not rename globals. |
| Linkage | frontend | Each global records external, internal or no linkage, as finally determined by C11 6.2.2 after all redeclarations. |
| Definition status | frontend | Each global is a definition, a declaration only, or a merged tentative definition (C11 6.9.2), which the core emits as a zero-initialised definition, and as a common symbol only when it is marked `common` (GCC's `common` attribute, or the option `-fcommon`; see *Tentative definitions* below). Each function records whether this translation unit provides an external definition, an inline definition only (C11 6.7.4p7: no symbol is emitted for it), or an internal definition. |
| Visibility, weak, alias, section, used | frontend | From `__attribute__`: `visibility`, `weak`, `alias("target")`, `section("name")` and `used`. The core turns them into symbol attributes and directives. |
| Thread-local storage | frontend records, core chooses the default | Thread storage duration, and the TLS model only when the source requests one (`__attribute__((tls_model("...")))`); otherwise the model is recorded as unspecified. The frontend never fills in a default: the right one depends on code-generation options that belong to the core (an external TLS reference is global-dynamic under PIC but initial-exec without it, for example), so the core chooses the model for every object without a requested one. Every declaration of an object agrees on its thread storage duration. The core places initialised thread-local objects in `.tdata` and zero ones in `.tbss`. |
| Alignment | frontend | Every global records its alignment in bytes, including the effect of `_Alignas` and `aligned`, and the ABI's minimum for an array object of 16 bytes or more (16 on x86-64, none on AArch64, `Target.arrayObjectAlign`). |
| Composite layouts | frontend | Every struct and union type refers by unique tag to the composite table, which gives each member's offset, each bit-field's storage unit, bit position, width and signedness, and the size, alignment, completeness and flexible-array member. **The core takes layouts from this table and never recomputes them.** |
| Scalar sizes and alignments | frontend | Every type node determines its size and alignment through the `Target` record the program was elaborated for, which the program records. |
| Target options | shared | The frontend records the `Target` (by name and with all its fields) in the program: `x86_64-linux` (System V AMD64), `aarch64-linux` (AAPCS64) or `x86_64-linux-ldbl64` (System V AMD64 with GCC's `-mlong-double-64`: `long double` is binary64, 8 bytes aligned to 8), selected with `--target=` (or `-mlong-double-64` for the last; `docs/AST.md`, *Targets*). A target's host-compiler options (`Target.ccFlags`) are part of it: the frontend gives them to the host compiler it runs, and output for GCC (`--emit=c`) must be compiled with them; for `x86_64-linux-ldbl64` the core must use binary64 for `long double` (in arithmetic, static data and the calling convention, as for `double`). The core must be configured for the same target and must refuse a program elaborated for another one. Code-generation options (PIC, PIE, code model, optimisation) belong to the core alone and do not affect the AST. The current compiler core targets x86-64 only; an AArch64 program is for other backends and for the cross-checks against `aarch64-linux-gnu-gcc`. |
| Static data | frontend | Every object with static or thread storage duration and an initialiser has both a typed initialiser and a flattened list of data items: zero runs, integers of width 1, 2, 4 or 8, `float`/`double` bit patterns (two for a complex value), `long double` bit patterns in the target's format (`float80`: the x87 pattern and 6 bytes of padding, 16 bytes; `float128`: binary128; `float64` on `x86_64-linux-ldbl64`), and symbol-plus-offset addresses. The items cover the object exactly, padding included; zero runs are merged. The core emits the flattened form directly (`.zero`, `.byte`…`.quad`, relocations), choosing `.bss` or `.tbss` for all-zero objects. |
| Read-only data | frontend | String literals (other than those initialising `char` arrays) are anonymous read-only globals. Objects with static storage duration whose type is `const`-qualified and not `volatile`-qualified are marked read-only; a `const volatile` object is not, because its value may change in ways the program does not see (C11 6.7.3, footnote 132, allows read-only placement only for `const` objects that are not volatile; GCC puts `const volatile int reg = 1;` in writable data). The core places the objects marked read-only in a read-only section unless they need relocations it cannot place there, and places every other object in writable storage. |
| Implicit conversions, operator typing | frontend | Explicit in the AST. The core never applies C's conversion rules. |
| Sequencing | frontend | Fixed per node kind, documented in `docs/AST.md`. The core may choose any order the AST permits. |
| Variable length arrays | frontend lowers, core allocates | The frontend turns every runtime size into explicit statements and expressions (`docs/AST.md`, *Variably modified types*): `vlaBound` sets a hidden `size_t` bound once, `vlaAlloc x size align` allocates an array object of a computed size and alignment, `vlaFree` and `vlaExit` free them at the end of their block and on every jump out of it, and pointer arithmetic on them carries its size expression (`vmPtrAdd`, `vmPtrDiff`, and the read-modify-writes `vmPtrCompoundAssign` and `vmPtrIncDec`); the bounds of a type name inside an expression are set by `vlaBoundExpr`, an ordinary subexpression. The core needs a dynamic stack area: allocation at `vlaAlloc` (with the alignment given), release in the order given (innermost first) at `vlaFree`, `vlaExit` and function return, and stack addressing for locals that does not depend on the arrays' sizes (a frame pointer). The core does not evaluate types. |
| Calling convention, register allocation, instruction selection | core | Including the System V (or AAPCS64) classification of struct arguments and returns, which uses the composite table. |
| `va_list` | frontend fixes the type, core implements | `__builtin_va_list` is a one-element array of the ABI's 24-byte structure on x86-64, and the AAPCS64 32-byte structure itself (not an array) on AArch64 (entry 0 of the composite table either way); `va_start`, `va_arg`, `va_end` and `va_copy` are explicit AST nodes that the core lowers. |
| Atomics | frontend chooses, core implements | Atomic types (`CType.atomic`) carry their own size and alignment. Every atomic access is an explicit node (`atomicLoad`, `atomicStore`, `atomicExchange`, `atomicRMW`, `atomicCompareExchange`, `atomicFence`, `atomicSignalFence`) with its memory orders; its access size is the size of the object's type, which is lock-free on the target (`Target.lockFreeSizes`, aligned to the size). Accesses to objects that are not lock-free (their read-modify-writes as compare-exchange loops), and loads, stores, exchanges and compare-exchanges whose memory order is known only at run time, are already calls to the generic `libatomic` functions (`__atomic_load`, `__atomic_store`, `__atomic_exchange`, `__atomic_compare_exchange`, `__atomic_is_lock_free`, with the size as first argument), so the core must link `libatomic` for them (`-latomic`). See `docs/AST.md`, *Atomic operations*. |
| Complex values | frontend types and folds, core implements | `float _Complex` and `double _Complex` (`CType.complex`, laid out as two parts, real first, aligned as the part: `Target.complexLayout`) are scalar values: the core passes and returns them in the SysV (on x86-64, an SSE class for each 8 bytes) and AAPCS64 (a homogeneous floating-point aggregate of two parts) conventions, and implements `arith`, `unary neg` and `cmp eq`/`ne` with the kinds `complexFloat` and `complexDouble`, `complexPart` (an lvalue part of a complex object, or a part of a value), `complexConst` and the conversions to and from complex types. A real operand of a complex `+ - * /` stays real (Annex G's mixed operations); `*` and `/` of two complex values must compute exactly what `docs/INTERP.md`, *Complex multiplication and division*, describes for the target (the profile entry of issue #11). A complex object's static data is two `float32` or `float64` items. `long double _Complex` appears only in declarations and `sizeof` (also on `x86_64-linux-ldbl64`). See `docs/AST.md`, *Complex types* and *Complex arithmetic*. |
| Inline assembly | frontend parses and checks, core emits | Each `asm` statement is a `Stmt.asm` node with its template, its operands (lvalues for outputs; for inputs the object itself under a memory-only constraint, otherwise a value), their constraints in structured form (register classes, memory, immediates, matching constraints, early clobber; x86-64's `N` is already resolved to `n` or dropped), its clobbers and its `volatile` flag (`docs/AST.md`, *Inline assembly*). The constraints are within the documented subset and valid for the target, and the operand references in the template resolve; the core allocates the operands' places, substitutes the operand references (with GCC's operand modifiers) into the template, saves and restores the clobbered callee-saved registers, and treats `memory` as a compiler barrier and `cc` as clobbering the flags. It also substitutes the target's punctuation operands (x86-64's `%*`, `%+`, `%;`, `%~`, `%^`, `%!`), emits a template's `bytes` when they are not UTF-8, places in memory a write-only output that is an aggregate of a size other than 1, 2, 4, 8 and 16 bytes when its constraint allows memory (`"=rm"` of a 24-byte structure), and places an input whose registers are all clobbered in its immediate. An operand that is a GCC explicit register variable (a local with `asmRegister`, `register long r10 __asm__("r10")`) is placed in that register: the core loads the variable into it for an input and stores it from there for an output, and otherwise treats the variable as an ordinary automatic object (`docs/AST.md`, *Explicit register variables*). A symbolic immediate (`"i"(&g)` on x86-64) is accepted by the frontend as GCC accepts it without PIC or PIE; whether it is encodable depends on the core's code-generation options, and a core generating PIC or PIE code must reject those GCC rejects there (a preemptible symbol under PIC, an undefined function under PIE). File-scope `asm` text (`Program.fileAsms`) is emitted at file scope, in order, and among the function definitions in source order (in the order of the unit's positions, `Program.sections` then `offset`; `docs/AST.md`, *Source positions*): an assembler macro it defines may be used by the inline asm of later functions. |
| Pragmas | frontend records, core chooses | Every `#pragma` and `_Pragma` that reaches the program is kept, with its text and position, in place (`Program.pragmas` outside function bodies, `Stmt.pragma` in them; `docs/AST.md`, *Pragmas*). The pragmas whose effect the frontend does not model and that would change the program's meaning (`pack`, `scalar_storage_order`, `weak`, `redefine_extname`, `GCC visibility`, the `STDC` pragmas that need the floating-point environment) are rejected (`unsupported.pragma`, `unsupported.pragma-pack`). Of the rest, the effect the frontend models is already in the AST; the others (`GCC diagnostic`, the optimisation and loop pragmas, unknown ones, which are warned about as `pragma.ignored`) change nothing the AST says, and a core may honour them as hints or ignore them. `--emit=c` prints as written only the `STDC` pragmas, its own `lean_cfront` pragmas and a loop pragma directly before its loop; every other pragma is printed inert, `#pragma lean_cfront inert T`, which GCC ignores and the frontend accepts silently, so that the output means what the program means and compiles wherever it does. |
| Undefined behaviour | neither | The frontend does not diagnose runtime UB; the interpreter detects it for testing. The core may assume its absence only where C allows. |

## Tentative definitions

A tentative definition (`int n;` at file scope, with no initialiser) becomes
a definition, with initialiser 0, at the end of its translation unit when
the unit has no other definition of that identifier (C11 6.9.2p2). C11
6.9p5 allows at most one external definition of an identifier in the whole
program. Two translation units that each contain `int n;` therefore have
undefined behaviour in ISO C. The frontend merges the tentative definitions
*within* a translation unit into one definition, and by default (without
`-fcommon`, below) the core emits it as an ordinary zero-initialised
definition in `.bss`, never as a common symbol. Such a program then fails to link with a duplicate-symbol error.
This is also GCC's behaviour since GCC 10, which defaults to
`-fno-common`. The cross-translation-unit tests cover tentative definitions
merged within one file, with `extern` declarations of the object in the
other files (PLAN.md, Testing 5, as amended in #5: no common symbols).

The exception is GCC's `common` attribute (decision 26): an external
tentative definition whose last tentative definition has it, and that is
not weak, thread-local or in a named section, is marked `common`
(`GlobalVar.common`, `docs/AST.md`, *Objects*). The core emits it as a
common symbol (`.comm name, size, align`, with the object's `align`), and
the linker merges it as GCC's objects are merged: several common symbols
of one name are one object of the largest size and alignment, a strong
definition of the name prevails over them, and they prevail over weak
definitions. Without `-fcommon` (below), a tentative definition without
the attribute (or with `nocommon`) stays an ordinary definition, and a `common` object with an
initialiser is an ordinary definition. `--emit=c` writes the attribute,
and the interpreter's linker (`lean-cfront --run a.c b.c`) merges common
symbols the same way.

**`-fcommon`** (#419; `Options.fcommon`, `Env.fcommon`, the CLI's
`-fcommon`, undone by a later `-fno-common`, and a manifest's
`"fcommon":true`; off by default, which keeps everything above). It is
GCC's `-fcommon` (the default before GCC 10, which some programs still
need, as Quake does): every external tentative definition is a common
symbol (`GlobalVar.common`), as if its last tentative definition had the
attribute `common`, with the same exceptions, as gcc14-gcc `-fcommon`
makes them (as a black box: `tests/staticdata/fcommon.c`, compared with
it). Common: `int n;`, `const int c;` (not in a read-only section),
`_Alignas`, `aligned`, a visibility, `used`, an array of unknown size
(completed to one element, with the warning), a later-completed array or
structure, a tentative definition before or after an `extern` declaration
of it (at file or block scope), and a last tentative definition whose own
`common` or `nocommon` GCC ignores (after the other on an earlier
declaration). Not common: a definition with an initialiser (`= 0`
included) or after one, `static` and block-scope `static` objects, `weak`
(at any declaration), `section(...)` (at any declaration), a thread-local
object (an ordinary `.tbss` definition, where the attribute `common` on
it is still `unsupported.attribute`), and an object whose last tentative
definition has `nocommon` (`GlobalVar.nocommon`; an earlier one, or an
`extern` declaration, does not count). An alias of a common symbol is then
`decl.alias-common`, as GCC's assembler rejects it, so a tentative
definition that an alias targets needs `nocommon` (or an initialiser); two
tentative definitions that are one symbol through assembler names, and a
common symbol that another declaration of its symbol makes weak, are
`unsupported.common-symbol`; and `retain` and `noinit` on an object
(which the frontend otherwise ignores, with a warning, and to which GCC
gives a section of its own) are `unsupported.attribute`. Two translation units that each have `int
n;` then link into one object (`lean-cfront -fcommon --run a.c b.c`), as
with GCC's `-fcommon`. `--emit=c` writes `common` on each common symbol's
tentative definition and `nocommon` on each `nocommon` one, so its output
means the same to GCC with and without `-fcommon`.

## Empty parameter lists

Before C23, a function declarator with `()` is an empty identifier list:
the function has no prototype (C17 6.7.6.3p14), and a call of it with
arguments is not a constraint violation, even when the function is defined
with `()`; a call whose promoted arguments do not match the parameters of
the definition (none, for one with `()`) is undefined behaviour if it runs
(6.5.2.2p6). In C23 `()` is `(void)` (C23 6.7.6.3p13).

**`--empty-params-as-void`** (#430, #460; `Options.emptyParamsAsVoid`,
`Env.emptyParamsAsVoid`, the CLI's `--empty-params-as-void`, and a
manifest's `"emptyParamsAsVoid":true`; off by default; advertised by the
frontend capability `empty-ident-list-as-void`, *How the core consumes the
frontend* above). The option only refuses programs: it never changes which
other program is accepted, nor what an accepted one means. A call with one
or more arguments is the error `expr.call-args` when its callee designates
a function whose definition in the translation unit has `()` as its own
parameter list (`void f() { ... }`: an empty identifier list, as C23
6.7.6.3p13 makes `(void)`), wherever the call is: before the definition
(through an earlier `void f();` or an implicit declaration, refused at the
end of the translation unit), in its body, after it, and in operands that
are not evaluated (`sizeof`, `typeof`, a `_Generic` controlling
expression), and whatever declaration the call sees (GCC accepts `int
abs() { ... } int abs(int);`, after which `abs(1)` is refused all the
same). When a `gnu_inline` definition is replaced, the last definition
counts. The callee designates the function through parentheses, a
generic selection, `&` and `*` (and the implicit conversion of a pointer
to a qualified function type): `f(1)`, `(f)(1)`, `(&f)(1)` and `(*f)(1)`
are refused. A call through a pointer object (`void (*p)() = f; p(1);`),
a cast, a conditional or a comma expression is not traced, and is
accepted, exactly as without the option; so is a call with no arguments.
In C17 these calls are undefined behaviour if they run (6.5.2.2p6), so
refusing them changes no defined behaviour. The definition's type is not
changed: it stays C17's `()`, without a prototype, in the AST and in
typing, so compatibility, composite types, `_Generic`,
`__builtin_types_compatible_p`, `typeof` and the conditional operator
behave exactly as without the option (`_Generic(&f, void (*)(int): 1,
default: 0)` is 1, as with GCC, since `void ()` is compatible with
`void (int)`, 6.7.6.3p15). A program without such a call has the same
AST, diagnostics and `--emit=c` output, byte for byte, with and without
the option. The ABI is unchanged too (no parameters either way). A
declaration that is not a definition (`void f();`), the `()` of a
function type that the definition's declarator returns or takes (`int
(*g())() { ... }`: `g()(1)` is accepted, `g(1)` is not), a type name, and
a definition with an identifier list (`int h(a) int a; { ... }`) refuse
nothing. In the C23 dialects `()` is `(void)` anyway, and the option
changes nothing.

**Libc builtins.** `__builtin_memset`, `__builtin_strlen` and the other
libc string and memory builtins (`docs/AST.md`, *Builtins*) are ordinary
calls of the libc functions `memset`, `strlen`, ..., declared with GCC's
prototypes, so the core links them as any other external call.

## Warning options

**Options** (#473; `Options.warnings`, `Env.warnings`, the CLI's
`-Werror=NAME`, `-Wno-error=NAME`, `-WNAME` and `-Wno-NAME`, and a
manifest's or record's `"warnings"`, an array of the options as written,
in order, present only when there are some; advertised by the frontend
capability `warning-options`, *How the core consumes the frontend* above).
They are processed in order, as GCC 14 processes them (black-box tests of
`gcc14-gcc`): each warning name has a state, whether it is enabled and
whether `-Werror=NAME` or `-Wno-error=NAME` came last. `-WNAME` enables
it; `-Wno-NAME` disables it, and keeps the classification
(`-Werror=NAME -Wno-NAME -WNAME` is an error); `-Werror=NAME` enables it
and makes it an error; `-Wno-error=NAME` makes it a warning, and does not
enable it. Either classification overrides `-fpermissive`, in any order.
Without one, a default error (below) is an error unless `-fpermissive` is
given, and a warning is a warning. `-w`, and a system header, suppress a
diagnostic unless it is an error both without the options and with them:
`-w -Werror=pointer-sign` and `-w -Werror=deprecated-declarations` report
nothing, `-w -Werror=int-conversion` is an error, and `-w -fpermissive
-Werror=int-conversion` reports nothing, as with GCC 14.
`-Werror-implicit-function-declaration` is `-Werror=implicit-function-declaration`.

**Supported names**, listed with the diagnostics each controls by
`lean-cfront --warning-names` (one per line, the name first;
`LeanCFrontend.warningNamesText`):

| name | diagnostics | which ones |
|---|---|---|
| `implicit-function-declaration` | `decl.implicit-function` | the implicit declaration of a called function (an error by default) |
| `implicit-int` | `decl.implicit-int` | a declaration without a type specifier, and a K&R parameter without a declaration (an error by default) |
| `int-conversion` | `conv.int-to-pointer`, `conv.pointer-to-int` | assignment, initialisation, argument passing and `return` between a pointer and an integer of a type other than `_Bool` or an enumerated type, a conditional with a pointer operand and an integer one, and `+=`-style compound assignment of a pointer to such an integer (an error by default) |
| `incompatible-pointer-types` | `conv.incompatible-pointer` | assignment-like conversions and conditionals between incompatible pointer types (a conditional's result then has type `void *`, qualified with both operands' qualifiers), but between `void *` and a pointer to a function in ISO C, which GCC diagnoses under `-Wpedantic` and the frontend rejects whatever the options (an error by default) |
| `pointer-sign` | `conv.char-pointer-sign`, `conv.incompatible-pointer` | conversions between pointers to character types of different signedness (a warning by default), and between pointers to other integer types, atomic or not, that differ only in signedness (`int *` to `unsigned *`, `_Atomic int *` to `_Atomic unsigned *`), the latter also controlled by `incompatible-pointer-types` (an error if either makes it one) |
| `deprecated-declarations` | `warn.deprecated` | the uses of deprecated entities (below; a warning by default) |

The four default errors behave as GCC 14's, with and without
`-fpermissive`, on the cases tested (a black-box comparison over every
ordering of up to three of `-Werror=NAME`, `-Wno-error=NAME`, `-WNAME`,
`-Wno-NAME`, `-fpermissive` and `-w`). Known differences, all where the
frontend rejects what GCC 14 accepts: it warns about `pointer-sign`
conversions of character pointers by default, which GCC 14 diagnoses only
with `-Wpointer-sign`, `-Wall` or `-Wpedantic`; it rejects a conversion
between pointers to integer types that differ only in signedness, which
GCC 14 accepts silently; it rejects some implicit declarations GCC accepts
(an unknown `__builtin_*` name, `unsupported.builtin`). `#pragma GCC
diagnostic` does not change the frontend's diagnostics; `#pragma GCC
diagnostic error "-WNAME"` for a supported name (also spelt as adjacent
string literals) is refused (`unsupported.pragma`), since it would make
GCC reject what the frontend accepts. GCC's umbrella options do not change these names in the
frontend, as they do not in GCC (`-Wall` and `-Wpedantic` only enable
`pointer-sign`, a warning), except `-Wno-all` and `-Wno-implicit`, which
are refused (below).

**deprecated-declarations** (`warn.deprecated`, "'NAME' is deprecated",
or "'NAME' is deprecated: MESSAGE", with the note "declared here" but for a
typedef name; "type is deprecated" for a structure, union or enumeration
without a tag). An entity is deprecated by GNU `__attribute__((deprecated))`
or `deprecated(MESSAGE)` (also `[[gnu::deprecated]]`), or C23
`[[deprecated]]` or `[[deprecated(MESSAGE)]]`, on its declaration, from
there on: a declaration that makes it deprecated, or declares it again,
keeps it deprecated, the message being the last given; the declarations of
an entity with linkage share it, in any scope. As GCC 14, the frontend
warns about each use of a deprecated object, function, parameter or
enumeration constant, evaluated or not (`sizeof`, `typeof`, an unselected
`_Generic` association, a case label), also inside the deprecated
function's own body; about each use of a deprecated member (`.`, `->`,
`offsetof`), not in a designated initialiser; and about each declarator
whose specifiers name a deprecated typedef name, or a structure, union or
enumeration deprecated by its definition (with the attribute before the
tag or after the closing brace), once per declarator, parameter, member and
type name. A typedef name for a deprecated tag is not a use of the tag. A
declaration (not a definition, a member or a parameter) that is deprecated
itself, by an attribute among the specifiers, before the declarator or
after it, does not warn about its specifiers; a C23 `[[deprecated]]` after
the identifier does not prevent the warning. The attributes GCC 14 ignores
are ignored, with its warning "'deprecated' attribute ignored"
(`attr.ignored`) where it gives one: a C23 `[[deprecated]]` after the type
specifiers, after a closing brace, or on a pointer, array or function
declarator, and a forward declaration's (`struct
__attribute__((deprecated)) S;`). A GNU `deprecated` on a pointer
declarator (`int * __attribute__((deprecated)) p;`), which makes GCC 14
deprecate the pointer type, is not modelled: it is ignored with
`attr.ignored`, and refused (`unsupported.attribute`) with
`-Werror=deprecated-declarations`, where a use of the type would be an
error. `#pragma GCC diagnostic ignored "-Wdeprecated-declarations"` is not
honoured (the frontend warns where GCC does not).

**Refusals.** GCC's other warning options are refused
(`option.unsupported-warning`) or accepted and ignored, as follows, so
that the options never make the frontend accept a program GCC 14 rejects
with them. GCC's names are those of `gcc14-gcc -Q --help=warnings`,
recorded in `LeanCFrontend/GccWarningNames.lean` by
`scripts/gcc-warning-names.sh` (names and the forms of their values only;
the names marked as for other languages are not C's).

- `-Werror=NAME` for a C warning name not listed above, with or without a
  value (`-Werror=format`, `-Werror=format=2`), is refused: the frontend
  does not give that warning. For a name GCC knows only for other
  languages (`-Werror=abi-tag`), GCC accepts it and it does nothing in C:
  accepted. A name GCC does not know is an error, as in GCC
  (`option.unknown-warning`, "'-Werror=foo': no option '-Wfoo'"); so is a
  Clang-only name (`-Werror=unknown-warning-option`), and `-Werror=` alone.
- Bare `-Werror` is refused: it makes every warning an error, and the
  frontend gives only some of GCC's warnings. `-Wno-error` is accepted (it
  changes nothing). `-pedantic-errors` is refused: it makes every pedantic
  warning an error, and the frontend does not give GCC's pedantic warnings
  (it rejects some of the programs, and accepts others silently).
- `-Wno-error=NAME` and `-Wno-NAME` for another name GCC knows only make
  GCC 14 accept more, or warn less, and are accepted and ignored, but for
  those that make GCC accept what the frontend always rejects:
  `-Wno-return-mismatch`, `-Wno-declaration-missing-parameter-type` and
  their `-Wno-error=` forms (GCC 14 errors by default that the frontend
  gives whatever the options, `stmt.return-value` and
  `decl.identifier-list`), and `-Wno-all` and `-Wno-implicit`, which
  disable `implicit-function-declaration` and `implicit-int` where no
  option names them. These are refused. `-Wno-NAME` for a name GCC does
  not know is accepted silently, as GCC accepts it; the forms GCC rejects
  (`-Wno-format=2`, `-Wno-larger-than-`,
  `-Wno-error-implicit-function-declaration`) are errors
  (`option.unknown-warning`), and so is `-Wno-error=NAME` for a name GCC
  does not know.
- `-WNAME` for another name only adds warnings in GCC (and the umbrella
  options, `-Wall`, `-Wextra`, `-W`, change only `pointer-sign`, a
  warning): accepted and ignored. A value is checked as GCC checks it
  (`-Wformat=2` is accepted, `-Wformat=9` is an error); a value the
  frontend cannot check is refused (`-Wbidi-chars=any`, a size with a
  unit, `-Wlarger-than=1kB`). `-Wsystem-headers` is refused: it reports
  warnings in system headers, and so their `-Werror=NAME` errors, where
  the frontend reports none. `-Wfoo` for a name GCC does not know is an
  error (`option.unknown-warning`).

The CLI reports the refusals before it reads any input, in every mode
that reads C (`-E` included), as GCC checks its options first; through
`Options` and `Env` they are errors of the elaboration, before anything
is elaborated. `-Wa,`, `-Wl,` and `-Wp,` are not
warning options (the CLI rejects them as unknown options).

## Integration fixture

The fixtures are programs of two translation units, `a.c` and `b.c`, in
the directories of `tests/integration/`. Running them through the core,
then GCC's assembler and linker, is a gate on `lean-verified-c-compiler`'s
milestones, not on this repository's (PLAN.md, *Integration with the
compiler core*); no stand-in core is built here. For each fixture this
repository supplies:

- the sources, `tests/integration/<fixture>/a.c` and `b.c`;
- the hand-built elaborated AST of each unit, for `x86_64-linux`, as Lean
  values in `LeanCFrontend.Integration.Fixture` (`stage1` to `stage4`: arrays of
  file name and `LeanCFrontend.Ast.Program`). The module imports only the AST
  types, so a core can consume the fixture without calling the elaborator.
  Source positions are positions in the files (line and column from 1, and
  the byte offset in the file's text, `docs/AST.md`, *Source positions*);
- the expected observations, `tests/integration/<fixture>/expected`: the
  results a correct build may give, each a line `exit N` and a line with
  the program's standard output as a double-quoted string, with `\n`,
  `\t`, `\\`, `\"` and `\xHH` escapes (the format of
  `tests/interp/progs/*.expect`).

The tests here (`tests/LeanCFrontendTests/Integration.lean` and
`tests/integration/run.sh`) check that each hand-built AST passes the
checker; that the elaborator produces exactly it from the file (lexed
without preprocessing, the files having no directives) and, through the
whole pipeline, the same declarations, tables and static data under the
normalisation of `--emit=decls`; that the units, linked by `LeanCFrontend.Link.link`, give the expected
observations in the interpreter, with GCC, and through the `--emit=c` round
trip (on x86-64, and, for the fixtures without a `targets` file that
excludes it, on AArch64 under `qemu-aarch64` from `tests/aarch64/run.sh`).

The first fixture, `tests/integration/fixture` (`stage1`), is for the
core's skeleton: an external call and initialised data.

```c
/* tests/integration/fixture/a.c */
extern int counter;
int add(int, int);
int main(void) { return add(counter, 2) == 42 ? 0 : 1; }

/* tests/integration/fixture/b.c */
int counter = 40;
int add(int a, int b) { return a + b; }
```

The fixture grows with the milestones in further stages, so that each core
milestone can take the stage it supports. The second,
`tests/integration/fixture-m9` (`stage2`), has the interface facts of
milestones 4, 5 and 9 that cross a translation-unit boundary: a call into
libc (`puts`), a string literal (an anonymous read-only global with a fresh
name), static pointers (to the literal, and to an element of an object
with internal linkage: a symbol plus an offset), a function with internal
linkage, `double` arithmetic, constants and conversions, a thread-local
object defined in one unit and used in the other (no TLS model requested,
so the core chooses it), and an atomic object, a merged tentative
definition, updated by an atomic read-modify-write and an atomic load in
the other unit. The third, `tests/integration/fixture-m10` (`stage3`), has
a variable length array, its bound, allocation and frees, and a runtime
`sizeof` (milestone 10), in a function called from the other unit. The
fourth, `tests/integration/fixture-m13` (`stage4`), has an extended `asm`
statement with a register output and input (milestone 13); its template is
x86-64 assembly, so its `targets` file lists `x86_64-linux` only, and the
interpreter, which does not execute assembly, reports it as `unsupported
asm` (its expected observations are those of a correct build). Complex
arguments and return values join the fixture once the core's complex slice
exists.

## Diagnostics

With `--diagnostics=text` (the default), each diagnostic is written to
standard error as `file:line:col: severity: message [id]`, followed by its
notes, one per line.

With `--diagnostics=json`, each diagnostic is written to standard error as
one line holding one JSON object (JSON Lines), described by the JSON Schema
`docs/diagnostics.schema.json`. Its members, in this order:

| key | value |
|---|---|
| `format` | `"cfrontend/diagnostic"` |
| `version` | `1`; a consumer must refuse other versions |
| `id` | the stable identifier, for example `"decl.array-size-negative"`. Identifiers never change meaning; tests assert them, never the message |
| `severity` | `"error"`, `"warning"` or `"note"` |
| `message` | the message, as in the text form |
| `range` | `null` (no location), or `{"start":P,"end":P}`, where `end` is the position of the last character, and `P` is `{"file":S,"line":N,"col":N}` |
| `notes` | array of `{"message":S,"range":R}` |
| `expansion` | the chain of macro expansions the diagnostic arose in, innermost first: array of `{"macro":S,"range":R}`, the macro's name and where it was expanded |

Lines and columns are 1-based, and columns count bytes (docs/AST.md,
*Source positions*), as GCC 14's `-fdiagnostics-column-unit=byte`, not its
default display columns (docs/PREPROCESSING.md, *Differences from GCC*;
#642). A column of 0 means the column is unknown
(a host-compiler diagnostic that gives only a line). With the external
preprocessor, columns are columns in the preprocessed text, and
`expansion` is always empty: only the built-in preprocessor (milestone 11,
the default) records expansions. With it, the chain is also given as notes
("in expansion of macro 'M'", or "in an argument of macro 'M'" for a token
from a macro argument), the form the text output shows. Warnings are omitted under `-w`, as in the text form.
The exit status does not depend on the format.

A program that lexes and parses preprocessed text itself, rather than
through an entry point above, gets the same places from the built-in
preprocessor's provenance (`InternalCpp.Result.provenance`, recorded with
`Config.track`):

```lean
def Syntax.parseTextFull (d : Dialect) (file text : String) (x86 : Bool := false) :
    Syntax.TranslationUnit × Array Diagnostic × Std.HashSet String
def Syntax.parseTextFullWithProvenance (d : Dialect) (file text : String)
    (prov? : Option InternalCpp.Provenance) (x86 : Bool := false) :
    Syntax.TranslationUnit × Array Diagnostic × Std.HashSet String
theorem parseTextFullWithProvenance_none (d : Dialect) (file text : String) (x86 : Bool) :
    Syntax.parseTextFullWithProvenance d file text none x86 = Syntax.parseTextFull d file text x86
```

Both return the tree, the lexer's and parser's diagnostics and the files
that line markers flag as system headers. `Syntax.parseTextFull` (in
`LeanCFrontend.Syntax.Parser`) gives columns in the text. With a
provenance (`LeanCFrontend.Frontend`), each token has its exact place, as
in the frontend's own run: that of its spelling in the file, across line
splices and trigraphs, or that of the outermost macro name for a token
produced by macro replacement; and a diagnostic there has the expansion
notes and chain (#625). With a provenance, too, the escapes of a literal
from a macro are read with the rules of the place where the macro is used,
as GCC 14 reads them (a system header's or the program's, #628;
docs/DIALECTS.md, *Escape sequences*), and a diagnostic about an escape
in a literal from a function-like macro's invocation is where GCC 14
reports it, at the closing `)` of the outermost invocation (#634;
`Syntax.Token.litAt`; in `#if`, the latest one read when the constant is
produced, #642), and one about a pp-number or a stray character spelled
in a macro's arguments is where it is written, when that is in the
presumed file of the outermost invocation (#642;
`InternalCpp.Provenance.written`; a `#line` naming another file between
the arguments leaves it at the macro name); without it, both follow the text: a literal is
read with the rules of the place its line markers give the token where
its diagnostics are, as GCC 14 reads its own preprocessed output. The built-in preprocessor writes each
token on its own presumed line (a token right after a spliced literal
too, #628), so both give each token its line.

For example:

```json
{"format":"cfrontend/diagnostic","version":1,"id":"cpp.error","severity":"error","message":"#error FOO is not defined","range":{"start":{"file":"needfoo.c","line":2,"col":2},"end":{"file":"needfoo.c","line":2,"col":2}},"notes":[],"expansion":[]}
```

A usage error, a command line `lean-cfront` refuses before reading any
input, is a diagnostic like the others, with severity `error`, no range
(`null`), and the exit status 1 in either format. Its identifier says what
was refused:

| id | the command line |
|---|---|
| `cli.unknown-option` | names an option `lean-cfront` does not have (`--bogus`) |
| `cli.missing-argument` | ends with an option that takes a value (`-o`) |
| `cli.bad-value` | gives an option a value it does not take (`-std=c89`, `--target=vax`, `--fuel x`, `--reject=bogus`) |
| `cli.conflict` | combines options that do not go together (`--erase-enums` with `--emit=c`, `-mlong-double-64` with `--target=aarch64-linux`, `--decode-json` with `--emit=c`) |
| `cli.input-count` | does not give the one input file the output needs (none, or several but for `--run`, `--emit=json` and `--emit=json-roundtrip`, which link them) |
| `cli.output-is-input` | names an input file as the output (`-o`), by its name or a link to it; the input is not written |

All but `cli.output-is-input` have the note `run 'lean-cfront --help' for
usage`. An error in the command line is found before the rest of it is
read, so `--diagnostics=json` selects the format wherever it is on the
command line (the last of `--diagnostics=text` and `--diagnostics=json`
wins, and the value of an option, as in `-o --diagnostics=json`, is not
one). A refused warning option (*Warning options*) is reported as
before, with its own identifiers. For example:

```json
{"format":"cfrontend/diagnostic","version":1,"id":"cli.unknown-option","severity":"error","message":"unknown option '--bogus'","range":null,"notes":[{"message":"run 'lean-cfront --help' for usage","range":null}],"expansion":[]}
```

`tests/json/run.sh` validates the JSON diagnostics of every must-fail test
against the schema and checks that each carries its expected identifier;
`tests/cli/run.sh` does the same for the usage errors.
