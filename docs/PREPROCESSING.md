# Preprocessing

`lean-cfront` has two preprocessors, which must agree:

- `--cpp=external` (the default until milestone 11) runs the host C
  compiler's preprocessor (`cc -E`, GCC or Clang) with the command line
  described here;
- `--cpp=internal` is the built-in preprocessor (milestone 11), described in
  *The built-in preprocessor* below. It starts from exactly the same
  predefined macros and include search list. It is not yet the default.

## The external command line

The command is built by `LeanCFrontend.ExternalCpp.cppArgs`
(`LeanCFrontend/Preprocess/External.lean`). `lean-cfront --print-cpp-command
[options] file.c` prints it, shell-quoted, exactly as it is run, including
its environment (the `tests/cli/run.sh` test runs the printed command and
checks that it behaves as the frontend does). `lean-cfront -E file.c` runs
it and writes the preprocessed text. In order, the words are:

| Words | Purpose |
|---|---|
| `env -u LANG -u LANGUAGE -u CPATH -u C_INCLUDE_PATH -u CPLUS_INCLUDE_PATH -u OBJC_INCLUDE_PATH LC_ALL=C` | the environment of every host-compiler process, probes included: the C locale, so that messages are in English with ASCII quotes and can be parsed whatever the user's locale, and none of the include-path variables, whose directories are passed explicitly instead (below) |
| `CC` | the host compiler (`--cc=CC`, default `cc`). In the printed command, a `CC` that contains `=` is preceded by `sh -c 'exec "$@"' sh`, because `env` would take it for an assignment |
| `-E -x c` | preprocess only, as C |
| `-std=c11` … `-std=gnu23` | the selected dialect. For C23 this is `-std=c23`/`-std=gnu23` when the host accepts it (GCC 15 does; GCC 11 and 13 and Clang 15 do not), and otherwise `-std=c2x`/`-std=gnu2x` |
| `-undef` | the host compiler predefines no system-specific or GCC-specific macros; only the standard ones (`__STDC__`, `__STDC_HOSTED__`, `__STDC_VERSION__`, `__STDC_UTF_16__`, `__STDC_UTF_32__`, `__FILE__`, `__LINE__`, `__DATE__`, `__TIME__` and the like) remain, and Clang also keeps `__FLT_EVAL_METHOD__` |
| `-nostdinc` | no implicit include path, and no implicit pre-inclusion of glibc's `stdc-predef.h` (its macros are among the predefined macros below) |
| `-fno-diagnostics-show-caret` (GCC), `-fno-caret-diagnostics` (Clang) | no source excerpts in diagnostics, so that only diagnostic lines remain to be parsed |
| `-isystem DIR` … | the directories of `C_INCLUDE_PATH`, in order (see *Include-path variables*) |
| `-isystem DIR` | the directory of the frontend's own headers (see *The frontend's headers*) |
| `-isystem DIR` … | the host compiler's own `#include <...>` search list, in its order, as probed (below) |
| `-DNAME=BODY` … | the standard macros whose host value differs from this frontend's (see *Standard macros*), then the predefined macros, from `predefinedMacros` (`LeanCFrontend/Preprocess/Predefined.lean`), except those the host already defines identically under `-undef` |
| `-U_FORTIFY_SOURCE` | no fortification wrappers, whatever a distribution's defaults are |
| `-I DIR` … | the user's `-I` options, in order, each as two words, so that an empty operand is kept |
| `-I DIR` … | the directories of `CPATH`, in order |
| `-DNAME[=BODY]`, `-UNAME` … | the user's `-D` and `-U` options, in command-line order, after the predefined macros (so the user can override or remove any of them); an empty operand is passed as a separate word |
| `-include FILE` … | the user's `-include` options, in order |
| `file.c` | the input; the output goes to standard output. `-` is the frontend's standard input, which is passed on to the host preprocessor; its locations are reported as `<stdin>` |

Operands that start with `@` or `-` (the input, `-I` directories,
`-include` files and the include-path directories) are passed as `./@...`
and `./-...`, so the host driver reads them neither as `@file` response
files nor as options (a `CPATH` entry `-` is the directory `-`, as for GCC
itself, not the obsolete `-I-`). The input `-` alone is the standard input.

The search order for `#include "..."` is the directory of the including
file, then the `-I` directories, then the `-isystem` directories. For
`#include <...>` it is the `-I` directories, then the `-isystem`
directories. `#include_next` works as in the host compiler. Headers found
through an `-isystem` directory are system headers (flag `3` in line
markers).

### Include-path variables

GCC and Clang read `CPATH` and `C_INCLUDE_PATH` from the environment (GCC
manual, *Environment Variables*). The frontend removes them, and
`CPLUS_INCLUDE_PATH` and `OBJC_INCLUDE_PATH`, from the environment of the
host compiler, both for the probes and for preprocessing, so that the
probed search list is the compiler's own. It then passes their directories
explicitly, with GCC's documented semantics:

- `CPATH` directories are searched as if given with `-I`, after the `-I`
  options of the command line;
- `C_INCLUDE_PATH` directories are searched as if given with `-isystem`,
  before the compiler's default system directories;
- elements are separated by `:`, and an empty element means the current
  directory (`.`); an empty value adds nothing.

`--print-cpp-env` lists them as `cpath-dir` and `c-include-path-dir`.

### Standard macros

The standard macros `__STDC__` (1), `__STDC_HOSTED__` (1),
`__STDC_VERSION__`, `__STDC_UTF_16__` (1) and `__STDC_UTF_32__` (1)
(`standardMacros` in `Predefined.lean`) must have this frontend's values:
`__STDC_VERSION__` is `201112L`, `201710L` or `202311L` for C11, C17 and
C23. The host keeps them under `-undef`, so the probe (below) reads the
host's values for the chosen `-std=` flag. Where the host's value differs,
the command line redefines the macro. In practice this happens only for
`__STDC_VERSION__` in C23 modes on hosts that need `-std=c2x`: GCC 11, GCC
13 and Clang 15, for example, use `202000L` there, while GCC 15 with
`-std=c23` gives `202311L` and needs no redefinition.

- With GCC the redefinition is a `-D` alone. GCC then prints
  `<command-line>: warning: "__STDC_VERSION__" redefined` (GCC 15 quotes
  the name as `'__STDC_VERSION__'`) followed by `<built-in>: note: this is
  the location of the previous definition`. The frontend removes exactly
  that two-line pair, and only for the macros it redefines on purpose; any
  other redefinition warning, for example for a user `-D`, is reported.
  Running the printed command directly shows the pair.
- With Clang it is `-U` and then `-D`, which Clang accepts silently.

The same mechanism covers predefined macros that the host keeps under
`-undef`: one defined identically is not passed again (Clang 15 keeps
`__FLT_EVAL_METHOD__` as 0, and warns if it is redefined or undefined), and
one defined differently is redefined as above.

## The probed environment

Before preprocessing, the frontend probes the host compiler (`--cc=CC`,
default `cc`), with the environment above, and records:

| Fact | Probe |
|---|---|
| compiler and version | `CC --version` (first line) |
| family and major version | `CC -dM -E -x c /dev/null`: Clang if it defines `__clang__` (major version `__clang_major__`), otherwise GCC (`__GNUC__`) |
| target triple | `CC -dumpmachine` |
| sysroot | `CC -print-sysroot`; Clang does not support it, and the sysroot is then recorded as not reported |
| builtin header directory | `CC -print-file-name=include` |
| `#include <...>` search list | `CC -E -v -x c /dev/null`, between `#include <...> search starts here:` and `End of search list.` |
| the frontend's header directory | written by the frontend itself (see *The frontend's headers*) |
| `-std=` flag | the first of the candidate flags for the dialect that `CC -std=... -E -x c /dev/null` accepts |
| macros kept under `-undef` | `CC -E -P -x c -std=... -undef -nostdinc -` on a generated file that prints, for each standard and predefined macro that is defined, its name and its stringised expansion |

`lean-cfront --print-cpp-env` prints these facts (except the macros). The
frontend refuses to run unless:

- the triple starts with the target's architecture (`x86_64` for
  `--target=x86_64-linux`) and names Linux;
- the host's own predefined macros (the second probe, without `-undef`)
  agree with the target on the ABI: `__x86_64__`, `__linux__`, `__LP64__`,
  `_LP64`, `__ILP32__`, `_ILP32`, `__CHAR_BIT__`, `__CHAR_UNSIGNED__`, the
  `__SIZEOF_*__` macros of the scalar types, `size_t`, `ptrdiff_t`,
  `wchar_t` and `wint_t`, `__SIZE_TYPE__`, `__PTRDIFF_TYPE__`,
  `__WCHAR_TYPE__`, `__BYTE_ORDER__` and `__LDBL_MANT_DIG__` (64: the x87
  extended format of `long double`, not only its size) must each be
  defined with the same body as in this frontend's list, or be undefined in
  both. This rejects, for example, a compiler wrapper that adds `-mx32`,
  `-m32`, `-mlong-double-64`, `-mlong-double-128` or `-funsigned-char`,
  whose headers would describe another ABI.

A failure of the probe (diagnostic `cpp.probe`) or of these checks
(`cpp.target`) is reported like any other diagnostic, in the format that
`--diagnostics=` selects. The library enforces the same checks:
`ExternalCpp.checkTarget` is the only way to obtain an
`ExternalCpp.CheckedEnv` (its constructor is private), and
`ExternalCpp.run`, `preprocessFile` and `parseFile` take a `CheckedEnv`,
not a bare probed `CppEnv`, and reject one checked for a target other than
that of their options (`tests/LeanCFrontendTests/CheckedEnv.lean` checks at
compile time that nothing else is accepted).

`--print-cpp-command` and `--print-cpp-env` describe the external
preprocessor, also under `--cpp=internal`.

The feature-test macros are whatever the user passes with `-D`; the
frontend defines none (glibc then selects its defaults, `_DEFAULT_SOURCE`
in GNU dialects and strict ISO in the others, keyed on `__STRICT_ANSI__`).

### The CI environment

CI runs on `ubuntu-latest`, as PLAN.md requires. Its preprocessing
environment is recorded in `tests/ci/cpp-env.expected`: compiler `cc`, with
the full version line `cc (Ubuntu 15.2.0-16ubuntu1) 15.2.0` (so a new GCC
release or package revision also fails the check), GCC 15, triple `x86_64-linux-gnu`, empty sysroot, builtin
headers in `/usr/lib/gcc/x86_64-linux-gnu/15/include`, and the system
include directories `/usr/lib/gcc/x86_64-linux-gnu/15/include`,
`/usr/local/include`, `/usr/include/x86_64-linux-gnu` and `/usr/include`
(the `ubuntu-26.04` runner image). The file also pins the exact versions
(from `dpkg-query`) of `gcc` and `libc6-dev`, and of every package that owns
the compiler driver, its `cc1`, or a header that the standard headers read
through the frontend in any dialect: `cpp-15-x86-64-linux-gnu`,
`gcc-15-x86-64-linux-gnu` and `libgcc-15-dev` 15.2.0-16ubuntu1, `gcc`
4:15.2.0-5ubuntu1, `libc6-dev` 2.43-2ubuntu2.8 and `linux-libc-dev`
7.0.0-48.48. `tests/cli/ci-env.sh`, part of the test suite, compares the
`--print-cpp-env` output and those versions with that file when `CI=true`,
so a change of runner image, or an update of any of those packages (which
can change the preprocessed tokens without changing the compiler's version
line), fails CI loudly; the file is then updated deliberately, together with
this paragraph.

## Diagnostics from the host

Only diagnostic lines of the host's stderr become diagnostics, recognised in
this order:

- `program: severity: message`, where `program` is a driver name (`cc1`,
  `cc`, `gcc`, `collect2`, `<command-line>`, `<built-in>`, any single word
  containing `gcc` or `clang`, or the base name of the host compiler), and
  a bare `severity: message`. These have no location; the program is kept
  in the message. They come first so that a message that itself contains
  `file:line: severity:` keeps its severity: an `-I` operand that is a
  regular file named `x:3: error: y` gives `cc1: warning: x:3: error: y:
  not a directory`, which is a warning;
- `file:line:col: severity: message` and `file:line: severity: message`,
  with the location kept. The location is the longest prefix that ends in
  `:line:col` (or `:line`) before a severity, so file names may contain
  `: ` and may start with a space (both compilers print a relative name
  such as ` leading.c` verbatim), and severity words inside the message do
  not matter. A source-excerpt line (`   62 | ...`) is never a location;
- `program: severity: message` for any other single word `program`,
  without a location.

The message may be empty: Clang prints `f.c:1:2: error:` for a bare
`#error`. A located diagnostic is recognised before a bare `severity:
message`, so a file name that starts with a severity word keeps its
location: after `#line 20 "warning: generated.c"`, `#error x` gives
`warning: generated.c:20:2: error: #error x`, an error at that location.

With `-w`, warnings are not printed, and neither are the notes that
follow a warning (GCC follows its redefinition warning with `note: this is
the location of the previous definition`); notes that follow an error are
printed.

### The size of the preprocessed text

The frontend reads at most `--max-preprocessed-size=BYTES` (default 64 MiB)
of preprocessed text. Beyond that it kills the host preprocessor (which
runs in a process group of its own, so that GCC's `cc1` is killed with its
driver) and reports `cpp.output-limit`, instead of holding an unbounded text
in memory. The limit applies to the output: a single line whose expansion
is enormous is built by the host preprocessor in its own memory before any
of it is written.

The severities are `error` and `fatal error` (`cpp.error`), `warning`
(`cpp.warning`) and `note` (`cpp.note`). Context lines (`In file included
from`, `N warnings generated.`) are not diagnostics. If the host prints
something but no diagnostic line, the whole output is reported as one
`cpp.output` warning, so nothing is lost.

## Line markers

The frontend reads the host's line markers to recover file names and line
numbers. A line marker is recognised only in the form the host writes it: in
column 1, `# `, a decimal line number, and then the end of the line or a
space and a `"`-quoted file name, optionally followed by flags. A `#` that
comes from macro expansion is never written in column 1 (GCC and Clang
write `#define H #` / `H 123 foo` as ` # 123 foo`), so it is never taken
for a marker.

## Predefined macros

The list is generated from the `Target` record and the dialect; nothing in
it is taken from the host compiler. Groups:

- **This frontend.** `__LEAN_C_FRONTEND__` (1), and
  `__LEAN_C_FRONTEND_MAJOR__`/`_MINOR__`/`_PATCHLEVEL__`.
- **GNU C.** The frontend accepts the GNU dialect of the GCC manual, and
  presents itself as GNU C 4.2.1: `__GNUC__` 4, `__GNUC_MINOR__` 2,
  `__GNUC_PATCHLEVEL__` 1, with `__GNUC_STDC_INLINE__`, `__NO_INLINE__` (no
  `extern inline` bodies from glibc) and `__FINITE_MATH_ONLY__` 0. The old
  version is deliberate: glibc then takes no paths that need newer
  extensions, for example it does not declare `_Float128` (glibc enables it
  on x86-64 from GCC 4.3). `__VERSION__` names the frontend.
- **Dialect.** `__STRICT_ANSI__` in `c11`, `c17` and `c23`. The
  non-reserved `linux` and `unix` only in GNU dialects.
- **Conditional features.** `__STDC_NO_COMPLEX__` always.
  `__STDC_NO_VLA__`, `__STDC_NO_ATOMICS__` and `__STDC_NO_THREADS__` until
  the milestones that implement the features (`Features.current` in
  `LeanCFrontend/Version.lean`).
- **Library conformance.** `__STDC_IEC_559__` 1, `__GCC_IEC_559` 2,
  `__GCC_IEC_559_COMPLEX` 0 and `__STDC_ISO_10646__` 201706L. These are
  what glibc's `stdc-predef.h` gives every program that the host compiler
  compiles normally (it is pre-included unless `-nostdinc` is given, and
  `-nostdinc` suppresses it here), except that complex arithmetic is not
  claimed. `float` and `double` follow IEC 60559 and Annex F for the
  operations this frontend supports; `long double` values are rejected
  with a diagnostic (PLAN.md, *Accepted language*).
- **Target.** Architecture and OS macros from `Target.archMacros`
  (`__x86_64__`, `__amd64__`, the baseline `__MMX__`, `__SSE__`,
  `__SSE2__`, `__FXSR__`, `__SSE_MATH__`, `__SSE2_MATH__`, `__linux__`,
  `__gnu_linux__`, `__unix__`, `__ELF__` and their single-underscore
  forms), `_LP64`/`__LP64__`, `__CHAR_UNSIGNED__` when plain `char` is
  unsigned, `__CHAR_BIT__`, `__BIGGEST_ALIGNMENT__`, byte order, and
  `__USER_LABEL_PREFIX__`/`__REGISTER_PREFIX__` (empty).
- **Types.** `__SIZEOF_*__`, the `__*_MAX__`, `__*_MIN__` and `__*_WIDTH__`
  limits, the `__*_TYPE__` macros for `size_t`, `ptrdiff_t`, `wchar_t`,
  `wint_t`, `intmax_t`, `char16_t`, `char32_t`, `sig_atomic_t`,
  `intptr_t`, and the exact-width, least-width and fast types, and the
  `__INTn_C`/`__UINTn_C`/`__INTMAX_C`/`__UINTMAX_C` constant macros. These
  are what the host compiler's own `<stddef.h>`, `<stdint.h>` and
  `<limits.h>` use, GCC's and Clang's: Clang's `<limits.h>` also uses
  `__LLONG_WIDTH__` (64) and `__BOOL_WIDTH__` (1, the width of `bool`, C23
  5.2.5.3.2; Clang 15 itself uses 8). In C23 dialects, `__CHAR8_TYPE__` is
  `unsigned char` (C23 7.30), for glibc's `<uchar.h>`.
- **Floating types.** The `__FLT_*`, `__DBL_*` and `__LDBL_*` macros used
  by `<float.h>`, `__FLT_RADIX__`, `__FLT_EVAL_METHOD__` 0 and
  `__DECIMAL_DIG__`. Each constant carries its own type's suffix; in
  particular the `__DBL_*` constants are plain `double` constants, where
  GCC writes `((double)VALUEL)`.
- **Atomics.** `__ATOMIC_RELAXED` … `__ATOMIC_SEQ_CST`. From milestone 9,
  also `__GCC_ATOMIC_*_LOCK_FREE` and `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N`
  for the target's lock-free sizes.

Deliberately *not* defined: `__SIZEOF_INT128__` (no `__int128`), the
`_FloatN` macros (`__FLT32_*__`, `__FLT64X_*__`, `__FLT128_*__` and so on),
decimal floating point (`__DEC*`), `__SIZEOF_FLOAT80__`,
`__SIZEOF_FLOAT128__`, CPU features beyond the x86-64 baseline,
`__OPTIMIZE__`, `__PIC__`/`__PIE__`, `__SEG_FS`/`__SEG_GS`,
`__PRAGMA_REDEFINE_EXTNAME`, `__GCC_ASM_FLAG_OUTPUTS__` and the C++
macros.

`tests/cli/predefined.sh` checks every macro defined here against the host
GCC: wherever both define a macro (matched by identifier), the definitions
must be equal, function-like macros up to the names of their parameters
(a mutation self-check makes sure that a changed body is reported and a
renamed parameter is not), except for the
deliberate differences listed in that script (the GNU C version, the
`__DBL_*` spelling, `__GCC_IEC_559_COMPLEX`, `__STDC_ISO_10646__`,
`__BIGGEST_ALIGNMENT__` (16 here; GCC raises it when the host's default
`-march` enables AVX) and the `__*_IS_IEC_60559__` macros (1 here, as C23
specifies; GCC 11 and 12 used 2)), in every dialect. It also checks that
`__STDC_VERSION__` has the standard's value in every dialect, and that a
fixed set of key target and feature macros is present, together with every
macro of `tests/headers/required-macros.txt` for its dialects. That list is
independent of the frontend's: `scripts/required-macros.sh` derives it from
the headers, as a black box, through the frontend's command line. For each
dialect it preprocesses every standard header followed by an expansion of
every macro they define, and lists each reserved name that the host
compiler predefines whose removal (or, if the frontend does not define it,
addition) changes the text, except for deliberate omissions it lists with
their reasons (`__SIZEOF_INT128__`, the `_FloatN` macros, the code
generation macros and so on). The committed list is the union over GCC 11,
13 and 15 and Clang 15. A mutation self-check removes
`-D__FLT_RADIX__=2` from the printed command and makes sure that the
missing macro is reported.

`tests/headers/limits.sh` checks the values: for GCC and (when installed)
Clang, in every dialect, with and without `__STDC_WANT_IEC_60559_BFP_EXT__`,
the standard macros of `<limits.h>`, `<stdint.h>`, `<float.h>` and
`<stdbool.h>` (`INT_MAX`, `LLONG_WIDTH`, `BOOL_WIDTH`, `SIZE_MAX`,
`FLT_RADIX`, `DBL_MAX`, `INT64_C(1)` and the rest) must have the same type
and value through the frontend as natively, and their expansions must not
leave any reserved name undefined. The documented differences are
`BITINT_MAXWIDTH` (no `_BitInt`), `BOOL_WIDTH` with Clang 15 (8 there) and
the `*_IS_IEC_60559` macros with GCC 11 and 12. In C23 dialects on a
host without `-std=c23`, `__STDC_VERSION__` is exempt from the host
comparison, because the host's value is `202000L`.

## Known differences between hosts

- `__has_include`, `__has_attribute`, `__has_builtin` and
  `__has_c_attribute` are evaluated by the host preprocessor, so with
  `--cpp=external` they describe the host compiler, not this frontend. The
  built-in preprocessor answers them for this frontend (see *`__has_*`
  queries*), so code that tests them can take different paths with the two
  preprocessors (SQLite uses `__atomic_load_n` when GCC 15 answers
  `__has_extension(c_atomic)`).
- With `-std=c2x`, GCC 11, GCC 13 and Clang 15 set `__STDC_VERSION__` to
  `202000L`, and they do not accept `-std=c23`. The external
  preprocessor redefines it to `202311L` (see *Standard macros*), and the
  built-in preprocessor uses `202311L`.
- Columns in diagnostics and AST locations are columns in the preprocessed
  text. Line numbers and file names are the original ones, from the line
  markers.

## Header coverage

`tests/headers/run.sh` determines, in every dialect, which C standard
headers the host provides, by running the host compiler on its own on
`#include <h>` for each one. The frontend's `__has_include` must find
exactly that set, and a translation unit including all of them must
preprocess through `lean-cfront -E` without any diagnostic. No header is excluded;
`<tgmath.h>` is the frontend's own (below). The test uses the reference
compiler `CC` (default `cc`) on both sides: the frontend runs with
`--cc="$CC"` (`tests/headers/cc-selection.sh` checks that, with a failing
`cc` on `PATH`).

## The frontend's headers

The frontend supplies its own version of a header where the host's cannot be
preprocessed for it. These headers are part of the frontend
(`LeanCFrontend/Preprocess/Headers.lean`), written from the C standard, and
are written at probe time into
`$XDG_CACHE_HOME/lean-c-frontend/include-VERSION-HASH` (or
`$HOME/.cache/...`), where `HASH` identifies their text; an existing file
with the right text is left alone. A file is written under a temporary name
of its own (the process identifier and 64 random bits) and then renamed, so
concurrent runs, and concurrent library calls in one process, never see a
partial file or rename each other's temporary file. That directory is passed as `-isystem`
after the `C_INCLUDE_PATH` directories and before the host compiler's own
search list (as a compiler's builtin headers are), and is shown as
`frontend-include-dir` by `--print-cpp-env`.

- `<tgmath.h>`. glibc's version cannot be used. It stops with `#error
  "Unsupported combination of types for <tgmath.h>."` unless
  `__HAVE_FLOAT128` equals `__HAVE_FLOAT64X`; on x86-64 glibc's
  `<bits/floatn.h>` sets `__HAVE_FLOAT64X` to 1 unconditionally and
  `__HAVE_FLOAT128` to 1 exactly when `__GNUC_PREREQ (4, 3)`, so every GNU
  C version that gets past the `#error` also makes glibc declare
  `_Float128` (through `__float128` and a `mode` attribute, which PLAN.md
  rejects). Its type-generic macros are also built from `__builtin_tgmath`
  or from `_Complex`, `__real__` and `__builtin_classify_type`, none of
  which this frontend accepts. (Clang, too, ships its own `<tgmath.h>`.)
  The frontend's version implements C11 and C17 7.25 for real arguments,
  with generic selections (C11 6.5.1.1): it includes `<math.h>`, and
  defines the macros of 7.25p4 and 7.25p5, which select the `l` function if
  any argument for a generic parameter is `long double`, otherwise the
  unsuffixed function if any is `double` or of integer type, and otherwise
  the `f` function (7.25p3). Each argument is evaluated once. Because
  `__STDC_NO_COMPLEX__` is defined (no complex types, C11 6.10.8.3), it does
  not include `<complex.h>` and does not define the complex-only macros of
  7.25p6 (`carg`, `cimag`, `conj`, `cproj`, `creal`). The C23 additions to
  `<tgmath.h>` are not in this frontend's C23 subset.

  Each argument for a generic parameter appears exactly twice in the
  expansion: once in the controlling expression of one generic selection
  (through a constant of the type it determines, `0.0F`, `0.0` or `0.0L`,
  so that the usual arithmetic conversions on those constants give the
  type for several arguments), and once in the call. Two is the fewest
  possible in C11 and C17: the controlling expression of a generic
  selection is not evaluated, so the value needs an occurrence of its own,
  and neither standard (nor the GNU extensions this frontend accepts) has a
  declaration whose type is inferred from its initialiser that could hold
  the value instead. A call nested in a generic argument therefore doubles
  its text at each level (seventeen nested `sin` calls give about 17 MB);
  `--max-preprocessed-size` (above) bounds the result.
  `tests/headers/tgmath.sh` checks every macro with every combination of
  `float`, `double`, `long double` and `int` arguments, in every dialect,
  that nesting in a generic argument at most doubles the text per level
  (selecting on each argument separately made it grow threefold in the
  second argument of `pow` and fivefold in the third of `fma`), and that
  seventeen nested `sin` calls stop at a lower size limit with
  `cpp.output-limit`.

## The built-in preprocessor

`--cpp=internal` runs translation phases 1 to 4 (C11 5.1.1.2) in Lean, in
`LeanCFrontend/Preprocess/Internal.lean` and
`LeanCFrontend/Preprocess/Internal/`:

| File | Contents |
|---|---|
| `Token.lean` | preprocessing tokens, with their spelling location, their presumed (output) location and their macro-expansion record |
| `Lex.lean` | phases 1 to 3 |
| `Expr.lean` | `#if` expressions |
| `Features.lean` | the answers to `__has_attribute`, `__has_c_attribute`, `__has_builtin` and `__has_feature` |
| `State.lean` | macros, files, conditionals, limits and the rest of the state |
| `Engine.lean` | directives, macro replacement, built-in macros, `#include`, `#embed`, `_Pragma` |
| `Output.lean` | the preprocessed text |
| `Internal.lean` | the entry points `InternalCpp.run` (for the frontend) and `InternalCpp.preprocessTokens` (the token-level interface) |

It was written from the C standard (C11 and C17 5.1.1.2, 6.4 and 6.10, C23
6.10) and from running GCC and Clang as black boxes; no existing
preprocessor's source was consulted. Where the standard leaves a choice, or
GCC and Clang differ, it follows GCC, the CI host, and the cases are listed
under *Differences* below.

The default stays `--cpp=external`. `tests/cpp/agree.sh` (below) checks
that the two agree.

### Configuration

The built-in preprocessor uses the same facts as the external one: it
probes the host compiler for its `#include <...>` search list (the probe of
*The probed environment*) and takes the `-I` and `-isystem` directories
from exactly the command line that `--cpp=external` would run
(`ExternalCpp.cppArgs`), so the user's `-I` directories, `CPATH`,
`C_INCLUDE_PATH` and the host's directories come in the same order. Like
GCC, it then drops directories that do not exist, keeps only the first of
directories that are the same directory (by real path), and drops a `-I`
directory that is also a system directory. The search order is the
external one: for `#include "..."` the directory of the including file
(which keeps the including file's system-header flag), then the `-I`
directories, then the system ones; for `#include <...>` the `-I` and then
the system directories. A header found through a system directory is a
system header. The file name is the directory, `/` (unless the directory
ends in one) and the name as written, as GCC spells it in line markers.
`#include_next` searches from the directory after the one where the
current file was found; in a file not found through the search list it
searches the whole list, and in the main file it is `#include` (with the
warning `cpp.include-next-main`, as GCC).

The macros are defined in this order, as for the external preprocessor:
the dynamic macros (below), the standard macros and the predefined macros
of *Predefined macros* (at `<built-in>`), `__STDC_EMBED_NOT_FOUND__` 0,
`__STDC_EMBED_FOUND__` 1 and `__STDC_EMBED_EMPTY__` 2 where `#embed` is
available, then the user's `-D` and `-U` options in command-line order (at
`<command-line>`). Then the `-include` files are read, in order (each is
looked for in the current directory and then on the search list), and then
the main file.

### Phases 1 to 3

- **Trigraphs** are replaced in `c11` and `c17` only, as GCC does (GCC
  does not replace them in GNU dialects, and C23 removed them). GCC 11
  replaces them in `-std=c2x` too; GCC 15 does not in `-std=c23`, which is
  what the built-in preprocessor does.
- **Splices**: a backslash followed by a line ending is deleted. As in GCC,
  spaces and tabs between the backslash and the line ending are allowed. A
  line ending is `\n`; a `\r` before it is white space.
- **Comments** become one space. A `//` comment ends at the line ending
  (and is continued by a splice). An unterminated `/*` comment is an error
  (`cpp.unterminated-comment`).
- **Tokens** follow C11 6.4, longest match first, with digraphs.
  Identifiers may contain `$`, any byte from 0x80 (UTF-8) and universal
  character names. pp-numbers follow 6.4.8, with C23 digit separators
  (`1'000`) in C23 dialects. `::` is one punctuator in C23 dialects. The
  encoding prefixes are `L`, `u`, `U` and `u8` (on character constants only
  in C23). A header name is recognised only after `#include`,
  `#include_next`, `#import` and `#embed`, and in the operand of
  `__has_include`, `__has_include_next` and `__has_embed`.
- An unterminated character constant or string literal is, as in GCC, one
  token for the rest of the line, with the warning
  `cpp.unterminated-literal` (in active text only).

Each file is turned into a buffer without trigraphs and splices once, with
tables that map buffer positions back to physical lines and byte columns,
so tokens record their exact line and column even after splices and
trigraphs, and spellings have the splices and trigraphs removed.

### Directives

All of C11 and C17 6.10, and of C23 6.10: `#if`, `#ifdef`, `#ifndef`,
`#elif`, `#else`, `#endif`, `#elifdef` and `#elifndef` (C23; in GNU
dialects too, as GCC), `#include`, `#embed` (C23; GNU dialects too),
`#define`, `#undef`, `#line`, `#error`, `#warning` (C23, and GNU), `#pragma`
and the null directive. GNU directives: `#include_next`, `#import` (an
`#include` that includes a file once), `#ident` and `#sccs` (written to
the output as `#ident "..."`, as GCC), and the line markers `# N "file"
flags` that GCC accepts in its input. `#assert` and `#unassert` are
rejected (`unsupported.cpp-assert`). A `#` line in a skipped group is not
looked at beyond its directive name.

- `#if` and `#elif` evaluate in `intmax_t` and `uintmax_t` of the target (C11
  6.10.1p4): the usual arithmetic conversions, unsigned wrap-around,
  `defined X` and `defined(X)`, identifiers that remain 0 (C23: `true` is 1
  and `false` 0), character constants with the frontend's own
  interpretation (`Elab/Literals.lean`: plain `char` is signed on x86-64,
  multi-character constants as GCC, with `cpp.multichar`), integer
  constants with their suffixes (one too large for `intmax_t` is unsigned,
  with `cpp.if-unsigned`, or an error if it does not fit `uintmax_t`),
  short-circuit evaluation (division by zero is an error only in an
  evaluated operand), and the overflow warning `cpp.if-overflow`. Shifts by
  a negative count shift the other way and shifts by the width or more give
  0 (or -1), as GCC. `defined` produced by macro replacement is evaluated,
  as GCC does (C11 6.10.1p4 makes it undefined behaviour).
- The multiple-include optimisation: a file whose whole text is inside
  `#ifndef G` / `#define G` ... `#endif` is not read again while `G` is
  defined. `#pragma once` and `#import` work by real path.
- `#line N "file"` changes the presumed line and file of the following
  lines; a line number above 2147483647 is warned about (`cpp.line`), as
  in GCC.

### Macro replacement

Object-like and function-like macros, `__VA_ARGS__`, `__VA_OPT__` (C23
6.10.5.1; in all dialects, as GCC), `#` and `##`, and the GNU forms: named
variadic parameters (`args...`) and `, ## __VA_ARGS__`, which deletes the
comma when the variable arguments are omitted, or (in GNU dialects) when
they are empty and the macro has no other parameter. Redefinitions follow
6.10.3p2 (`cpp.macro-redefined`, a warning as in GCC, with a note at the
earlier definition).

Rescanning (6.10.3.4) uses a stack of replacement contexts: the
replacement of a macro is pushed as a context, and the macro is disabled
while its context is on the stack. An identifier naming a disabled macro
is painted and never replaced again, wherever it goes. Arguments are
macro-replaced on their own, inside a barrier context, before they are
substituted. A function-like macro name at the end of a context may take
its `(` from what follows, so that `#define f(a) a*g` / `#define g(a) f(a)`
/ `f(2)(9)` gives `2*9*g`, as GCC and Clang (6.10.3.4p4 allows either
result).

`__VA_OPT__` checks whether the variable arguments, after macro
replacement, have any tokens (so `F(EMP)` with an empty `EMP` gives
`f(0)`, as in C23's example). Placemarkers (6.10.3.3) implement `##` with
empty arguments and `__VA_OPT__` with nothing to replace.

### Built-in macros and operators

`__FILE__`, `__LINE__` (as GCC: the line of the macro name for a token from
a replacement list, and for an argument of an invocation whose name itself
comes from a replacement), `__DATE__` and `__TIME__` (from
`SOURCE_DATE_EPOCH` in UTC when it is set, as GCC; otherwise the local
time), `__TIMESTAMP__` (the modification time of the current file, local
time, as GCC writes it), `__COUNTER__`, `__INCLUDE_LEVEL__`,
`__BASE_FILE__`, `__FILE_NAME__`, `_Pragma`, `defined`, `__has_include`,
`__has_include_next`, `__has_embed`, `__has_attribute`,
`__has_c_attribute`, `__has_cpp_attribute` (always 0), `__has_builtin`,
`__has_feature` and `__has_extension`.

### `__has_*` queries

The answers describe this frontend, not the host compiler:

- `__has_c_attribute`: the C23 standard attributes (`deprecated`,
  `fallthrough`, `maybe_unused`, `nodiscard`, `noreturn`, `_Noreturn`,
  `unsequenced`, `reproducible`) give 202311, as GCC 15; `gnu::X` and
  `__gnu__::X` are the GNU attribute `X`;
- `__has_attribute`: the GNU attributes the elaborator accepts
  (`Features.supportedGnuAttributes`), with or without the `__X__`
  spelling, and the standard ones;
- `__has_builtin`: the builtins of `Features.supportedBuiltins`, which the
  elaborator implements;
- `__has_feature` and `__has_extension`: `c_alignas`, `c_alignof`,
  `c_static_assert`, `c_generic_selections` and the like
  (`Features.supportedFeatures`).

As GCC does, the operand of `__has_attribute`, `__has_c_attribute` and
`__has_builtin` is macro-replaced first (Clang does not).

### Pragmas

`#pragma` lines and `_Pragma` operators are written to the output as
`#pragma ...` lines on their own, which the frontend's lexer reads as
pragma tokens, as with the external preprocessor. `_Pragma("...")`
destringises its operand (C11 6.10.9, deleting any encoding prefix, as C23
specifies) and is written as GCC writes it, on a line of its own between
line markers. As in GCC, the tokens of `#pragma GCC redefine_extname` and
`#pragma message` are macro-replaced, and these are consumed rather than
written: `once`, `push_macro` and `pop_macro`, `GCC system_header` (the
rest of the file is a system header), `GCC poison`, `GCC warning`, `GCC
error` and `GCC dependency`.

### `#embed`

C23 6.10.4, in C23 and GNU dialects (GCC 15 accepts it in all dialects;
GCC 11 and 13 do not have it): the resource is found as for `#include` and
becomes a comma-separated list of the values of its bytes, as integer
constants, with the parameters `limit`, `prefix`, `suffix` and `if_empty`
(and their `__X__` spellings). Unknown parameters are an error.
`__has_embed` gives `__STDC_EMBED_NOT_FOUND__`, `__STDC_EMBED_FOUND__` or
`__STDC_EMBED_EMPTY__`. GCC 15 writes a large `#embed` in its `-E` output
as a `#embed "..." base64` directive, which the frontend's lexer does not
read; the built-in preprocessor always writes the integer list.

### The output

The preprocessed text has the form that GCC writes and that
`LeanCFrontend/Syntax/Lexer.lean` reads, so that every token lexes at its
presumed file and line, with its system-header flag:

- line markers `# N "file" flags` (flag 1 on entering a file, 2 on
  returning to it, 3 in a system header), and up to 8 empty lines instead
  of a marker when the next line is close;
- a token from a macro replacement, including the tokens of its
  arguments, is written on the line of the outermost macro name; a source
  token after a multi-line invocation starts a new line; a source token
  that follows another source token with no white space between stays on
  its line (as after a spliced string literal);
- a token is in a system header when it is spelled in one: a macro defined
  in a system header and used in user code gives system tokens (so a
  marker with or without flag 3 can come in the middle of a line); its
  arguments keep their own flag; a pasted token takes the flag of its left
  operand and a stringified one that of the macro name;
- columns: a source token is written at its column, a token after a marker
  in the middle of a line one column to its left, as GCC does;
- tokens that were spelled next to each other are written next to each
  other; otherwise a space is written where there was white space, and
  where two tokens would otherwise lex as one (`- -`, `+ +`, `x y`,
  `1 .2`). A `#` (or `%:`, `##`) from a macro at the start of a line is
  written in column 2, so that it is not a directive or a line marker.

`InternalCpp.preprocessTokens` returns, besides the text, the output
tokens, each with its kind, spelling, spelling location (file, line,
byte column), presumed output location, system-header flag and the chain
of macro expansions that produced it (innermost first, each with the
location of the macro name and whether the token came through an
argument). Diagnostics have the same chain as notes (`in expansion of
macro 'M'`).

### Limits

All limits give a diagnostic and stop cleanly; nothing recurses on the
input's size without a bound:

| Limit | Default | Diagnostic |
|---|---|---|
| `#include` nesting | 200 (as GCC) | `cpp.include-depth` |
| tokens produced by all macro replacements together | 200 000 000 | `cpp.expansion-limit` |
| nested argument pre-expansion | 1000 | `cpp.expansion-depth` |
| parentheses and unary operators nested in `#if` | 512 | `cpp.if-depth` |
| bytes of preprocessed text | 64 MiB | `cpp.output-limit` |

(The milestone-1 branch's `--max-preprocessed-size` for the external
preprocessor is meant to set the output limit here too, once both are on
the same branch.)

### Diagnostics

Every diagnostic has a stable identifier and the exact location of the
token concerned (spelling location, with the expansion chain as notes):
`cpp.error`, `cpp.warning`, `cpp.include-not-found`, `cpp.file-not-found`,
`cpp.include-syntax`, `cpp.include-depth`, `cpp.include-next-main`,
`cpp.embed`, `cpp.embed-not-found`, `cpp.invalid-directive`,
`cpp.extra-tokens`, `cpp.missing-name`, `cpp.bad-macro-name`,
`cpp.builtin-redefined`, `cpp.undef-builtin`, `cpp.macro-redefined`,
`cpp.macro-params`, `cpp.missing-whitespace`, `cpp.stringify`,
`cpp.paste-position`, `cpp.va-args`, `cpp.va-opt`, `cpp.macro-arguments`,
`cpp.unterminated-arguments`, `cpp.invalid-paste`,
`cpp.invalid-stringify`, `cpp.expansion-limit`, `cpp.expansion-depth`,
`cpp.output-limit`, `cpp.if-syntax`, `cpp.if-number`, `cpp.if-char`,
`cpp.if-overflow`, `cpp.if-unsigned`, `cpp.if-division-by-zero`,
`cpp.if-depth`, `cpp.multichar`, `cpp.defined`, `cpp.has-operator`,
`cpp.elif-without-if`, `cpp.elif-after-else`, `cpp.else-without-if`,
`cpp.else-after-else`, `cpp.endif-without-if`,
`cpp.unterminated-conditional`, `cpp.unterminated-comment`,
`cpp.unterminated-literal`, `cpp.line`, `cpp.ident`, `cpp.pragma`,
`cpp.pragma-once`, `cpp.pragma-operator`, `cpp.pragma-system-header`,
`cpp.poisoned` and `unsupported.cpp-assert`. Warnings in system headers
are not reported, as in GCC (except `#warning`).

### Differences from GCC

Where the built-in preprocessor knowingly differs from GCC:

- `_Pragma(u8"...")` (and other prefixes): GCC 11 to 15 keep the `8` of
  `u8` in the pragma; the prefix is deleted here, as C23 6.10.9 specifies.
- `__has_*` queries describe this frontend (above), and `__has_cpp_attribute`
  is always 0.
- Raw string literals (`R"(...)"`, which GCC accepts in GNU C dialects)
  are not supported; they lex as an identifier and a string.
- Trigraphs in C23 modes: replaced by GCC 11 (`-std=c2x`), not by GCC 15
  or here.
- Digit separators, `__FILE_NAME__`, `__has_feature` and `#embed` exist in
  GCC 15 but not GCC 11; they are available here whatever the host.
- The location of a `#include` whose header name comes from a macro is
  the header name's token in the `#include` line (GCC points into the
  macro definition).
- Columns of macro-replaced tokens in the text are those of GCC in the
  common cases (above) but not in every case (for example GCC writes a
  token after a macro that expands to nothing at the macro's column); the
  token-level interface has exact columns.
- With Clang (15) as the host, the system-header flag differs: Clang
  flags the tokens of a macro replacement by where the macro is used, GCC
  (and the built-in preprocessor) by where each token is spelled. So
  `va_start(ap, n)` in user code gives user tokens with Clang and system
  ones (`__builtin_va_start (`) with GCC. On the corpus, `cpp-agree
  --cc=clang` finds this difference in 3 of 172 files and no other.

### The agreement test

`tests/cpp/agree.sh` (part of `scripts/test.sh`) runs both preprocessors
on the same translation units with the same options and compares the
results with `cpp-agree` (`tests/LeanCFrontendTests/CppAgree.lean`). Both
outputs are lexed with the frontend's lexer and must give the same tokens,
each with the same presumed file and line and the same system-header flag,
and the same lexer diagnostics; if both fail, their errors must be at the
same places. The token-level interface must also match the text. So that
the external preprocessor's `__has_*` answers are compared rather than
this frontend's, `cpp-agree` answers every query by asking the host
compiler (`--frontend-queries` turns that off). It covers:

1. every `.c` file under `tests/`, in its dialect (`-std=` on its first
   line, `gnu17` otherwise), also elaborating both texts (`--elaborate`):
   the summaries and the diagnostics must be the same;
2. every standard header, one translation unit each, in every dialect;
3. the real code that `tests/realcode/run.sh` fetches (zlib, Lua, SQLite
   and c-testsuite), from its cache, with the same options as there, also
   elaborating both texts;
4. a mutation self-test: deleting a token, moving one to another line or
   file, swapping two and changing one must each be reported;
5. `lean-cfront --cpp=internal` against `lean-cfront --cpp=external` on the
   corpus: the same `--emit=summary` output, exit status and
   non-preprocessor diagnostics. (Real code is compared with the host's
   `__has_*` answers in 3 instead, since with `--cpp=internal` the answers
   describe this frontend.)

Results, with GCC 11.5 on the development host and GCC 15.2 in the CI
image (`ubuntu-26.04`), both with all of the real code cached: every
translation unit agrees. On GCC 11: corpus 172 files (15 368 tokens),
headers 186 translation units (163 000 tokens), zlib 17 files (258 724
tokens), Lua 34 (566 216), SQLite 2 (843 345), c-testsuite 220 (209 702).

### Performance

On the development host, `lean-cfront -E --cpp=internal
-DSQLITE_THREADSAFE=0 sqlite3.c` (SQLite 3.47.2, 9.2 MB, 3.3 MB of output)
takes 0.54 s and 66 MB (the preprocessing phase itself 0.48 s, including
the 0.08 s host probe that both preprocessors make), against 0.23 s for
the external preprocessor (GCC 11's `cc1`). Lexing the whole file takes
about 0.15 s.
