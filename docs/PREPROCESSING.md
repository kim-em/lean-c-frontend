# Preprocessing

`lean-cfront` has two preprocessors, which must agree:

- `--cpp=external` (the default until milestone 11) runs the host C
  compiler's preprocessor (`cc -E`, GCC or Clang) with the command line
  described here;
- `--cpp=internal` is the built-in preprocessor (milestone 11). It starts
  from exactly the same predefined macros and include search list.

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
  `--target=x86_64-linux`, `aarch64` for `--target=aarch64-linux`, which
  needs a cross compiler such as `--cc=aarch64-linux-gnu-gcc` on an x86-64
  host) and names Linux;
- the host's own predefined macros (the second probe, without `-undef`)
  agree with the target on the ABI: `__x86_64__` (or `__aarch64__`), `__linux__`, `__LP64__`,
  `_LP64`, `__ILP32__`, `_ILP32`, `__CHAR_BIT__`, `__CHAR_UNSIGNED__`, the
  `__SIZEOF_*__` macros of the scalar types, `size_t`, `ptrdiff_t`,
  `wchar_t` and `wint_t`, `__SIZE_TYPE__`, `__PTRDIFF_TYPE__`,
  `__WCHAR_TYPE__`, `__BYTE_ORDER__` and `__LDBL_MANT_DIG__` (64: the x87
  extended format of `long double` on x86-64, not only its size; 113,
  binary128, on AArch64) must each be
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

With `--cpp=internal`, running or `-E` reports `unsupported.cpp-internal`
without probing any host compiler; `--print-cpp-command` and
`--print-cpp-env`, which describe the external preprocessor, still probe
it.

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

The AArch64 cross-checks (`tests/aarch64/run.sh`) pin the cross
compiler's environment the same way, in
`tests/ci/cpp-env.aarch64-linux.expected`: `aarch64-linux-gnu-gcc (Ubuntu
15.2.0-16ubuntu1) 15.2.0`, triple `aarch64-linux-gnu`, sysroot `/`, builtin
headers in `/usr/lib/gcc-cross/aarch64-linux-gnu/15/include`, the system
include directories that GCC reports (which end with `/usr/include`, after
`/usr/aarch64-linux-gnu/include`), and the packages
`gcc-aarch64-linux-gnu` 4:15.2.0-5ubuntu1, `cpp-15-aarch64-linux-gnu`,
`gcc-15-aarch64-linux-gnu` and `libgcc-15-dev-arm64-cross`
15.2.0-16ubuntu1cross1, `libc6-dev-arm64-cross` 2.43-2ubuntu2cross1 and
`linux-libc-dev-arm64-cross` 7.0.0-13.13cross1.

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
  forms; on AArch64, `__aarch64__`, `__AARCH64EL__`,
  `__AARCH64_CMODEL_SMALL__` and the Armv8-A baseline ACLE macros that
  `aarch64-linux-gnu-gcc` defines by default: `__ARM_64BIT_STATE`,
  `__ARM_ARCH` 8, `__ARM_ARCH_8A`, `__ARM_ARCH_ISA_A64`,
  `__ARM_ARCH_PROFILE`, `__ARM_PCS_AAPCS64`, `__ARM_ALIGN_MAX_PWR`,
  `__ARM_ALIGN_MAX_STACK_PWR`, `__ARM_SIZEOF_MINIMAL_ENUM`,
  `__ARM_SIZEOF_WCHAR_T`, `__ARM_FEATURE_CLZ`/`_FMA`/`_IDIV`/`_NUMERIC_MAXMIN`/`_UNALIGNED`,
  `__ARM_FP` and `__ARM_NEON`, with the same OS macros), `_LP64`/`__LP64__`, `__CHAR_UNSIGNED__` when plain `char` is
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
  also `__GCC_ATOMIC_*_LOCK_FREE` for the target's lock-free sizes and
  `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N` for its `__sync` compare-and-swap
  sizes (`Target.syncCasSizes`: on AArch64 also 16, which is not
  lock-free).

Deliberately *not* defined: `__SIZEOF_INT128__` (`__int128` is accepted
in declarations only, so headers must not take their `__int128` paths), the
`_FloatN` macros (`__FLT32_*__`, `__FLT64X_*__`, `__FLT128_*__` and so on),
decimal floating point (`__DEC*`), `__SIZEOF_FLOAT80__`,
`__SIZEOF_FLOAT128__`, CPU features beyond the x86-64 or Armv8-A baseline
(on AArch64 also `__ARM_FP16_FORMAT_IEEE` and `__ARM_FP16_ARGS`, as
`__fp16` is not accepted, the SVE and SME macros `__ARM_NEON_SVE_BRIDGE`,
`__ARM_STATE_ZA`, `__ARM_STATE_ZT0` and `__arm_*`, and the code-generation
hints `__FP_FAST_FMA*` and `__FLT_EVAL_METHOD_C99__`),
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

For the second target the same checks run with `LCF_TARGET=aarch64-linux`
and `CC=aarch64-linux-gnu-gcc` (GCC 15.2 in CI and in the `lcf-aarch64`
image), against `tests/headers/required-macros.aarch64-linux.txt`, which
`scripts/required-macros.sh` generates the same way for that target. Every
macro that both define agrees in every dialect; the AArch64 list differs
from the x86-64 one only by `__CHAR_UNSIGNED__` (needed by `<limits.h>`)
and by the macros only Clang or x86-64 headers use.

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
  `--cpp=external` they describe the host compiler, not this frontend.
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
