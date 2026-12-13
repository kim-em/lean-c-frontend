# Preprocessing

`lean-cfront` has two preprocessors, which must agree:

- `--cpp=external` (the default until milestone 11) runs the host C
  compiler's preprocessor (`cc -E`, GCC or Clang) with the command line
  described here;
- `--cpp=internal` is the built-in preprocessor (milestone 11). It starts
  from exactly the same predefined macros and include search list.

## The external command line

The command is built by `CFrontend.ExternalCpp.cppArgs`
(`CFrontend/Preprocess/External.lean`). `lean-cfront --print-cpp-command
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
| `-DNAME=BODY` … | the standard macros whose host value differs from this frontend's (see *Standard macros*), then the predefined macros, from `predefinedMacros` (`CFrontend/Preprocess/Predefined.lean`), except those the host already defines identically under `-undef` |
| `-UNAME` … | the host's own macros that `-undef` keeps and that are neither standard macros nor predefined macros of this frontend: GCC 15 keeps `__STDC_EMBED_NOT_FOUND__`, `__STDC_EMBED_FOUND__` and `__STDC_EMBED_EMPTY__` in every dialect, which describe the host's `#embed`, whereas `#embed` belongs to the built-in preprocessor (PLAN.md). GCC warns `undefining "NAME"` for each; that warning is removed from its diagnostics |
| `-U_FORTIFY_SOURCE` | no fortification wrappers, whatever a distribution's defaults are |
| `-I DIR` … | the user's `-I` options, in order, each as two words, so that an empty operand is kept |
| `-I DIR` … | the directories of `CPATH`, in order |
| `-DNAME[=BODY]`, `-UNAME` … | the user's `-D` and `-U` options, in command-line order, after the predefined macros (so the user can override or remove any of them); an empty operand is passed as a separate word |
| `-include DIR/__lean_cfront_features.h` | the frontend's feature queries (see *Feature queries*), in the directory of its own headers |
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
| dialect and `-std=` flag | the dialect of the options, and the first of the candidate flags for it that `CC -std=... -E -x c /dev/null` accepts |
| macros kept under `-undef` | `CC -E -P -x c -std=... -undef -nostdinc -` on a generated file that prints, for each standard and predefined macro that is defined, its name and its stringised expansion |
| host-only macros | `CC -dM -E -x c -std=... -undef -nostdinc /dev/null`: the macros it defines that are neither standard nor predefined macros (printed as `host-only-macro:`) |

`lean-cfront --print-cpp-env` prints these facts (except the macros). The
frontend refuses to run unless:

- the target is one of the built-in targets, with its facts unchanged
  (`Target.all`, compared with `Target.sameFacts`; this matters to library
  callers, who can build other `Target` records): the host's headers make
  ABI choices of their own, such as the type of `int_fast32_t` in glibc's
  `<stdint.h>`, which agree with the built-in targets but would not follow
  a modified record;
- the triple starts with the target's architecture (`x86_64` for
  `--target=x86_64-linux`, `aarch64` for `--target=aarch64-linux`, which
  needs a cross compiler such as `--cc=aarch64-linux-gnu-gcc` on an x86-64
  host) and names Linux;
- the host's own predefined macros (the second probe, without `-undef`)
  agree with the target on the ABI: `__x86_64__` (or `__aarch64__`), `__linux__`, `__LP64__`,
  `_LP64`, `__ILP32__`, `_ILP32`, `__CHAR_BIT__`, `__CHAR_UNSIGNED__`, the
  `__SIZEOF_*__` macros of the scalar types (with `__int128`), `size_t`, `ptrdiff_t`,
  `wchar_t` and `wint_t`, `__SIZE_TYPE__`, `__PTRDIFF_TYPE__`,
  `__WCHAR_TYPE__`, `__BYTE_ORDER__` and `__LDBL_MANT_DIG__` (64: the x87
  extended format of `long double` on x86-64, not only its size; 113,
  binary128, on AArch64) and `__ARM_SIZEOF_MINIMAL_ENUM` (4 on AArch64,
  undefined on x86-64) must each be
  defined with the same body as in this frontend's list, or be undefined in
  both. This rejects, for example, a compiler wrapper that adds `-mx32`,
  `-m32`, `-mlong-double-64`, `-mlong-double-128`, `-funsigned-char` or
  (on AArch64) `-fshort-enums`,
  whose headers would describe another ABI.

A failure of the probe (diagnostic `cpp.probe`) or of these checks
(`cpp.target`) is reported like any other diagnostic, in the format that
`--diagnostics=` selects. The library enforces the same checks:
`ExternalCpp.probeChecked`, which probes the host compiler and checks the
environment it has just probed (`ExternalCpp.validateTarget`), is the only
way to obtain an `ExternalCpp.CheckedEnv` (its constructor is private, and
no function turns a `CppEnv`, whose fields a caller can change, into one),
and `ExternalCpp.run`, `preprocessFile` and `parseFile` take a `CheckedEnv`,
not a bare probed `CppEnv` (`tests/CFrontendTests/CheckedEnv.lean`
checks at compile time that nothing else is accepted). They also reject
(`CheckedEnv.mismatch?`) options whose target record differs in any field
from the one the environment was checked against, even with the same name
(`cpp.target`; `Target.sameFacts` compares every field), and options whose
dialect differs from the one the environment was probed for
(`cpp.dialect`): the probed `-std=` flag and the macros the host keeps
under `-undef` depend on the dialect, so an environment probed for `gnu17`
must not preprocess for `c11`. `--print-cpp-env` shows the probed dialect.
Likewise, options whose host compiler (`Options.hostCC`, `--cc=`) is not
the one the environment was probed with (`CppEnv.compiler`, compared as
given) are rejected (`cpp.compiler`), so an environment is never used to
run a compiler other than the one the options name.

With `--cpp=internal`, running or `-E` reports `unsupported.cpp-internal`
without probing any host compiler; `--print-cpp-command` and
`--print-cpp-env`, which describe the external preprocessor, still probe
it.

The feature-test macros are whatever the user passes with `-D`; the
frontend defines none (glibc then selects its defaults, `_DEFAULT_SOURCE`
in GNU dialects and strict ISO in the others, keyed on `__STRICT_ANSI__`).

### The CI environment

CI runs on `ubuntu-latest`, as PLAN.md requires, and selects a pinned
preprocessing environment there instead of taking whatever the runner
has:

- **The image.** Both workflows (`.github/workflows/ci.yml` and
  `nightly.yml`) run their job in a container of the Ubuntu 26.04 image
  pinned by digest
  (`ubuntu@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd`),
  so neither a move of the `ubuntu-latest` label nor an update of the
  runner image changes the compiler, the C library or the headers.
  `tests/cli/ci-env.sh` checks, on every host, that the two workflows name
  the same image, by digest.
- **The packages.** The first step, `scripts/ci-toolchain.sh`, installs
  every package from the Ubuntu snapshot archive (`snapshot.ubuntu.com`)
  frozen at `20261212T000000Z`, with the packages of the preprocessing
  environment at the exact versions recorded in `tests/ci/cpp-env.expected`
  (below), so a rerun of an unchanged commit gets the same packages
  whatever the Ubuntu archive has published since. The image has no CA
  certificates, so the script's first update and its installation of
  `ca-certificates` do not verify the snapshot server's TLS certificate;
  apt still verifies the archive's signed `InRelease` against the Ubuntu
  archive key of the pinned image, and every package against its hashes,
  which is the protection of the image's default plain-HTTP archive.
- **The check.** `tests/cli/ci-env.sh` (part of the test suite) compares
  the environment with `tests/ci/cpp-env.expected` when `CI=true`, so any
  departure from the pins fails CI loudly.

`tests/ci/cpp-env.expected` records: compiler `cc`, with the full version
line `cc (Ubuntu 15.2.0-16ubuntu1) 15.2.0` (so a new GCC release or package
revision also fails the check), GCC 15, triple `x86_64-linux-gnu`, empty
sysroot, builtin headers in `/usr/lib/gcc/x86_64-linux-gnu/15/include`, and
the system include directories `/usr/lib/gcc/x86_64-linux-gnu/15/include`,
`/usr/local/include`, `/usr/include/x86_64-linux-gnu` and `/usr/include`.
It also pins the exact versions (from `dpkg-query`) of `gcc` and
`libc6-dev`, and of every package that owns the compiler driver, its `cc1`,
or a header that the standard headers read through the frontend in any
dialect: `cpp-15-x86-64-linux-gnu`, `gcc-15-x86-64-linux-gnu` and
`libgcc-15-dev` 15.2.0-16ubuntu1, `gcc` 4:15.2.0-5ubuntu1, `libc6-dev`
2.43-2ubuntu2.8 and `linux-libc-dev` 7.0.0-48.48. Each of those files
(every file that the line markers name, apart from the frontend's own
headers) must have an owning package: a file that no package owns, such as
a header added to `/usr/local/include` that forwards to glibc's and adds a
macro, would change the tokens without changing any recorded version, so
it fails the check (a self-check makes sure such a file is reported).
These `package:` lines
are also what `scripts/ci-toolchain.sh` installs (it installs the
`package:` lines of every `tests/ci/*.expected` file, so a later recorded
environment, such as a cross toolchain's, is selected the same way), so the
selected and the checked versions cannot drift apart. Before this
selection, CI took the runner's own packages and only detected drift: a
run of an unchanged commit failed when the runner had `libc6-dev`
2.43-2ubuntu2.7 and `linux-libc-dev` 7.0.0-44.44 instead of the recorded
2.43-2ubuntu2.8 and 7.0.0-48.48. To move to another environment,
change the image digest (in both workflows), the snapshot and that file
together, and this section with them.

Residual risks: the pinned image and the snapshot are fetched from Docker
Hub and `snapshot.ubuntu.com` at each run, so CI depends on both keeping
them (Docker Hub keeps image digests, and the snapshot archive is
permanent, but neither is under this project's control); a missing image
or snapshot fails the toolchain step, never silently substitutes another
environment. The other tools of CI (git, curl, cmake, g++ for Csmith and
YARPGen, and elan, which `elan-init.sh` installs from its repository) do
not take part in preprocessing; the snapshot fixes the first ones too. The
host kernel of the runner is not pinned, but it does not affect
preprocessing.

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

- `file:line:col: severity: message` and `file:line: severity: message`
  where `file` is a *known* file: one that a line marker of the
  preprocessed text names (with the marker's escapes undone). Every
  diagnostic about a source line is in such a file, and its presumed name
  can be anything: after `#line 20 "cc: error: generated.c"`, `#warning x`
  gives `cc: error: generated.c:20:2: warning: #warning x`, a warning at
  that location, which the next rule would take for an error of the
  driver `cc`;
- `program: severity: message`, where `program` is a driver name (`cc1`,
  `cc`, `gcc`, `collect2`, `<command-line>`, `<built-in>`, any single word
  containing `gcc` or `clang`, or the base name of the host compiler).
  These have no location; the program is kept in the message. They come
  before a location in a file that is not known, so that a message that
  itself contains `file:line: severity:` keeps its severity: an `-I`
  operand that is a regular file named `x:3: error: y` gives `cc1:
  warning: x:3: error: y: not a directory`, which is a warning;
- `file:line:col: severity: message` and `file:line: severity: message`
  in any other file, with the location kept. In every rule with a
  location, the location is the longest prefix that ends in
  `:line:col` (or `:line`) before a severity, so file names may contain
  `: ` and may start with a space (both compilers print a relative name
  such as ` leading.c` verbatim), and severity words inside the message do
  not matter. A source-excerpt line (`   62 | ...`) is never a location;
- a bare `severity: message`, without a location;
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
of it is written. The line markers of the text are read only when the host
printed diagnostics to locate, and only the marker lines are decoded.

The host's diagnostics (its standard error) are bounded separately, by
`Options.maxDiagnosticBytes` (16 MiB by default), whether or not `-w` is
given (warnings are dropped after they are read). Beyond that the frontend
kills the host preprocessor in the same way and reports
`cpp.diagnostic-limit`, an error, without the diagnostics.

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
  `__STDC_NO_VLA__` until the milestone that implements variable length
  arrays (`Features.current` in `CFrontend/Version.lean`). Atomics and
  threads are supported (milestone 9), so `__STDC_NO_ATOMICS__` and
  `__STDC_NO_THREADS__` are not defined.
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
- **Types.** `__SIZEOF_*__` (including `__SIZEOF_INT128__`, 16 on both
  targets), the `__*_MAX__`, `__*_MIN__` and `__*_WIDTH__` limits, the `__*_TYPE__` macros for `size_t`, `ptrdiff_t`, `wchar_t`,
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
- **Atomics.** `__ATOMIC_RELAXED` … `__ATOMIC_SEQ_CST`,
  `__GCC_ATOMIC_*_LOCK_FREE` and `__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` for the
  target's lock-free sizes, and `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N` for its
  `__sync` compare-and-swap sizes (`Target.syncCasSizes`: on AArch64 also
  16, which is not lock-free).

`__SIZEOF_INT128__` (16) is defined, as `__int128` is a type here, and is
one of the ABI macros the host compiler must agree on.

Deliberately *not* defined: the `_FloatN` macros (`__FLT32_*__`, `__FLT64X_*__`, `__FLT128_*__` and so on),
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
dialect it preprocesses every standard header that the host provides in
that dialect (the whole list, C23 additions included, is tried in every
dialect) followed by an expansion of every macro they define, and lists
each reserved name that the host compiler predefines whose removal (or, if
the frontend does not define it, addition) changes the text, except for
deliberate omissions it lists with their reasons (the `_FloatN` macros, the decimal floating-point macros `__DEC32_*`,
`__DEC64_*`, `__DEC128_*`, `__DEC64X_*`, `__DEC_EVAL_METHOD__` and
`__DECIMAL_BID_FORMAT__`, the code generation macros and so on). The
omissions name the decimal floating-point macros exactly, so that
`__DECIMAL_DIG__`, which `<float.h>` needs for `DECIMAL_DIG`, is in the
list. The committed list is the union over GCC 11,
13 and 15 and Clang 15. A mutation self-check removes
`-D__FLT_RADIX__=2` from the printed command and makes sure that the
missing macro is reported.

For the second target the same checks run with `CFRONTEND_TARGET=aarch64-linux`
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
contain any reserved name other than `_Generic`, `_Bool` and the builtins
of *Builtins in header macros* (below): a name the frontend left undefined,
or a builtin that only the host compiler accepts, is reported. The
documented differences are `BITINT_MAXWIDTH`, which must be absent through
the frontend (no `_BitInt`; Clang defines it natively), `BOOL_WIDTH` with
Clang 15 (8 there) and the `*_IS_IEC_60559` macros with GCC 11 and 12. In
C23 dialects on a host without `-std=c23`, `__STDC_VERSION__` is exempt
from the host comparison, because the host's value is `202000L`.

## Builtins in header macros

The macros of the standard headers may expand to these builtins, which the
frontend accepts: those listed in PLAN.md (*Accepted language*: the
varargs builtins, `__builtin_offsetof`, `__builtin_expect`,
`__builtin_unreachable`, `__builtin_trap`, `__builtin_constant_p`, the bit
operations, `__builtin_fabs`, `__builtin_sqrt`, `__builtin_memcpy` and the
overflow-checking builtins), and the `float` and `double` constants
`__builtin_inf`, `__builtin_inff`, `__builtin_huge_val`,
`__builtin_huge_valf`, `__builtin_nan` and `__builtin_nanf`. The constants
are what `INFINITY`, `HUGE_VAL` and `NAN` expand to: in glibc's `<math.h>`,
and in GCC's `<float.h>` in C23 (`INFINITY` is `(__builtin_inff ())`).
Their `long double` forms are not accepted, like any other `long double`
value. The elaborator implements them with constant evaluation
(milestone 4). Where a header macro expands to any other builtin, the
frontend supplies its own header (as for `FLT_ROUNDS`, above, and for
GCC 15's `__builtin_c23_va_start`, which the frontend's `<stdarg.h>`
replaces with `__builtin_va_start(ap, 0)`; in C23 the second argument of
`__builtin_va_start` is not used). `tests/headers/limits.sh` checks the
macros of `<limits.h>`, `<stdint.h>`, `<float.h>` and `<stdbool.h>`
against this list, and `tests/headers/stdarg-stddef.sh` those of
`<stdarg.h>`.

## Known differences between hosts

- `__has_include`, `__has_include_next`, `__has_attribute` and
  `__has_c_attribute` are evaluated by the host preprocessor, so with
  `--cpp=external` they describe the host compiler, not this frontend:
  `__has_include` finds the headers of the include path the frontend
  passes (tests/headers/run.sh checks that it finds exactly the standard
  headers the host provides), and an attribute that the host knows and the
  frontend does not honour is then ignored with a warning, or rejected if
  it changes the ABI (PLAN.md, *Accepted language*). `__has_builtin`,
  `__has_extension` and `__has_feature` describe the frontend on every host
  (*Feature queries*, below).
- With `-std=c2x`, GCC 11, GCC 13 and Clang 15 set `__STDC_VERSION__` to
  `202000L`, and they do not accept `-std=c23`. The external
  preprocessor redefines it to `202311L` (see *Standard macros*), and the
  built-in preprocessor uses `202311L`.
- Clang 15 keeps `__GCC_HAVE_DWARF2_CFI_ASM` under `-undef`, and its
  driver defines it after the command line's `-U` options, so with
  `--cc=clang` it stays defined (to 1). It is a host-only macro like GCC
  15's `__STDC_EMBED_*` (above), which `-U` does remove.
- Columns in diagnostics and AST locations are columns in the preprocessed
  text. Line numbers and file names are the original ones, from the line
  markers.

## Feature queries

The host preprocessor evaluates `__has_builtin`, `__has_extension` and
`__has_feature` for the host compiler: under `-undef`, `#if
__has_builtin(__builtin_assume)` held with Clang and not with GCC, and GCC
14 and later answer `__has_extension(c_atomic)` for themselves. The first
word of every command's `-include` options is therefore the frontend's
`__lean_cfront_features.h` (written with its other headers, below), which
redefines them, as a system header so that the host does not warn:

- `__has_builtin(B)` is `__lean_cfront_has_builtin_##B`, which is defined
  as 1 for each builtin that the frontend accepts (*Builtins in header
  macros*; `Headers.acceptedBuiltins` in
  `CFrontend/Preprocess/Headers.lean`), so it is 1 for those and 0 for
  any other name;
- `__has_extension(X)` is `__lean_cfront_has_extension_##X`, defined as 1
  only for `c_atomic` (milestone 9: `_Atomic` and the `__c11_atomic`
  builtins), so it is 0 for any other name;
- `__has_feature(X)` is 0: the frontend claims no feature through it (code
  that tests it takes its portable path).

All three stay defined (`#ifdef __has_builtin` holds), as on GCC 14 and
later and Clang. `tests/headers/limits.sh` checks, with GCC and Clang, that
`__has_builtin` is 1 for every accepted builtin and 0 for builtins only the
hosts have (`__builtin_assume`, `__builtin_c23_va_start`,
`__builtin_isgreater` and others), that `__has_extension` is 1 for
`c_atomic` only, and that `__has_feature` is 0.

## Header coverage

`tests/headers/run.sh` determines, in every dialect, which C standard
headers the host provides, by running the host compiler on its own on
`#include <h>` for each one of the whole list (the C11 headers and the C23
additions `<stdbit.h>` and `<stdckdint.h>`, in every dialect, since a host
may provide a C23 header in earlier dialects: GCC 15 and glibc 2.43 provide
both in C11 and C17 too). The frontend's `__has_include` must find
exactly that set, and a translation unit including all of them must
preprocess through `lean-cfront -E` without any diagnostic. No header is
excluded from that; `<float.h>`, `<limits.h>`, `<math.h>`, `<stdarg.h>`,
`<stddef.h>` and `<tgmath.h>` are the frontend's own (below). Each available
header must also preprocess on its own without any diagnostic. One header is excluded
from the elaboration that the test adds once the parser and elaborator
exist (PLAN.md, Testing 10), with its reason: `<complex.h>`. glibc's
declares the functions on `_Complex` types even though the frontend
defines `__STDC_NO_COMPLEX__` (by C11 6.10.8.3 an implementation that
defines it provides no complex types, and need not provide `<complex.h>`),
and `_Complex` is a permanent non-goal (PLAN.md, *Non-goals*), so a
translation unit that includes it cannot elaborate. The test checks, header
by header, that no other available header expands to `_Complex`,
`_Imaginary` or `__complex__`, and that `<complex.h>` still does, so the
exclusion can neither hide another header nor outlive its reason. The test uses the reference
compiler `CC` (default `cc`) on both sides: the frontend runs with
`--cc="$CC"` (`tests/headers/cc-selection.sh` checks that, with a failing
`cc` on `PATH`).

## The frontend's headers

The frontend supplies its own version of a header where the host's cannot be
preprocessed for it. These headers are part of the frontend
(`CFrontend/Preprocess/Headers.lean`), written from the C standard, and
are written at probe time into
`$XDG_CACHE_HOME/cfrontend/include-VERSION-HASH` (or
`$HOME/.cache/...`), where `HASH` identifies their text; an existing file
with the right text is left alone. A file is written under a temporary name
of its own (the process identifier and 64 random bits) and then renamed, so
concurrent runs, and concurrent library calls in one process, never see a
partial file or rename each other's temporary file. That directory is passed as `-isystem`
after the `C_INCLUDE_PATH` directories and before the host compiler's own
search list (as a compiler's builtin headers are), and is shown as
`frontend-include-dir` by `--print-cpp-env`.

- `<float.h>` and `<limits.h>`. These are the host compiler's, through
  `#include_next`, with one change each, because Clang's versions expand
  to something this frontend does not accept:
  - `<float.h>` defines `FLT_ROUNDS` as `1` (rounding to nearest), as
    GCC's does. Clang's defines it as `(__builtin_flt_rounds())`, a
    builtin outside the accepted set (*Builtins in header macros*, below).
    Like GCC, the frontend does not support `FENV_ACCESS`; its constant
    evaluation and its interpreter round to nearest.
  - `<limits.h>` removes `BITINT_MAXWIDTH` in C23 dialects when
    `__BITINT_MAXWIDTH__` is not defined, which is always, since `_BitInt`
    is not supported: code that tests `#ifdef BITINT_MAXWIDTH` must take
    its path without `_BitInt`. GCC's `<limits.h>` defines it only when
    `__BITINT_MAXWIDTH__` is defined; Clang's defines it in every C23 mode,
    as that undefined name. In C11 and C17 the name is not reserved, and a
    program's own macro of that name is left alone.

  Neither has an include guard of its own (the host's headers have
  theirs), so the change is made again at each inclusion.
  `tests/headers/own-headers.sh` checks both changes with any host, by
  simulating headers like Clang's, and `tests/headers/limits.sh` with the
  real Clang headers when Clang is installed.
- `<stdarg.h>`. This is the host compiler's, through `#include_next`,
  with one change in C23 dialects: `va_start(ap, ...)` expands to
  `__builtin_va_start(ap, 0)`, as GCC 13's `<stdarg.h>` does. In C23,
  `va_start` takes the `va_list` and any further arguments, which are
  neither used nor evaluated (C23 7.16.1.4), so `va_start(ap)` and
  `va_start(ap, last)` mean the same. GCC 15's header expands it to
  `__builtin_c23_va_start`, which is not among the accepted builtins
  (*Builtins in header macros*, below), and GCC 11's and Clang 15's accept
  only `va_start(ap, last)`. The change is made only when the whole header
  is requested, not when glibc includes it with `__need___va_list` defined
  for the type alone. Before C23, `va_start(ap, last)` is the host's
  `__builtin_va_start(ap, last)`.
- `<stddef.h>`. This is the host compiler's, through `#include_next`, with
  one addition in C23 dialects: C23 7.21 declares `nullptr_t` there, and
  GCC 11 and Clang 15 (which preprocess C23 as `-std=c2x`) do not, so the
  frontend's header declares `typedef typeof(nullptr) nullptr_t;` unless
  the host's has declared it (GCC 13 and later define `_GCC_NULLPTR_T`
  then, and Clang 21 `_NULLPTR_T`), once. It does so when the whole header
  is requested, or `nullptr_t` alone (`__need_nullptr_t`), not when another
  single name is: glibc includes it with `__need_size_t`, `__need_NULL` or
  the like, and Clang's header also accepts `__need_rsize_t`,
  `__need_max_align_t`, `__need_offsetof` and `__need_unreachable`.

  Neither has an include guard of its own. `tests/headers/stdarg-stddef.sh`
  checks both with the host compiler and Clang (when installed), in every
  dialect: the varargs macros expand to the accepted varargs builtins
  only, `va_start` in the form above, and the host compiler, compiling the
  preprocessed text, reads the variable arguments correctly; `nullptr_t`
  is declared exactly once by `<stddef.h>` in C23 only (also after two
  inclusions, and for `__need_nullptr_t`), and not by `<stdio.h>` or for
  `__need_size_t`; for `__need_offsetof` the frontend adds no declaration
  to the host's; and, where the host compiler knows `nullptr`,
  `nullptr_t p = nullptr;` compiles.
- `<math.h>`. This is glibc's, through `#include_next`, with the macros of
  C11 7.12.3 (`fpclassify`, `isfinite`, `isinf`, `isnan`, `isnormal`,
  `signbit`) and 7.12.14 (`isgreater`, `isgreaterequal`, `isless`,
  `islessequal`, `islessgreater`, `isunordered`) redefined. glibc's
  comparison macros are GCC builtins (`__builtin_isgreater` and the like)
  outside the accepted set, and its classification macros choose by
  `sizeof` among calls of its `float`, `double` and `long double`
  functions, so `isfinite(x)` contains the call `__finitel (x)`, a
  conversion of `x` to `long double`, for every `x`. Here each macro is a
  generic selection of a function, then called with the argument once: for
  `float` and `double` (and other real types, as `double`), `static inline`
  functions written in C in the header (comparisons, NaN tests `x != x`,
  infinities against `__builtin_inf()`, subnormals against `__FLT_MIN__`
  and `__DBL_MIN__`, the sign bit through a union); for `long double`,
  glibc's `__fpclassifyl`, `__finitel`, `__isinfl`, `__isnanl` and
  `__signbitl`, or for the comparisons functions that are declared and
  never defined. An unselected association only names a function, so no
  `long double` value appears unless the argument is one, which the
  frontend rejects anyway. `isnormal(x)` is `fpclassify(x) == FP_NORMAL`,
  as in glibc. The comparisons are quiet (C11 7.12.14): a NaN operand is
  detected with `!=`, which does not raise the invalid exception, before
  any relational operator, which would. The macros that C23 adds (`iscanonical`,
  `issignaling`, `issubnormal`, `iszero`, `iseqsig`) are glibc's: they are
  not in the frontend's C23 subset. `tests/headers/math.sh` checks, with
  GCC and Clang in every dialect, that the expansion of every macro on
  `float`, `double` and `int` arguments contains no other reserved name
  than `_Generic`, accepted builtins, the header's own functions and
  those five glibc functions, none of them called, and that the macros
  give the host compiler's own results on NaNs, infinities, zeros,
  subnormal, normal and extreme values, with each argument evaluated
  once, and raise the invalid exception exactly when the host's do (never,
  for a quiet NaN).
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
  expansion: once in the controlling expression of one generic selection,
  and once in the call. For several arguments, the controlling expression
  adds an integer constant that stands for the type of each argument:
  `0` (`int`) for `float`, `0L` (`long`) for `double` and the integer
  types, and `0LL` (`long long`) for `long double`. The usual arithmetic
  conversions on those constants give the constant of the highest rank,
  and a generic selection on its type (`long` and `long long` are distinct
  types) picks the function. The dispatch therefore never involves a
  floating value, and a call without `long double` arguments expands to
  no `long double` constant (an earlier version used `0.0F`, `0.0` and
  `0.0L`, so `pow(1.0, 2.0)` contained `0.0L`, which the frontend would
  reject even in an unselected association). Each argument is passed to
  the helper macros, and to the selected function, in parentheses, so an
  argument whose expansion contains a comma outside parentheses (a
  compound literal such as `(struct pair){1, 2}.a`, or a comma expression
  such as `f(), 1.0f`, from a macro) remains one argument when the
  helper's invocation is rescanned, and one argument of the function, as
  with glibc's `<tgmath.h>`. Two is the fewest
  possible in C11 and C17: the controlling expression of a generic
  selection is not evaluated, so the value needs an occurrence of its own,
  and neither standard (nor the GNU extensions this frontend accepts) has a
  declaration whose type is inferred from its initialiser that could hold
  the value instead. A call nested in a generic argument therefore doubles
  its text at each level (seventeen nested `sin` calls give about 17 MB);
  `--max-preprocessed-size` (above) bounds the result.
  `tests/headers/tgmath.sh` checks every macro with every combination of
  `float`, `double`, `long double` and `int` arguments, and with
  arguments from such a compound-literal or comma-expression macro, in
  every dialect, that
  calls without `long double` arguments expand to no `long double`
  constant,
  that nesting in a generic argument at most doubles the text per level
  (selecting on each argument separately made it grow threefold in the
  second argument of `pow` and fivefold in the third of `fma`), and that
  seventeen nested `sin` calls stop at a lower size limit with
  `cpp.output-limit`.
