# Preprocessing

`lean-cfront` has two preprocessors, which must agree:

- `--cpp=internal`, the default since milestone 11, is the built-in
  preprocessor, described in *The built-in preprocessor* below. It starts
  from exactly the same predefined macros and include search list as the
  external one;
- `--cpp=external` runs the host C compiler's preprocessor (`cc -E`, GCC or
  Clang) with the command line described here.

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
| `-mlong-double-64` | the target's host-compiler options (`Target.ccFlags`), for `x86_64-linux-ldbl64` only; also given to every probe |
| `-E -x c` | preprocess only, as C |
| `-std=c11` … `-std=gnu23` | the selected dialect. For C23 this is `-std=c23`/`-std=gnu23` when the host accepts it (GCC 15 does; GCC 11 and 13 and Clang 15 do not), and otherwise `-std=c2x`/`-std=gnu2x` |
| `-undef` | the host compiler predefines no system-specific or GCC-specific macros; only the standard ones (`__STDC__`, `__STDC_HOSTED__`, `__STDC_VERSION__`, `__STDC_UTF_16__`, `__STDC_UTF_32__`, `__FILE__`, `__LINE__`, `__DATE__`, `__TIME__` and the like) remain, and Clang also keeps `__FLT_EVAL_METHOD__` |
| `-nostdinc` | no implicit include path, and no implicit pre-inclusion of glibc's `stdc-predef.h` (its macros are among the predefined macros below) |
| `-fno-diagnostics-show-caret` (GCC), `-fno-caret-diagnostics` (Clang) | no source excerpts in diagnostics, so that only diagnostic lines remain to be parsed |
| `-isystem DIR` … | the directories of `C_INCLUDE_PATH`, in order (see *Include-path variables*) |
| `-isystem DIR` | the directory of the frontend's own headers (see *The frontend's headers*) |
| `-isystem DIR` … | the host compiler's own `#include <...>` search list, in its order, as probed (below) |
| `-DNAME=BODY` … | the standard macros whose host value differs from this frontend's (see *Standard macros*), then the predefined macros, from `predefinedMacros` (`LeanCFrontend/Preprocess/Predefined.lean`), except those the host already defines identically under `-undef` |
| `-UNAME` … | the host's own macros that `-undef` keeps and that are neither standard macros nor predefined macros of this frontend: GCC 15 keeps `__STDC_EMBED_NOT_FOUND__`, `__STDC_EMBED_FOUND__` and `__STDC_EMBED_EMPTY__` in every dialect, which describe the host's `#embed`, whereas `#embed` belongs to the built-in preprocessor (PLAN.md). GCC warns `undefining "NAME"` for each; that warning is removed from its diagnostics |
| `-U_FORTIFY_SOURCE` | no fortification wrappers by default, whatever a distribution's defaults are. The user's `-D` options come later, so `-D_FORTIFY_SOURCE=N` overrides it; glibc's wrappers also need a positive `__OPTIMIZE__` (`-D__OPTIMIZE__` defines it as 1), which the frontend does not predefine (see *Fortification*) |
| `-I DIR` … | the user's `-I` options, in order, each as two words, so that an empty operand is kept |
| `-I DIR` … | the directories of `CPATH`, in order |
| `-DNAME[=BODY]`, `-UNAME` … | the user's `-D` and `-U` options, in command-line order, after the predefined macros (so the user can override or remove any of them); an empty operand is passed as a separate word |
| `-U__lean_cfront_no_libc_builtins`, `-U__lean_cfront_no_alloca`, `-U__lean_cfront_no_atomics`, `-U__lean_cfront_elementwise_builtins`, each followed by its `-D` under `--reject=libc-builtin`, under `--reject=alloca`, under `--reject=atomics`, and with `--elementwise-builtins`, respectively | after the user's options, so that they cannot change it, and the `-D` never redefines the user's (which the host would warn about): what `__has_builtin` answers for those builtins, and `__has_extension` for `c_atomic` (see *Feature queries*). These flags are private: the features header removes them, and the built-in preprocessor removes a user's `-D` of them, so no source sees them with either preprocessor (`Headers.privateFlags`) |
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
  directory (`.`); an empty value adds nothing;
- a directory is the path as written: one that starts with `=` or
  `$SYSROOT` is not under the sysroot, as GCC reads the variables (unlike
  its `-I` and `-isystem` operands, GCC manual, *Directory Options*;
  established with GCC and Clang as black boxes), so it is passed as
  `./=...` or `./$SYSROOT...`, as is one that starts with `@` or `-`.

A directory of either variable that is the directory of the frontend's own
headers (see *The frontend's headers*) under any name is dropped from each
run (#288). `--print-cpp-env` lists them as written, as `cpath-dir` and
`c-include-path-dir`.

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
  `--target=x86_64-linux` and `x86_64-linux-ldbl64`, `aarch64` for `--target=aarch64-linux`, which
  needs a cross compiler such as `--cc=aarch64-linux-gnu-gcc` on an x86-64
  host) and names Linux;
- the host's own predefined macros (the second probe, without `-undef`)
  agree with the target on the ABI: `__x86_64__` (or `__aarch64__`), `__linux__`, `__LP64__`,
  `_LP64`, `__ILP32__`, `_ILP32`, `__CHAR_BIT__`, `__CHAR_UNSIGNED__`, the
  `__SIZEOF_*__` macros of the scalar types (with `__int128`), `size_t`, `ptrdiff_t`,
  `wchar_t` and `wint_t`, `__SIZE_TYPE__`, `__PTRDIFF_TYPE__`,
  `__WCHAR_TYPE__`, `__BYTE_ORDER__` and `__LDBL_MANT_DIG__` (64: the x87
  extended format of `long double` on x86-64, not only its size; 113,
  binary128, on AArch64; 53, binary64, on `x86_64-linux-ldbl64`, whose
  probes run the host compiler with `-mlong-double-64`) and `__ARM_SIZEOF_MINIMAL_ENUM` (4 on AArch64,
  undefined on x86-64) must each be
  defined with the same body as in this frontend's list, or be undefined in
  both. This rejects, for example, a compiler wrapper that adds `-mx32`,
  `-m32`, `-mlong-double-64` (except for `x86_64-linux-ldbl64`), `-mlong-double-128`, `-funsigned-char` or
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
not a bare probed `CppEnv` (`tests/LeanCFrontendTests/CheckedEnv.lean`
checks at compile time that nothing else is accepted). A caller may give
`probeChecked` its own way of running the host compiler
(`ExternalCpp.ProbeRunner`, by default `runCapture`): one that replays the
outputs of an earlier probe, to spare the processes, say. The runner is
given each run's command, arguments and standard input, and gives its exit
code with its captured standard output and standard error, or an error: an
error (or an exception) for a run the probe awaits is `cpp.probe`, while a
nonzero exit code is the host compiler's answer, as from the default
runner. It must give what `runCapture` would give now: for the same command
as found from the working directory and `PATH`, the same environment after
`childEnv`'s changes, and the same files and directories the host compiler
reads (its installation and the include directories it lists). The probe
parses its answers as the host compiler's. Its calls can overlap, and some
can still be running when the probe returns (`ExternalCpp.ProbeRunner`
documents the requests), so a runner shares its state safely and keeps it
until they end. Everything else is as with the default
runner: the probe still reads `CPATH` and `C_INCLUDE_PATH` and writes the
frontend's headers, a successful probe is checked for the target on the
environment parsed from the answers (a mismatch in the facts checked is
`cpp.target`, as for a host compiler of another ABI), and preprocessing
(`ExternalCpp.run`) runs the host compiler itself. `ExternalCpp.run`, `preprocessFile` and `parseFile` also reject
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

`--print-cpp-command` and `--print-cpp-env` describe the external
preprocessor, also under `--cpp=internal`.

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
environment. Per-push CI runs `scripts/ci-toolchain.sh --quick`, which installs the
native environment only (no cross toolchain, AArch64 binutils, qemu-user
or tcl, which only the nightly-only suites use). The other tools of CI
(git, curl, cmake, g++ for Csmith and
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

A host that exits with a nonzero status and reports no error is reported
with `cpp.failed`. So is a host tool that crashed, even after it reported a
located error (lean-c-frontend#237): such a run is not an ordinary
rejection of the source. The host crashed when it exits nonzero and

- its standard error has a crash notice: `internal compiler error` or
  `confused by earlier errors, bailing out` (GCC's notice after a source
  diagnostic, which has a location but no severity word) where a
  diagnostic has its severity word, recognised by the rules above (after a
  location, with the same rules for known files; after a driver name; or
  at the start of the line), a driver diagnostic saying that a pass got a
  fatal signal, was terminated by one, or (Clang) that the frontend command
  failed, or Clang's `PLEASE submit a bug report`; `cpp.failed` then
  quotes the line;
- or its status is above 128 and at most 192, the status of a process
  killed by a signal (`128 + N`), which may leave no process to print a
  notice;
- or GCC exits with status 4, its status after an internal compiler error.

`cpp.failed` then follows the source diagnostics. A source line in an
excerpt, a diagnostic whose message contains the same words (`#error a.c:1:
internal compiler error: x`), and a marker after an arbitrary program
prefix are not crash notices. Each line is read in time linear in its
length.

## Line markers

The frontend reads the host's line markers to recover file names and line
numbers. A line marker is recognised only in the form the host writes it: in
column 1, `# `, a decimal line number, and then the end of the line or a
space and a `"`-quoted file name, optionally followed by flags. A `#` that
comes from macro expansion is never written in column 1 (GCC and Clang
write `#define H #` / `H 123 foo` as ` # 123 foo`), so it is never taken
for a marker. GCC writes `\\`, `\"` and a newline (`\n`) as escapes and
every other byte as it is; the built-in preprocessor writes control
characters as octal escapes. The frontend's lexer and the reader of the
host's diagnostics decode the simple escapes and octal ones. A diagnostic
in a file whose presumed name has a line break, which the host prints over
several lines, is joined again and keeps its location.

The file name of a `#line` directive (or of a line marker in the source) is
a string literal whose escapes the built-in preprocessor interprets as GCC
14 does (lean-c-frontend#345), so that both preprocessors give the same
name in line markers, `__FILE__`, `__FILE_NAME__`, AST positions and
diagnostics:

- the simple escapes, GNU `\e` and `\E` (ESC), and `\(`, `\{`, `\[` and
  `\%`, which are their characters, silently;
- octal escapes of one to three digits, hexadecimal escapes of any number
  of digits, and their delimited forms `\o{...}` and `\x{...}` (which GCC
  14 accepts in every dialect): a value above 0xFF keeps its low eight bits,
  with the warning `cpp.line` (GCC: `hex escape sequence out of range`); an
  empty or unterminated delimited escape, `\x` without a hexadecimal digit
  and `\o` without `{` are errors (`cpp.line`, as GCC's);
- universal character names, `\u`, `\U` and `\u{...}`, as UTF-8: one that
  is incomplete or not valid (`\u0041`) is an error and gives the byte
  0x01, as GCC's does (so later diagnostics name the same file); one above
  U+10FFFF, up to 0x7FFFFFFF, is a warning, in GCC's extended UTF-8 (which
  is not UTF-8, below);
- named universal characters, `\N{...}`, are not supported (they need the
  names of Unicode): the error `unsupported.named-escape`;
- any other escape is its character, with a warning (a byte that is not a
  printable character is shown in octal, as GCC shows it);
- the name ends at its first NUL byte (`"a\0b.c"` names `a`; `"\0.c"` the
  empty name, which locates diagnostics with both preprocessors);
- a name that is not UTF-8, also through an escape (`"\xE9.c"`), is refused
  as output text (*Source bytes*), at the marker's line, and so is
  `__FILE__` in such a file, and `__FILE_NAME__` when its own bytes are
  not UTF-8. Such a name is known by its bytes, not by its spelling in
  diagnostics (U+FFFD for each such byte). With `--cpp=external`, a marker
  whose name an escape makes not UTF-8 (Clang writes `"f\351.c"`) is
  refused alike.

The diagnostics about these escapes are at the operand where the directive
uses it (the macro name, for a name from a macro), as GCC's, so a warning
about a macro of a system header used in the program is given.

## Source bytes

Source files are read as bytes, and the preprocessed text must be UTF-8: a
byte that is not part of a UTF-8 character (a Latin-1 `é`, a stray
continuation byte, a truncated, overlong or surrogate sequence) in the
preprocessed text is the error `unsupported.non-utf8` (lean-c-frontend#264).
This refuses something GCC accepts: GCC keeps the bytes of a string literal
or character constant (`"\xE9\xFF"` written as raw bytes has `sizeof` 3)
and rejects them only elsewhere (a stray byte in an identifier); before #264
they were silently read as U+FFFD, which changed the values. Keeping the
bytes, as GCC does, may come later if real code needs it. Valid UTF-8
(extended identifiers, characters in literals) and universal character
names are unaffected.

**The rule**, which both preprocessors enforce the same way: the
preprocessed text is checked, not the source. So the error is reported for
a token that reaches the output (also from a macro expansion, `#` or `##`),
a `#pragma` or `#ident` line, and a line marker whose file name has such a
byte (`#line 1 "\xE9.c"`). Such bytes are accepted wherever they do not
reach the output, in the main file and in headers alike: in `//` and `/* */`
comments, in skipped groups (`#if 0`, also an `#elif` after a group that
was taken), in an unused macro definition, in a macro argument that the
replacement drops (`#define KEEP(x) 42`, `KEEP("\xE9")`), and in the
message of `#error` and `#warning` (shown with U+FFFD). GCC accepts them in
all of these.

There is one error for each line of the preprocessed text that has such a
byte, at the first one, and at most 100 in all (the last has a note saying
that further lines are not reported). Its line is the line of the
preprocessed text where the byte is (its presumed file and line, from the
line markers): the line where the macro is used for a token from a macro
expansion, and the line of the `#line` directive for a file name. The
column is the byte's own for a token written in the source with the
built-in preprocessor, and otherwise the column of the macro name, or with
the external preprocessor the byte's column in the preprocessed line (as
for the host's diagnostics).

- The built-in preprocessor marks each token that has such bytes when it
  reads it (keeping them, `Str.encodeNonUtf8`, so that two such names are
  different macro names exactly when GCC's are) and checks each token it
  writes to the output.
- The external preprocessor's output is checked line by line; a line
  inside a GNU raw string literal (`R"x(...)x"`, whose line breaks GCC
  keeps) is not taken for a line marker. Diagnostics of the host that are
  not UTF-8 are shown with U+FFFD, and the output is still checked.

The only difference: a token that the built-in preprocessor evaluates
rather than writes is also refused, because its value would not be GCC's,
while the external preprocessor (the host evaluates it, with the bytes)
accepts it. These are an operand of `#if` or `#elif` that is evaluated
(`#if '\xE9' == 0xE9`, after macro replacement), and a header name of
`#include`, `#embed`, `__has_include` or `__has_embed` (a header with such
a name cannot be looked up as the host would; this stops preprocessing).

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
- **Conditional features.** Variable length arrays (milestone 10),
  atomics and threads (milestone 9) and complex types (milestone 14) are
  supported, so `__STDC_NO_VLA__`, `__STDC_NO_ATOMICS__`,
  `__STDC_NO_THREADS__` and `__STDC_NO_COMPLEX__` are not defined
  (`Features.current` in `LeanCFrontend/Version.lean`). An elaboration profile
  that rejects variable length arrays, atomics or complex types defines
  `__STDC_NO_VLA__`, `__STDC_NO_ATOMICS__` or `__STDC_NO_COMPLEX__` (1), and
  sets `__GCC_IEC_559_COMPLEX` to 0 when it rejects complex types, and
  one that rejects `__int128` leaves `__SIZEOF_INT128__` undefined, for both
  preprocessors (`docs/INTERFACE.md`, *Elaboration profiles*). One that
  rejects `long double` defines the frontend's own
  `__LEAN_C_FRONTEND_NO_LONG_DOUBLE__` (1), for its `<math.h>` (below), and
  one that rejects the libc builtins (`libc-builtin`) defines
  `__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__` (1), for programs to test; whether
  `__has_builtin` answers for those builtins follows the profile itself
  (*Feature queries*). The setting `minimalMath` (`--minimal-math`),
  which serves the minimal `<math.h>` (below), defines
  `__LEAN_C_FRONTEND_MINIMAL_MATH__` (1), for programs to test.
- **Library conformance.** `__STDC_IEC_559__` 1, `__GCC_IEC_559` 2,
  `__GCC_IEC_559_COMPLEX` 2 (as GCC: complex arithmetic follows Annex G
  as GCC applies it) and `__STDC_ISO_10646__` 201706L. These are
  what glibc's `stdc-predef.h` gives every program that the host compiler
  compiles normally (it is pre-included unless `-nostdinc` is given, and
  `-nostdinc` suppresses it here; `__STDC_IEC_559_COMPLEX__`, which it
  also defines, is not predefined here). `float` and `double` follow IEC 60559 and Annex F for the
  operations this frontend supports, with access to the floating-point
  environment under `#pragma STDC FENV_ACCESS ON` (*The frontend's
  headers*, `<float.h>`; `docs/AST.md`, *The floating-point environment*);
  `long double` values follow them on `x86_64-linux` (x87 extended),
  `aarch64-linux` (binary128) and `x86_64-linux-ldbl64` (binary64). The C23 macros
  `__STDC_IEC_60559_BFP__` and `__STDC_IEC_60559_COMPLEX__` are not
  predefined. Under an elaboration profile (`docs/INTERFACE.md`,
  *Elaboration profiles*):
  - one that rejects `annex-f` (a consumer whose floating-point
    semantics are not Annex F's, such as the compiler core's, for which an
    out-of-range conversion of a floating value to an integer type is
    undefined) leaves `__STDC_IEC_559__` undefined and sets
    `__GCC_IEC_559` and `__GCC_IEC_559_COMPLEX` to 0, so that glibc's
    `stdc-predef.h`, if a program includes it, claims neither Annex F nor
    Annex G, in any dialect;
  - one that rejects complex types sets `__GCC_IEC_559_COMPLEX` to 0.

  Both preprocessors see the same values: the external one gets `-D` for
  the values that differ from the host's and `-U` for the macros the
  profile leaves undefined that the host keeps under `-undef`.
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
  GCC writes `((double)VALUEL)`. On `x86_64-linux-ldbl64` the
  `__LDBL_*` macros and `__DECIMAL_DIG__` (17) are those of binary64, and
  `Target.archMacros` adds `__LONG_DOUBLE_64__` 1, as with GCC's
  `-mlong-double-64`.
- **Atomics.** `__ATOMIC_RELAXED` … `__ATOMIC_SEQ_CST`,
  `__GCC_ATOMIC_*_LOCK_FREE` and `__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` for the
  target's lock-free sizes, and `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N` for its
  `__sync` compare-and-swap sizes (`Target.syncCasSizes`: on AArch64 also
  16, which is not lock-free). Under a profile that rejects atomics
  (`--reject=atomics`; docs/INTERFACE.md, *Elaboration profiles*) the
  `__GCC_ATOMIC_*` and `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N` macros are not
  defined, as they advertise the atomic types and builtins it rejects
  (GLib's `<glib/gatomic.h>` chooses the `__atomic` and `__sync` builtins
  by `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_4`); the memory orders stay.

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
operations, `__builtin_fabs`, `__builtin_sqrt`, `__builtin_memcpy`, the
roundings `__builtin_floor`, `__builtin_ceil`, `__builtin_trunc`,
`__builtin_round` and `__builtin_rint`, `__builtin_copysign`, the `f`
variants of these and of `__builtin_fabs` (`Ast.mathBuiltinNames`), the
overflow-checking builtins, and the libc string and memory builtins such
as `__builtin_memset` and `__builtin_strlen`, `Ast.libcBuiltinNames`, which
glibc's `CPU_ZERO` uses), the typed overflow builtins
(`__builtin_sadd_overflow`, ...) and the `_p` predicates, the
fortification builtins (`__builtin_object_size`,
`__builtin_dynamic_object_size`, `__builtin_va_arg_pack`,
`__builtin_va_arg_pack_len` and the checking functions
`__builtin___memcpy_chk`, ..., `Ast.chkBuiltinNames`; see
*Fortification*), `__builtin_alloca`, `__builtin_alloca_with_align` and
`__builtin_alloca_with_align_and_max` (#365; glibc's `<alloca.h>` defines
`alloca` as `__builtin_alloca`), and the `float` and `double` constants
`__builtin_inf`, `__builtin_inff`, `__builtin_huge_val`,
`__builtin_huge_valf`, `__builtin_nan` and `__builtin_nanf`. The constants
are what `INFINITY`, `HUGE_VAL` and `NAN` expand to: in glibc's `<math.h>`,
and in GCC's `<float.h>` in C23 (`INFINITY` is `(__builtin_inff ())`).
Their `long double` forms `__builtin_infl`, `__builtin_huge_vall` and
`__builtin_nanl`, and the `l` variants of `__builtin_fabs`, the
roundings and `__builtin_copysign`, are accepted only where `long double` values are
(`aarch64-linux` and `x86_64-linux-ldbl64`), like any other `long double`
value, and `__has_builtin` is 1 for them exactly there, with both
preprocessors (`Headers.acceptedBuiltinsFor`; the features header tests
`__LDBL_MANT_DIG__` for 53 or 113). The elaborator implements them with constant evaluation
(milestone 4). Where a header macro expands to any other builtin, the
frontend supplies its own header (as for `FLT_ROUNDS`, above, and for
GCC 15's `__builtin_c23_va_start`, which the frontend's `<stdarg.h>`
replaces with `__builtin_va_start(ap, 0)`; in C23 the second argument of
`__builtin_va_start` is not used). `tests/headers/limits.sh` checks the
macros of `<limits.h>`, `<stdint.h>`, `<float.h>` and `<stdbool.h>`
against this list, and `tests/headers/stdarg-stddef.sh` those of
`<stdarg.h>`.

## Fortification

glibc's fortification wrappers (`<bits/string_fortified.h>`,
`<bits/stdio2.h>`, ...) are enabled when `_FORTIFY_SOURCE` is positive
and `__OPTIMIZE__` is positive (glibc's `<features.h>` warns that fortification needs `-O`, and
leaves it off, when `!defined __OPTIMIZE__ || __OPTIMIZE__ <= 0`). The external command passes
`-U_FORTIFY_SOURCE`, so a distribution's default never enables them, and
the frontend does not predefine `__OPTIMIZE__` (it does not optimise).
Both are only defaults: the user's `-D` options come after them, so
`-D_FORTIFY_SOURCE=2 -D__OPTIMIZE__` enables the wrappers (glibc treats
level 3 as 2, with a warning, since `__GNUC__` is 4;
`tests/headers/run.sh` elaborates every header at levels 1 and 2). The frontend
accepts what they expand to (`__builtin_object_size`, the
`__builtin___*_chk` builtins, which call glibc's `__memcpy_chk` and the
rest), and the interpreter models the checking functions (docs/INTERP.md,
*Fortification*). Since its `__builtin_object_size` answers "unknown",
no check fails there, and a fortified program behaves as the plain one.
`__GNUC__` is 4, so glibc's wrappers forward variadic arguments with
macros rather than `__builtin_va_arg_pack`, which the frontend also
accepts (docs/AST.md). The `FILE *` checking builtins
(`__builtin___fprintf_chk`, `__builtin___vfprintf_chk`) are not accepted:
GCC types their first parameter with a type of its own; glibc's wrappers
call the functions `__fprintf_chk` and `__vfprintf_chk`, which they
declare, instead.

## Known differences between hosts

- `__has_include`, `__has_include_next`, `__has_attribute` and
  `__has_c_attribute` are evaluated by the host preprocessor, so with
  `--cpp=external` they describe the host compiler, not this frontend:
  `__has_include` finds the headers of the include path the frontend
  passes (tests/headers/run.sh checks that it finds exactly the standard
  headers the host provides), and an attribute that the host knows and the
  frontend does not honour is then ignored with a warning, or rejected if
  it changes the ABI (PLAN.md, *Accepted language*). The built-in
  preprocessor answers them for this frontend (see *`__has_*` queries*),
  so code that tests them can take different paths with the two
  preprocessors. `__has_builtin`, `__has_extension` and `__has_feature`
  describe the frontend on every host and with both preprocessors
  (*Feature queries*, below).
- GCC 15 accepts a universal character name of the basic character set
  (`\u0041`) before C23, with only a `-Wpedantic` warning (C23 allows it),
  in string literals and `#line` file names; GCC 11 and 14 reject it in
  every dialect (C11 6.4.3p2). The built-in preprocessor follows GCC 14,
  the frontend's reference, so with GCC 15 `#line 10 "a\u0041.c"`
  (`tests/elab/fail/cpp-line-bad-ucn.c`) is an error (`cpp.line`) only
  with `--cpp=internal`.
- With `-std=c2x`, GCC 11, GCC 13 and Clang 15 set `__STDC_VERSION__` to
  `202000L`, and they do not accept `-std=c23`. The external
  preprocessor redefines it to `202311L` (see *Standard macros*), and the
  built-in preprocessor uses `202311L`.
- Clang 15 keeps `__GCC_HAVE_DWARF2_CFI_ASM` under `-undef`, and its
  driver defines it after the command line's `-U` options, so with
  `--cc=clang` it stays defined (to 1). It is a host-only macro like GCC
  15's `__STDC_EMBED_*` (above), which `-U` does remove.
- With `--cpp=external`, columns in diagnostics and AST locations are
  columns in the preprocessed text (with `--cpp=internal` they are exact,
  *The output*). Line numbers and file names are the original ones, from
  the line markers. Token ranges (`Syntax.Token.stop`) are likewise
  ranges in the preprocessed text; only `--cpp=internal` gives ranges in
  the original files (`Frontend.TokenOrigins.spelling?`). Declaration
  provenance (docs/AST.md, *Declaration provenance*) likewise has no file
  hashes, and its system-header context comes from the line markers
  (`origin` `marker`).
- GCC stops with a fatal error when the file that `__has_include` or
  `__has_include_next` finds exists but cannot be read (permission
  denied), as for `#include`. The built-in preprocessor does not read a
  file to answer them, so it answers 1, and goes on answering 1 after a
  `__has_embed` of the file failed to read it (#595); `#include` of the
  file is a fatal error.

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
  `LeanCFrontend/Preprocess/Headers.lean`), so it is 1 for those and 0 for
  any other name; the libc string and memory builtins and the checking
  builtins (`Headers.libcBuiltins`) are defined only when the profile does not
  reject them (`--reject=libc-builtin`, under which they are unknown
  builtins): the frontend then passes `-D__lean_cfront_no_libc_builtins`
  (and otherwise `-U__lean_cfront_no_libc_builtins`) after the user's `-D`
  and `-U` options, and the header tests and
  undefines it, so the profile decides, whatever the user does with
  `__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__`, as in the built-in preprocessor,
  which answers from the profile (`InternalCpp.Config.noLibcBuiltins`);
  the alloca builtins (`Headers.allocaBuiltins`) in the same way, with
  `__lean_cfront_no_alloca` under `--reject=alloca`
  (`InternalCpp.Config.noAllocaBuiltins`);
  Clang's elementwise builtins
  (`__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}`,
  `Headers.elementwiseBuiltins`) are defined only with the option that
  accepts them (`--elementwise-builtins`, `Env.elementwiseBuiltins`): the
  frontend then passes `-D__lean_cfront_elementwise_builtins` (and
  otherwise `-U__lean_cfront_elementwise_builtins`) after the user's `-D`
  and `-U` options, and the header tests and undefines it, so
  the option alone decides, as in the built-in preprocessor
  (`InternalCpp.Config.elementwiseBuiltins`). Headers that test for them
  (Lean's `lean.h`) take their fallbacks without the option;
- `__has_extension(X)` is `__lean_cfront_has_extension_##X`, defined as 1
  only for `c_atomic` (milestone 9: `_Atomic` and the `__c11_atomic`
  builtins), so it is 0 for any other name. When the profile rejects
  atomics (`--reject=atomics`) it is 0 for `c_atomic` too, as the profile
  then rejects `_Atomic` and the atomic builtins: the frontend passes
  `-D__lean_cfront_no_atomics` (and otherwise `-U__lean_cfront_no_atomics`)
  after the user's `-D` and `-U` options, and the header then defines
  `__lean_cfront_has_extension_c_atomic` as 0, and undefines the macro, so
  the profile decides, whatever the user does with `__STDC_NO_ATOMICS__`,
  as in the built-in preprocessor, which answers from the profile
  (`InternalCpp.Config.noAtomics`). The header is read once (`#pragma
  once`), and the built-in preprocessor skips an `#include` of it
  (`InternalCpp.Config.featuresKey`), so a program that includes it
  keeps the profile's answers with both preprocessors. Code that tests it, such as SQLite's
  choice of `__atomic_load_n` and `__atomic_store_n`
  (`SQLITE_ATOMIC_INTRINSICS`), takes its plain path (#330);
- `__has_feature(X)` is 0: the frontend claims no feature through it (code
  that tests it takes its portable path).
- `__building_module(X)` is the function-like macro `__building_module(X) 0`. It stands for Clang's operator, 1 only while Clang
  builds module `X`; Clang's own headers (such as those in a Lean
  toolchain's `include/clang`) test it in `#if`, which GCC would reject,
  and the frontend builds no modules (#213).

All four stay defined (`#ifdef __has_builtin` holds), as on GCC 14 and
later and Clang (for `__building_module`, Clang only). `tests/headers/limits.sh` checks, with GCC and Clang, that
`__has_builtin` is 1 for every accepted builtin and 0 for builtins only the
hosts have (`__builtin_assume`, `__builtin_c23_va_start`,
`__builtin_isgreater` and others), that `__has_extension` is 1 for
`c_atomic` only, and that `__has_feature` is 0; `tests/profile/run.sh`
checks with both preprocessors that `__has_extension(c_atomic)` is 0
exactly under `--reject=atomics`, whatever the user's `-D` and `-U`.

## Header coverage

`tests/headers/run.sh` determines, in every dialect, which C standard
headers the host provides, by running the host compiler on its own on
`#include <h>` for each one of the whole list (the C11 headers and the C23
additions `<stdbit.h>` and `<stdckdint.h>`, in every dialect, since a host
may provide a C23 header in earlier dialects: GCC 15 and glibc 2.43 provide
both in C11 and C17 too). The frontend's `__has_include` must find
exactly that set, and a translation unit including all of them must
preprocess through `lean-cfront -E` without any diagnostic. No header is
excluded from that; `<complex.h>`, `<float.h>`, `<limits.h>`, `<math.h>`,
`<stdarg.h>`, `<stddef.h>` and `<tgmath.h>` are the frontend's own (below).
Each available header must also preprocess on its own without any
diagnostic, and none may expand to `_Imaginary`, which the frontend
rejects. No header is excluded from the elaboration that the test adds
once the parser and elaborator exist (PLAN.md, Testing 10): `<complex.h>`,
the last exclusion, elaborates since milestone 14. The test uses the reference
compiler `CC` (default `cc`) on both sides: the frontend runs with
`--cc="$CC"` (`tests/headers/cc-selection.sh` checks that, with a failing
`cc` on `PATH`).

## The frontend's headers

The frontend supplies its own version of a header where the host's cannot be
preprocessed for it. These headers are part of the frontend
(`LeanCFrontend/Preprocess/Headers.lean`), written from the C standard, and
are written at probe time into
`$XDG_CACHE_HOME/cfrontend/include-VERSION-HASH` (or
`$HOME/.cache/...`), where `HASH` identifies their text (16 hexadecimal
digits, leading zeros included); an existing file
with the right text is left alone. A file is written under a temporary name
of its own (the process identifier and 64 random bits) and then renamed, so
concurrent runs, and concurrent library calls in one process, never see a
partial file or rename each other's temporary file. The temporary files
are in a sibling directory (`include-VERSION-HASH.tmp`), and the directory
must hold the headers alone (#243): any other entry (a file placed there,
such as `site-length.h`, a directory of an older layout such as `host/`,
a symbolic link) is an error of the probe (`cpp.probe`) naming it, and a
header that is a symbolic link is replaced by the file. The probed
environment can be reused for many runs, so each run of the external
preprocessor checks the directory again, before the host compiler starts
and after it exits: an entry other than the headers, or a header with other
bytes, is `cpp.frontend-headers` naming it, and the run's output is not
used. So a file that another process adds after the probe is refused by
the next run, and one present during a run by that run, unless it is
removed again before the run ends. That remaining window is accepted: a
process that can add and remove files in the user's cache within a run
can as well change the frontend's own files.

Both preprocessors name the headers as if they were in
`<cfrontend-include>` (#290), a name no file on the disk has, which the
pure entry point's environment also uses for them (docs/INTERFACE.md,
*The Lean API*): `<cfrontend-include>/stddef.h` in line markers, `-E`
output, positions and the file table of `--emit=json`. The
built-in preprocessor presumes that name for a file it reads from the
directory (`InternalCpp.Config.frontendName`); the external one's line
markers are rewritten so (`ExternalCpp.presumeFrontendNames`): a marker
whose file, its escapes decoded, is in a directory with the real path of
the headers' (GCC may spell it otherwise than the command line, taking out
`.` and repeated slashes, or not). So no output
depends on where the headers are cached, `$XDG_CACHE_HOME` or `$HOME`
(`tests/cli/run.sh`, `cache-path-independent`), and positions do not
depend on the length of that path either (offsets count bytes of each
file's own text, docs/AST.md, *Source positions*). The real path is used
only to read the files, is what `--print-cpp-env` shows, and is what the
external preprocessor's own diagnostics name. The built-in preprocessor serves the headers from
memory and never reads the directory: a path in it names a bundled header
or nothing, and a path that reaches it by another spelling or through a
symbolic link is not read from the disk either (docs/INTERFACE.md, *The
Lean API*). That directory is passed as `-isystem`
after the `C_INCLUDE_PATH` directories and before the host compiler's own
search list (as a compiler's builtin headers are), and is shown as
`frontend-include-dir` by `--print-cpp-env`.

The directory is on the search list once, under its own name and at its
own place (#288). Each run (and `--print-cpp-command`) drops every `CPATH`
and `C_INCLUDE_PATH` directory with the same real path (`realpath`), as it
resolves then, in the working directory and through the symbolic links of
that moment, so that an environment probed once and reused sees a
relative directory or a retargeted link as it now is: a symbolic link to
it, a spelling with `..` or `.`, the directory's own name again, and its
real path when its own name goes through a symbolic link (`$HOME` itself
a link, say). The probed environment keeps the directories as written.
The built-in preprocessor's search list drops such a directory wherever it
is, before the directory's own entry or after it, and keeps the
directory's own entry, by its position after the `C_INCLUDE_PATH`
directories, so the directories before it are searched first, and an
`#include_next` in a bundled header goes on with the directories after it.
A `-I` directory that is the same directory is dropped as any `-I`
directory that is also a system directory. So the bundled headers are found exactly where they are
without such an entry, before the host's headers of the same names, and
found under the directory's own name, so named `<cfrontend-include>/NAME`:
the line markers, and the file table of `--emit=json`, are the same. The
directory's own name is the one the probe wrote the headers to
(`$XDG_CACHE_HOME` or `$HOME` as set); it is not replaced by its real
path. Only what `realpath` shows is seen:

- the same directory under another mount (a bind mount) has another real
  path, and stays on the list as another directory. The built-in
  preprocessor then reads the bundled headers' files from the disk through
  it, as files of a host directory, if it comes first; the external
  preprocessor passes it to the host compiler, whose own rules for a
  directory named twice then decide where it finds them;
- the directory has no subdirectories (the probe refuses one, above), so a
  link to a subdirectory of it names nothing that the frontend serves;
- a directory that holds the frontend's directory (`$XDG_CACHE_HOME/cfrontend`)
  is another directory: `#include <include-VERSION-HASH/math.h>` through it
  is outside what the frontend supports.

- `<complex.h>`. The host's, through `#include_next`, with C11's `CMPLX`,
  `CMPLXF` and `CMPLXL` (7.3.9.3) where the host's header does not define
  them: glibc defines them only for GCC 4.7 and later, and the frontend
  presents itself as GCC 4.2.1. They are `__builtin_complex` of the two
  arguments converted to the real type, as in glibc, so that
  `CMPLX(0.0, INFINITY)` is exact.
- `<float.h>` and `<limits.h>`. These are the host compiler's, through
  `#include_next`, with one change each, because Clang's versions expand
  to something this frontend does not accept:
  - `<float.h>` defines `FLT_ROUNDS` as `1` (rounding to nearest), as
    GCC's does. Clang's defines it as `(__builtin_flt_rounds())`, a
    builtin outside the accepted set (*Builtins in header macros*, below).
    `#pragma STDC FENV_ACCESS` (C11 7.6.1) is supported, `ON`, `OFF` and
    `DEFAULT`, where C allows it (at file scope and at the start of a
    compound statement), with either preprocessor (*Pragmas*, below):
    its operations round in the dynamic mode and raise their exception
    flags (`docs/AST.md`, *The floating-point environment*). Elsewhere it
    is `pragma.fenv-access-placement`. GCC ignores it. C23's `#pragma
    STDC FENV_ROUND` with a direction other than `FE_TONEAREST` or
    `FE_DYNAMIC` (C23 7.6.2) is rejected with `unsupported.pragma`, in
    every dialect, wherever it appears, and so is `FE_TONEAREST` in the
    scope of `FENV_ACCESS ON` (and `ON` in its scope). `FP_CONTRACT` and
    `CX_LIMITED_RANGE` are accepted in every state. Constant evaluation
    (integer constant expressions, static initialisers) rounds to nearest
    in every scope, as C requires (F.8.2, F.8.4). `FLT_ROUNDS` stays `1`
    when a program changes the mode, as GCC's does (GCC 11, 13 and 15).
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
  frontend rejects anyway. On `x86_64-linux-ldbl64` (`__LDBL_MANT_DIG__`
  53) the `long double` association instead selects the `double`
  functions, since glibc's `long double` functions take an x87 value; on
  `aarch64-linux` (`__LDBL_MANT_DIG__` 113) and `x86_64-linux`
  (`__LDBL_MANT_DIG__` 64, x87 extended) it selects `static inline`
  functions for `long double` written in C like those for `double`
  (against `__builtin_infl()` and `__LDBL_MIN__`, the sign bit from the
  byte that holds it and the exponent's high bits through a union, byte 15
  of binary128 and byte 9 of the x87 format, so a NaN's payload is not
  read; an x87 encoding that no operation produces compares unordered, so
  it is classified as a NaN), unless the profile rejects `long double`
  (`__LEAN_C_FRONTEND_NO_LONG_DOUBLE__`): their bodies use `long double`
  values, so then the macros have no `long double` association, and
  including the header is not a use of `long double`. `isnormal(x)` is `fpclassify(x) == FP_NORMAL`,
  as in glibc. The comparisons are quiet (C11 7.12.14): a NaN operand is
  detected with `!=`, which does not raise the invalid exception, before
  any relational operator, which would. Each of the header's functions
  begins with `#pragma STDC FENV_ROUND FE_DYNAMIC` and `#pragma STDC
  FENV_ACCESS ON` (for its body only, C11 7.6.1p2, C23 7.6.2), so that a
  call in another rounding mode than to nearest, in the scope of
  `FENV_ACCESS ON`, is valid wherever the header was included, and the
  header is accepted in the scope of `FENV_ROUND FE_TONEAREST` too (with
  which `FENV_ACCESS ON` may not be in effect); the functions only compare,
  negate and classify, which no rounding mode changes
  (`tests/interp/progs/fenv_math_macros.c`, `fenv_round_math.c` and
  `fenv_round_math_after.c`). The macros that C23 adds (`iscanonical`,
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

  **The minimal variant.** With the setting `minimalMath`
  (`Env.minimalMath`: `--minimal-math`, or the manifest member
  `"minimalMath":true`, docs/INTERFACE.md) the frontend serves another
  `<math.h>` in place of the one above (whose text, and so the name of the
  directory of the full headers, does not change), and predefines
  `__LEAN_C_FRONTEND_MINIMAL_MATH__` (1). The minimal `<math.h>` is
  glibc's with only `isnan` and `signbit` redefined, for consumers that
  accept neither pragmas in function bodies nor builtins (lean.h's float
  minimum and maximum use only these two). Each is a generic selection, as
  above, of a `static inline` function that reads the bits of its argument
  through a union: no pragma, no builtin, no floating-point operation, so
  no exception and no rounding mode matters, wherever it is called.
  `isnan` is 1 for every NaN (quiet or signalling, of either sign, any
  payload) and `signbit` is the sign bit, of zeros and NaNs too
  (C11 7.12.3.6), as GCC's builtins give them, for `float`, `double` and
  `long double`: binary64 on `x86_64-linux-ldbl64` (as `double`), binary128
  on `aarch64-linux`, and the x87 format on `x86_64-linux`, whose
  encodings that no operation produces (pseudo-infinities, pseudo-NaNs,
  unnormals) are NaNs, as GCC's comparisons see them, and pseudo-denormals
  numbers. Each function reads the byte with the sign and the exponent's
  high bits first, and `signbit` reads only it; `isnan` reads a NaN's
  payload bytes too, which the interpreter gives as the NaN's
  (docs/INTERP.md, *Floating point*). Under a profile that rejects `long
  double` there is no `long double` association, as above. No other
  function is defined, and every other macro is glibc's, which for this
  frontend (GCC 4.2.1) means: `fpclassify`, `isfinite`, `isinf`,
  `isnormal` and C23's `issignaling` call glibc's functions (`__isinf`,
  `__finitef`, `__fpclassifyl` and the like, chosen by `sizeof`, with the
  argument converted to `long double` in the unselected branch, which a
  profile that rejects `long double` rejects): they are calls of external
  functions, which glibc computes correctly and which the interpreter
  reports as `unsupported external-call`; the comparison macros
  (`isgreater` and the rest) are GCC builtins, which the frontend rejects
  (`unsupported.builtin`). None of them is silently given another meaning.
  The other headers are the same. The setting's headers are a set of
  their own (`Headers.headersFor true`), in their own directory, the
  sibling of the full headers' one, named by their own hash
  (`include-VERSION-HASH`): the external preprocessor writes it at the
  run and searches it in place of the probed one (one probe serves both
  settings), and the built-in preprocessor serves them from memory under
  it; in a pinned environment they are the files of the root `frontend`
  (`lean-cfront-embed headers --minimal-math --out DIR` writes them). The
  macro does not select the header: a program's `-D` or `-U` of it changes
  only the macro. `tests/headers/minimal-math.sh`
  checks `lean.h` with the option and lean-ffi-proofs' profile, glibc's
  other macros, and the results with GCC and Clang compiling the header;
  `tests/interp/progs/minimal_math.c` (through the interpreter) and
  `tests/emitc/progs/minimal_math_nan.c` (NaNs, through `--emit=c`, also
  on `aarch64-linux`, and both on `x86_64-linux-ldbl64` in
  `tests/ldbl64/run.sh`) compare them with GCC's builtins.
- `<tgmath.h>`. glibc's version cannot be used. It stops with `#error
  "Unsupported combination of types for <tgmath.h>."` unless
  `__HAVE_FLOAT128` equals `__HAVE_FLOAT64X`; on x86-64 glibc's
  `<bits/floatn.h>` sets `__HAVE_FLOAT64X` to 1 unconditionally and
  `__HAVE_FLOAT128` to 1 exactly when `__GNUC_PREREQ (4, 3)`, so every GNU
  C version that gets past the `#error` also makes glibc declare
  `_Float128` (through `__float128` and a `mode` attribute, which PLAN.md
  rejects). Its type-generic macros are also built from `__builtin_tgmath`
  or from `__builtin_classify_type`, neither of which this frontend
  accepts. (Clang, too, ships its own `<tgmath.h>`.)
  The frontend's version implements C11 and C17 7.25 for real and complex
  arguments, with generic selections (C11 6.5.1.1): it includes `<math.h>`
  and `<complex.h>`, and defines the macros of 7.25p4, 7.25p5 and 7.25p6,
  which select the `l` function if any argument for a generic parameter is
  `long double` (or `long double _Complex`), otherwise the unsuffixed
  function if any is `double`, `double _Complex` or of integer type, and
  otherwise the `f` function (7.25p3); a macro of 7.25p4 selects the
  complex function (`fabs`: `cabs`) when any of those arguments is
  complex, and those of 7.25p6 (`carg`, `cimag`, `conj`, `cproj`,
  `creal`) always do. Each argument is evaluated once. The C23 additions to
  `<tgmath.h>` are not in this frontend's C23 subset.

  A one-argument macro of 7.25p4 and 7.25p6 is one generic selection on
  the argument, with an association for each real and complex floating
  type. `pow`, the only two-argument macro of 7.25p4, selects on a pointer
  to an array whose length stands for the argument types: the bitwise or
  of an integer constant per argument (1 for `float`, 3 for `double` and
  the integer types, 7 for `long double`, plus 8 for a complex type), which
  has the bits of the highest precision and the complex bit if any
  argument is complex. Both forms keep each argument to two occurrences.
  The macros of 7.25p5 use the scheme below.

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

## The built-in preprocessor

`--cpp=internal` runs translation phases 1 to 4 (C11 5.1.1.2) in Lean, in
`LeanCFrontend/Preprocess/Internal.lean` and
`LeanCFrontend/Preprocess/Internal/`:

| File | Contents |
|---|---|
| `Token.lean` | preprocessing tokens, with their spelling location, their presumed (output) location and their macro-expansion record |
| `Lex.lean` | phases 1 to 3 |
| `Expr.lean` | `#if` expressions |
| `Features.lean` | the answers to `__has_attribute`, `__has_c_attribute`, `__has_builtin`, `__has_feature` and `__has_extension` |
| `State.lean` | macros, files, conditionals, limits and the rest of the state |
| `Engine.lean` | directives, macro replacement, built-in macros, `#include`, `#embed`, `_Pragma` |
| `Output.lean` | the preprocessed text |
| `Internal.lean` | the entry points `InternalCpp.run` (for the frontend) and `InternalCpp.preprocessTokens` (the token-level interface) |

It was written from the C standard (C11 and C17 5.1.1.2, 6.4 and 6.10, C23
6.10) and from running GCC and Clang as black boxes; no existing
preprocessor's source was consulted. Where the standard leaves a choice, or
GCC and Clang differ, it follows GCC, the CI host, and the cases are listed
under *Differences* below.

It is the default (milestone 11: it passes the agreement test, below, on
the whole corpus and the header tests); `--cpp=external` stays available.
`tests/cpp/agree.sh` checks that the two agree.

### Configuration

The built-in preprocessor runs on an environment (`Env`, `docs/INTERFACE.md`,
*The Lean API*): the search list, the macros, `__DATE__` and `__TIME__`, and
the files it may read. It reads files only through a `Host` record of
actions (`Preprocess/Internal/State.lean`): `lean-cfront` and `elaborateIO`
read the disk (with the frontend's own headers served from memory), and the
pure `elaborate` reads the environment's files alone. `lean-cfront` builds
the environment from the host probe (`InternalCpp.envOf`) as follows.

The built-in preprocessor uses the same facts as the external one: it
probes the host compiler for its `#include <...>` search list (the probe of
*The probed environment*) and takes the `-I` and `-isystem` directories
from exactly the command line that `--cpp=external` would run
(`ExternalCpp.cppArgs`), so the user's `-I` directories, `CPATH`,
`C_INCLUDE_PATH` and the host's directories come in the same order. Like
GCC, it then drops directories that do not exist, keeps only the first of
directories that are the same directory (by real path), and drops a `-I`
directory that is also a system directory; for the directory of the
frontend's own headers it keeps that directory's own entry instead of the
first (*The frontend's headers*, #288). The search order is the
external one: for `#include "..."` the directory of the including file
(which keeps the including file's system-header flag), then the `-I`
directories, then the system ones; for `#include <...>` the `-I` and then
the system directories. A header found through a system directory is a
system header. The file name is the directory, `/` and the name as
written, as GCC spells it in line markers, with the directory named as GCC
names it: without trailing slashes, and for an absolute system directory
also without `.` and empty components and without `d/..` where `d` is a
directory and not a symbolic link (the cross compiler's search list has
`/usr/lib/gcc-cross/aarch64-linux-gnu/15/../../../../aarch64-linux-gnu/include`,
which GCC names `/usr/aarch64-linux-gnu/include`). Other directories are
named as written.
`#include_next` searches from the directory after the one where the
current file was found, and never the current file's own directory; in a
file not found through the search list it searches the whole list, and in
the main file it is `#include` (with the warning `cpp.include-next-main`,
as GCC).

The macros are defined in this order, as for the external preprocessor:
the dynamic macros (below), the standard macros and the predefined macros
of *Predefined macros* (at `<built-in>`), `__STDC_EMBED_NOT_FOUND__` 0,
`__STDC_EMBED_FOUND__` 1 and `__STDC_EMBED_EMPTY__` 2 where `#embed` is
available, then the user's `-D` and `-U` options in command-line order (at
`<command-line>`). Then the `-include` files are read, in order, each to
its end before the next (each is looked for in the current directory and
then on the search list; it is at include level 1, a quoted `#include` in
it looks in its own directory first, and `#pragma once` and include guards
apply across them), and then the main file.

### Phases 1 to 3

- **Trigraphs** are replaced in `c11` and `c17` only, as GCC does (GCC
  does not replace them in GNU dialects, and C23 removed them). GCC 11
  replaces them in `-std=c2x` too; GCC 15 does not in `-std=c23`, which is
  what the built-in preprocessor does.
- **Splices**: a backslash followed by a line ending is deleted. As in GCC,
  spaces and tabs between the backslash and the line ending are allowed. A
  line ending is `\n`, `\r\n` or (as in GCC) a `\r` not followed by `\n`.
- **Comments** become one space. A `//` comment ends at the line ending
  (and is continued by a splice). An unterminated `/*` comment is an error
  (`cpp.unterminated-comment`).
- **Tokens** follow C11 6.4, longest match first, with digraphs.
  Identifiers may contain `$`, the UTF-8 characters from 0x80 of C11
  Annex D.1 and universal character names (a byte that is not UTF-8 is an
  error where it reaches the output, *Source bytes*). Annex D.1's ranges are
  read as GCC 14 reads them in every dialect, found black-box over every
  code point: they also take U+FD3E and U+FD3F (`Syntax.identRanges`). A
  UTF-8 character outside them is no identifier character: it is a token of
  its own (`a b`, with U+00A0 in UTF-8, is three), which the parser
  rejects as a stray character, as GCC 14 does (#628). `\u00E9`, `\U000000E9` and `é` are the same identifier
  (for macro names, parameters, `defined` and `#ifdef`), and the spelling
  is kept for `#` and the output. In the GNU dialects, as in GCC 14, so is
  the delimited `\u{E9}` (also in a pp-number, `1\u{e9}`; an empty or
  unterminated one is not part of the token), and a named universal
  character (`a\N{LATIN SMALL LETTER E WITH ACUTE}`) is part of an
  identifier and refused (`unsupported.named-escape`); in the ISO dialects
  GCC 14 reads `\u{` and `\N{` there as a `\` and an identifier, and so
  does the preprocessor. A universal character name that is not valid in
  an identifier (`\u0041`, `\u{41}`, and one outside Annex D.1, `\u00a0`,
  6.4.2.1p3, #628; `\u0024` is `$`) is an error (`lex.bad-ucn`), as in
  GCC 14, before it can name a macro, and so is one in a pp-number
  (`1\u0041`, 6.4.3p2; #626). A combining mark first in an identifier
  (C11 Annex D.2: U+0300 to U+036F, U+1DC0 to U+1DFF, U+20D0 to U+20FF and
  U+FE20 to U+FE2F), written as a universal character name or in UTF-8, is
  an error (`lex.bad-ident-start`), as GCC 14 rejects it in every dialect
  (#626; 6.4.2.1p3 makes it undefined behaviour). These are errors
  wherever the identifier or pp-number is lexed: a line that is not
  skipped (also an unused macro definition), a directive in a skipped
  group, `_Pragma`'s operand and a `-D` option (#600). The other lines of
  a skipped group are lexed for the first two (universal character names
  are formed in translation phase 3, before conditional inclusion), as
  GCC 14 reports them there, when they have a `\u`, a `\U` or a byte from
  0x80 outside comments and literals (#628; in C23 dialects a digit
  separator in a pp-number starts no character constant there, so
  `1'000\u0041` is rejected); a named universal character
  there is not refused, as GCC 14 accepts one with a valid name. pp-numbers follow 6.4.8, with C23 digit separators
  (`1'000`) in C23 dialects (in `#if`, a separator must be between digits,
  as for the frontend's lexer). `::` is one punctuator in C23 dialects. The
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
flags` that GCC accepts in its input, with its rules (#538): the flags are
1 or 2, then 3, then 4 (after 3 only), and any other is an error (one after
4 a warning); flag 1 enters a presumed file, included from the line after
the marker (when the marker is the file's last logical line, from the line
the file's end goes on at, its last line below: `# 90 "g.h" 1` on line 2
with a final new-line returns to line 2, #568), and flag 2 returns to the
presumed includer, at the line the marker names, only if it names the
includer's presumed file: otherwise the marker is ignored, with the
warning `cpp.line` outside a system header.
The end of an included file resumes the includer where that chain of
presumed includers ends: at the line after its `#include` (also when the
`#include` is the last line and has no final new-line), in its own
presumed file, unless line markers in the file left an entered file open
(the includer goes on in the open file's includer) or returned past it
(the includer goes on in the file's last presumed file, at its last line). The presumed includer of an `-include` file is
`<command-line>`. Only the file name of a line marker is macro-replaced,
not its flags: the file name is the first token of the replacement of the
tokens after the number, which reads a function-like macro's invocation
whole (`# 42 SRC() 1`, #557); the rest of that replacement is dropped, and
the flags are the tokens after what it read (a `#line` directive's
operands are all replaced, C17 6.10.4p5). A file's last line, for that, is
the first physical line of its last logical line (C17 5.1.1.2p1, phase 2),
or the line after the last physical line of that logical line when it
contains a splice (with or without a final new-line) or ends in CR LF (as
GCC 14 and 15 count them, #556): `int \`, `d;` and a final new-line on
lines 45 and 46 go on at line 47, `int d;` and a final new-line at line 45.
A last line made only of splices, which phase 2 leaves empty, counts as
spliced; when the last logical line is the line marker itself, the includer
goes on at the line it names, a splice in it aside; when it is an `#include`
that enters no file (`#pragma once`, `#import` or an include guard skips it,
#571), at the line after the `#include`, as after one that enters a file
(`# 75 "main.c" 2` then such an `#include` goes on at 76, with or without a
final new-line). An `#include` in a group that is skipped is not a
directive, and counts as any other line. An empty file name in a
line marker with flag 2 names the presumed includer, whatever its name, and
with flag 1 is `<stdin>` (without a flag it is the empty name). In the
operands of a line marker, `#line`, `#if` and `#elif`, `#include` (and the
directives and operators that read a header name) `_Pragma` is not carried
out, as GCC does not: it stays an identifier, an invalid file name, header
name or expression.
`#assert` and `#unassert` are
rejected (`unsupported.cpp-assert`). A `#` line in a skipped group is not
looked at beyond its directive name.

- `#if` and `#elif` evaluate in `intmax_t` and `uintmax_t` of the target (C11
  6.10.1p4): the usual arithmetic conversions, unsigned wrap-around,
  `defined X` and `defined(X)`, identifiers that remain 0 (C23: `true` is 1
  and `false` 0), character constants with the frontend's own
  interpretation (`Elab/Literals.lean`: plain `char` is signed on x86-64,
  multi-character constants as GCC, with `cpp.multichar`; an escape out of
  range for the code unit keeps its low bits, as GCC, with the warning
  `cpp.if-escape` in every mode, where the elaborator's
  `const.escape-out-of-range` is an error without `-fpermissive`; with
  `--cpp=external`, a GCC host warns alike, `cpp.warning`, while a Clang
  host rejects the escape, `cpp.error`; a diagnostic about a character
  constant's value, its escapes or its length, is at the constant, or for
  one from a macro where the outermost invocation ends, with the macros'
  notes: at the macro name of an object-like macro, at the last closing
  `)` that the invocation reaches for a function-like one (`ID('ab')`, and
  `F('ab')` with `#define F ID`), as GCC 14 reports it, #628; outside
  `#if` the lexer and the elaborator report such diagnostics there too,
  docs/DIALECTS.md, *Escape sequences*, #634),
  integer constants with their suffixes (one too large for `intmax_t` is unsigned,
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

Each argument is macro-replaced at most once, however many times its
parameter occurs and whether or not `__VA_OPT__` looks at it, so that
`__COUNTER__` in an argument is replaced once (as in GCC). As in GCC, a
directive line between a function-like macro name and the `(` that would
follow it ends the search for `(`: the name is not an invocation.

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
time, as GCC writes it), `__COUNTER__`, `__INCLUDE_LEVEL__` (as GCC 13 to
15: the depth of the chain of presumed includers, which line markers with
flags 1 and 2 change too, #558; the end of an included file after a line
marker with flag 2 returned past its includer counts as one more return,
and a depth below 0 is written as an `unsigned int`, 4294967295 for -1;
below depth 0, a file entered by `#include` or a line marker with flag 1
has no includer to return to, and the depth goes up by one),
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
- `__has_builtin`, `__has_feature` and `__has_extension`: the same answers
  as the external preprocessor's (*Feature queries*): `__has_builtin` is 1
  exactly for `Headers.acceptedBuiltins` (with the profile's and the
  option's exceptions, `Headers.acceptedBuiltinsFor`), `__has_extension`
  is 1 for `c_atomic` alone, and 0 for it too under `--reject=atomics`
  (`Config.noAtomics`), `__has_feature` is 0, and their
  operand is not macro-replaced (the features header pastes it).
- `__building_module(X)`: the function-like macro `__building_module(X) 0`,
  defined after `-D` and `-U`, as the external preprocessor's features
  header defines it (*Feature queries*).

As GCC does, the operand of `__has_attribute` and `__has_c_attribute` is
macro-replaced first (Clang does not).

### Pragmas

`#pragma` lines and `_Pragma` operators are written to the output as
`#pragma ...` lines on their own, which the frontend's lexer reads as
pragma tokens, as with the external preprocessor. The operand of `_Pragma`
is macro-replaced (`_Pragma(ARG)` with `ARG` a string literal), and a
`_Pragma` in a macro argument is carried out where the argument is
substituted and rescanned, once for each use of the parameter (as in GCC).
A `#pragma` line met while looking for the `(` of a function-like macro
invocation is written after the macro name. `_Pragma("...")`
destringises its operand (C11 6.10.9, deleting any encoding prefix, as C23
specifies) and is written as GCC writes it, on a line of its own between
line markers. As in GCC, the tokens of `#pragma GCC redefine_extname` and
`#pragma message` are macro-replaced, and these are consumed rather than
written: `once`, `push_macro` and `pop_macro`, `GCC system_header` (the
rest of the file is a system header), `GCC poison`, `GCC warning`, `GCC
error` and `GCC dependency`. A poisoned identifier is an error wherever it
is written in active source text after the pragma (directives and macro
arguments included, another `GCC poison` excepted), as in GCC; a token
that comes from a macro defined before the pragma is not.

The `STDC` pragmas are written to the output like any other (they are not
macro-replaced, C11 6.10.6p1), with both preprocessors, and the elaborator
judges them: `FENV_ACCESS` sets the state of its scope where C allows it
(and is `pragma.fenv-access-placement` elsewhere), `FENV_ROUND` other than
to nearest or dynamic is `unsupported.pragma` (*The frontend's headers*,
`<float.h>`), and the others are accepted silently. The parser places each
pragma before the item (external declaration, block item or member) that
follows it, so the elaborator sees whether it starts a compound statement;
one inside another item (a `FENV_ACCESS` pragma in a statement that is not
a compound statement) is placed after that item, or, for `FENV_ACCESS`,
reported there and dropped.

### `#embed`

C23 6.10.4, in C23 and GNU dialects (GCC 15 accepts it in all dialects;
GCC 11 and 13 do not have it): the resource is found as for `#include` and
becomes a comma-separated list of the values of its bytes, as integer
constants, with the parameters `limit`, `prefix`, `suffix` and `if_empty`
(and their `__X__` spellings). Unknown parameters, and a parameter given
twice (in either spelling), are errors.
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
  of a marker when the next line is close; every `#line` directive and
  line marker in the source gives a marker, as with GCC, even one that
  names the line the text is already on;
- a token from a macro replacement, including the tokens of its
  arguments, is written on the line of the outermost macro name; a source
  token after a multi-line invocation starts a new line (after a line
  marker, when a `#line` in the invocation's arguments moved the presumed
  line back, as GCC writes it, #642), and so does one
  that follows another source token with no white space between, on an
  earlier line (as after a spliced string literal), which GCC writes on
  that one's line: so the text alone gives it its line, also to
  `Syntax.parseTextFull` without the provenance (#628, #625;
  `tests/cpp/agree.sh` allows that difference);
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

The frontend keeps this provenance through parsing and elaboration
(`Frontend.preprocessFull` and `Frontend.lexPreprocessed`): the
preprocessor also returns, for each output token, its exact column and its
expansion record (`InternalCpp.Provenance`), and after the text is lexed
again each token takes that column (the column of its spelling for a token
from the source, of the outermost macro name for a token produced by
macro replacement) instead of its column in the text. Every lexer, parser
and elaborator diagnostic located at a token produced by macro replacement
gets that token's expansion chain as notes. The file and line are the
presumed ones, as with the external preprocessor. For declaration
provenance (docs/AST.md, *Declaration provenance*) it also records, for
each output token, its expansion site (`Tok.site`, taken when the
token's line is read, and for a token produced by macro replacement from
the outermost invocation's name): the source of bytes it was read from,
whatever `#line` says, and whether that file was then a system header by
its include context (`FileState.sys`: found through a system directory, a
quoted sibling of a system header, or after `#pragma GCC system_header` or
a line marker with flag 3). It keeps those sources: the main file's buffer
(no bytes for the standard input), apart from any file of the same name,
and each file read through the host, once per path (`Provenance.sites`,
`Provenance.sources`).

Each output token, and each `#pragma` line, also has its spelling range
in the file read (PLAN.md, *Source fidelity*; `SpellKind`), and each
expansion record the physical range of its invocation, from the macro
name through the closing `)` (for `_Pragma` and the `__has_*` operators,
through the `)` of the operand). A token computed by a predefined macro
(`__LINE__`, also in a replacement list or an argument) or a pragma made
by `_Pragma` outside every macro invocation has a record of its own that
the diagnostics do not use, so that they give no expansion note for it,
as before. The preprocessor also records each change of the file it
reads, with a number for each reading of a file (a header included twice
is read twice), and the output tokens of each `#embed` directive. From
these the frontend gives a syntax tree node's source text as pieces
(`TokenOrigins.pieces`), in order in each reading of each file. With `--cpp=external` none of this can be
recovered: a token has only its range in the preprocessed text and the
presumed file and line of the markers.

### Limits

All limits give a diagnostic and stop cleanly; nothing recurses on the
input's size without a bound:

| Limit | Default | Diagnostic |
|---|---|---|
| `#include` nesting | 200 (as GCC) | `cpp.include-depth` |
| tokens produced by all macro replacements together | 200 000 000 | `cpp.expansion-limit` |
| nested argument pre-expansion | 1000 | `cpp.expansion-depth` |
| parentheses and unary operators nested in `#if` | 512 | `cpp.if-depth` |
| bytes of preprocessed text | 64 MiB (`--max-preprocessed-size`) | `cpp.output-limit` |

The output limit is checked after every write: tokens, `#pragma` and
`#ident` lines, line markers and the final line break. Since a replacement
is built in memory before its tokens are written, the output limit also
bounds the replacement work: beyond 8 tokens produced by replacement per
byte of the limit (512 Mi tokens by default, more than the expansion limit,
so this only matters for a lowered `--max-preprocessed-size`), preprocessing
stops with `cpp.output-limit`.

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
`cpp.if-overflow`, `cpp.if-unsigned`, `cpp.if-escape`, `cpp.if-division-by-zero`,
`cpp.if-depth`, `cpp.multichar`, `cpp.defined`, `cpp.has-operator`,
`cpp.elif-without-if`, `cpp.elif-after-else`, `cpp.else-without-if`,
`cpp.else-after-else`, `cpp.endif-without-if`,
`cpp.unterminated-conditional`, `cpp.unterminated-comment`,
`cpp.unterminated-literal`, `cpp.line`, `cpp.ident`, `cpp.pragma`,
`cpp.pragma-once`, `cpp.pragma-operator`, `cpp.pragma-system-header`,
`cpp.poisoned`, `unsupported.cpp-assert`, `unsupported.named-escape` and `unsupported.non-utf8` (at
its line of the preprocessed text, *Source bytes*). Warnings in system headers
are not reported, as in GCC (except `#warning`).

### Differences from GCC

Where the built-in preprocessor knowingly differs from GCC:

- `_Pragma(u8"...")` (and other prefixes): GCC 11 to 15 keep the `8` of
  `u8` in the pragma; the prefix is deleted here, as C23 6.10.9 specifies.
- `__has_*` queries describe this frontend (above), and `__has_cpp_attribute`
  is always 0.
- `__building_module` (Clang's, which GCC does not have) is defined, as a function-like macro whose value is 0.
- A byte that is not UTF-8 in the preprocessed text, or in an evaluated
  `#if` operand or a header name, is refused (`unsupported.non-utf8`,
  *Source bytes*); GCC keeps it in a literal.
- Named universal characters (`\N{...}`) in a `#line` file name, in an
  identifier (GNU dialects) and in a string literal or character constant
  are refused (`unsupported.named-escape`); GCC 14 accepts them (in an
  identifier, when the name is valid). The output keeps the spelling of an
  identifier with a delimited universal character name (`a\u{e9}`), which
  GCC 14 writes as `a\U000000e9`: the frontend's lexer reads both as `aé`.
- In the ISO dialects, the GNU extensions in an `#if` operand (a binary
  constant before C23, and a GNU escape in a character constant: `'\e'`,
  `'\('`, `'\x{41}'`) and the GNU escapes in a `#line` file name are
  errors outside system headers (`lex.binary-constant`, `lex.bad-escape`,
  `cpp.line`), as with GCC 14's `-pedantic-errors`, the rule
  docs/DIALECTS.md gives the ISO dialects (#626, #603); an `#if` operand
  is checked where it is read, also in an operand that is not evaluated
  (`1 ? 1 : '\e'`), not in an `#elif` that is not read, as GCC.
  `--cpp=external` runs the host without `-pedantic-errors`, which accepts
  them: the built-in preprocessor rejects programs that the external one
  accepts, there only. In a system header, a character constant in `#if`
  is read with a system header's rules (an unknown escape is its
  character, #626).
- Raw string literals (`R"(...)"`, which GCC accepts in GNU C dialects)
  are not supported; they lex as an identifier and a string.
- Trigraphs in C23 modes: replaced by GCC 11 (`-std=c2x`), not by GCC 15
  or here.
- Digit separators, `__FILE_NAME__`, `__has_feature` and `#embed` exist in
  GCC 15 but not GCC 11; they are available here whatever the host.
- The location of a `#include` whose header name comes from a macro is
  the header name's token in the `#include` line (GCC points into the
  macro definition).
- Columns count bytes (docs/AST.md, *Source positions*): a tab is one
  column, and so is each byte of a multibyte character, which is GCC 14's
  `-fdiagnostics-column-unit=byte`. By default GCC 14 gives display
  columns, as a terminal shows the line: a tab moves to the next multiple
  of `-ftabstop` (8) plus one, a multibyte UTF-8 character is one column,
  and a wide (East Asian) character two. So after a tab, or a non-ASCII
  character, earlier on the line, the column of a diagnostic is not GCC's
  default column; the line is. A diagnostic about a `#pragma` line is in
  column 1 of its line (in the text, where the line is written), where GCC
  14 reports its own diagnostics about a pragma at one of its tokens
  (`pack`, `weak`), or with no column. Both by design (#642).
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
same places. The token-level interface must also match the text: the same
tokens, each with the spelling the text has at its place, its kind, its
presumed file and line and its system-header flag. Both preprocessors run
as in normal use: the built-in one answers `__has_attribute` and
`__has_c_attribute` for this frontend, the external one for the host
compiler. `cpp-agree --host-queries` makes the built-in preprocessor ask
the host instead, which compares the two preprocessors' handling of the
same answers. A translation unit may differ in normal use only through
those answers: it must then agree with `--host-queries`, its elaborated
program must be the same (5 below), and the test lists it. With GCC 13
and 15, glibc's `<assert.h>`, `<stdio.h>` and `<stdlib.h>` test
`__has_attribute` for attributes that GCC has and the frontend ignores
(`__alloc_align__`, `__alloc_size__` and the like, which `<sys/cdefs.h>`
uses only where `__GNUC__`, which this frontend gives as 4, is too old),
so every translation unit that includes them differs; SQLite tests
`__has_attribute(fallthrough)`, so GCC's text has
`__attribute__((fallthrough));` where the built-in preprocessor's has an
empty statement. glibc 2.43 declares `perror` with `__COLD`, which is
`__attribute__ ((__cold__))` from GCC 4.3 on or if
`__has_attribute (__cold__)` (the frontend gives GCC 4.2.1), so with it
the translation units that include `<stdio.h>` differ for that reason
too. A difference that
depends on the version of the external GCC, where the built-in
preprocessor keeps the behaviour of GCC 14 (the frontend's reference), is
listed in `VERSION_DEPENDENT` in `tests/cpp/agree.sh`, with the first GCC
version that shows it, the one diagnostic the built-in preprocessor
gives (an error, at its line and column), the summary that the
external preprocessor's text elaborates to, and the reason (*Known
differences between hosts*); with such a GCC, its translation unit must
differ exactly so in 1 and 5 below (the external preprocessor accepts it
without a diagnostic, and the built-in one gives that diagnostic and no
other), and the test lists it. The test covers:

1. every `.c` file under `tests/`, in its dialect (`-std=` on its first
   line, `gnu17` otherwise), also elaborating both texts (`--elaborate`):
   the summaries and the diagnostics must be the same;
2. every standard header, one translation unit each, in every dialect;
3. the real code that `tests/realcode/run.sh` fetches (zlib, Lua, SQLite
   and c-testsuite), from its cache, with the same options as there, also
   elaborating both texts, as in normal use and with `--host-queries`;
4. a mutation self-test: on a fixture that agrees, deleting a token, moving
   one to another line or file, swapping two, changing one, and changing
   the spelling or system-header flag of a token of the token-level
   interface must each be reported as a mismatch, and the fallback to
   `--host-queries` must not accept a mismatch;
5. `lean-cfront --cpp=internal` against `lean-cfront --cpp=external` on the
   corpus, the header translation units and the real code (SQLite
   included): the same `--emit=summary` output, exit status and
   non-preprocessor diagnostics (identifier, file and line; the columns
   differ by design, *Known differences between hosts*);
6. the header tests (`tests/headers/run.sh`, `limits.sh`, `tgmath.sh`,
   `own-headers.sh`, `stdarg-stddef.sh` and `math.sh`, which check the
   macro values and expansions of the headers) with each preprocessor.

A run that finds no translation units, or cannot unpack the cached real
code, fails. With `CFRONTEND_TARGET` and `CC` (a compiler for that
target) every run is for that target; `tests/aarch64/run.sh` runs the
test so for `aarch64-linux` with the cross compiler, with the header tests
that support another target (`run.sh`, `limits.sh` and `own-headers.sh`).

Results, with GCC 11.5 on the development host and GCC 13 and 15 in the
CI images, all with the real code cached: every translation unit agrees,
in normal use or (the ones listed above) with `--host-queries`, and
elaborates the same with either preprocessor; so does every one for
`aarch64-linux` with the cross compiler (GCC 15) of the AArch64 image.
With GCC 15 (native and cross), the exception is
`tests/elab/fail/cpp-line-bad-ucn.c`, the one entry of
`VERSION_DEPENDENT`, which differs as recorded there, with
`--host-queries` too.
On GCC 11: corpus 340 files (23 775 tokens), headers 186 translation units
(215 233 tokens), zlib 17 files (258 724 tokens), Lua 34 (569 564), SQLite 2
(844 489, with `--host-queries`), c-testsuite 220 (210 260).

### Performance

On the development host, `lean-cfront -E --cpp=internal
-DSQLITE_THREADSAFE=0 sqlite3.c` (SQLite 3.47.2, 9.2 MB, 3.3 MB of output)
takes 0.54 s and 66 MB (the preprocessing phase itself 0.48 s, including
the 0.08 s host probe that both preprocessors make), against 0.23 s for
the external preprocessor (GCC 11's `cc1`). Lexing the whole file takes
about 0.15 s.
