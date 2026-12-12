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
[options] file.c` prints it, shell-quoted, exactly as it is run (the
`tests/cli/run.sh` test runs the printed command and checks that it behaves
as the frontend does). In order, the arguments are:

| Arguments | Purpose |
|---|---|
| `-E -x c` | preprocess only, as C |
| `-std=c11` … `-std=gnu2x` | the selected dialect; C23 is passed as `c2x`/`gnu2x`, which GCC 9 and later and Clang accept |
| `-undef` | the host compiler predefines no system-specific or GCC-specific macros; only the standard ones (`__STDC__`, `__STDC_HOSTED__`, `__STDC_VERSION__`, `__STDC_UTF_16__`, `__STDC_UTF_32__`, `__FILE__`, `__LINE__`, `__DATE__`, `__TIME__` and the like) remain |
| `-nostdinc` | no implicit include path, and no implicit pre-inclusion of glibc's `stdc-predef.h` (its macros are among the predefined macros below) |
| `-isystem DIR` … | the host compiler's own `#include <...>` search list, in its order, as probed (below) |
| `-DNAME=BODY` … | the predefined macros, from `predefinedMacros` (`LeanCFrontend/Preprocess/Predefined.lean`) |
| `-U_FORTIFY_SOURCE` | no fortification wrappers, whatever a distribution's defaults are |
| `-IDIR` … | the user's `-I` options, in order |
| `-DNAME[=BODY]`, `-UNAME` … | the user's `-D` and `-U` options, in command-line order, after the predefined macros (so the user can override or remove any of them) |
| `-include FILE` … | the user's `-include` options, in order |
| `file.c` | the input; the output goes to standard output |

The search order for `#include "..."` is the directory of the including
file, then the `-I` directories, then the `-isystem` directories. For
`#include <...>` it is the `-I` directories, then the `-isystem`
directories. `#include_next` works as in the host compiler. Headers found
through an `-isystem` directory are system headers (flag `3` in line
markers).

## The probed environment

Before preprocessing, the frontend probes the host compiler (`--cc=CC`,
default `cc`) and records:

| Fact | Probe |
|---|---|
| compiler and version | `CC --version` (first line) |
| target triple | `CC -dumpmachine` |
| sysroot | `CC -print-sysroot` |
| builtin header directory | `CC -print-file-name=include` |
| `#include <...>` search list | `CC -E -v -x c /dev/null`, between `#include <...> search starts here:` and `End of search list.` |

`lean-cfront --print-cpp-env` prints these facts. The triple must start with
the target's architecture (`x86_64` for `--target=x86_64-linux`) and name
Linux; otherwise the frontend refuses to run, because the host's headers
would describe a different platform.

The feature-test macros are whatever the user passes with `-D`; the
frontend defines none (glibc then selects its defaults, `_DEFAULT_SOURCE`
in GNU dialects and strict ISO in the others, keyed on `__STRICT_ANSI__`).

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
  `__GCC_IEC_559_COMPLEX` 0 and `__STDC_ISO_10646__` 201706L (the macros of
  glibc's `stdc-predef.h`, except that complex arithmetic is not claimed).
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
  `<limits.h>` use.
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
GCC: wherever both define a macro, the bodies must be equal, except for the
deliberate differences listed in that script (the GNU C version, the
`__DBL_*` spelling, `__GCC_IEC_559_COMPLEX`, `__STDC_ISO_10646__`,
`__BIGGEST_ALIGNMENT__` (16 here; GCC raises it when the host's default
`-march` enables AVX), the `__*_IS_IEC_60559__` macros (1 here, as C23
specifies; GCC 11 and 12 used 2) and, for C23, `__STDC_VERSION__`).

## Known differences between hosts

- `__has_include`, `__has_attribute`, `__has_builtin` and
  `__has_c_attribute` are evaluated by the host preprocessor, so with
  `--cpp=external` they describe the host compiler, not this frontend.
- With `-std=c2x`, GCC before 14 sets `__STDC_VERSION__` to `202000L`;
  `-std=c23` is not accepted before GCC 14. The built-in preprocessor uses
  `202311L`.
- Columns in diagnostics and AST locations are columns in the preprocessed
  text. Line numbers and file names are the original ones, from the line
  markers.

## Header coverage

`tests/headers/run.sh` includes every C standard header that glibc
provides, in every dialect. Excluded, with reasons:

- `<tgmath.h>`: it is defined over real *and complex* types, which this
  frontend rejects, and glibc's version requires `__builtin_tgmath` or
  `__builtin_complex` from a newer GCC than the version presented.
