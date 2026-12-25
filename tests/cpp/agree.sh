#!/usr/bin/env bash
# Agreement of the built-in preprocessor (--cpp=internal) with the external
# one (--cpp=external) (docs/PREPROCESSING.md, "The agreement test"; PLAN.md,
# Testing 8). For each translation unit both preprocessors run with the same
# options and their outputs are lexed by the frontend's lexer; the tokens,
# with their presumed file and line and their system-header flag, must be
# the same (tests/LeanCFrontendTests/CppAgree.lean). Where both fail, their
# errors must be at the same places. Unless said otherwise, both run as in
# normal use: the built-in preprocessor answers `__has_attribute` and
# `__has_c_attribute` for this frontend, the external one for the host.
# A translation unit may differ in normal use only through those answers:
# it must then agree with the host's answers for both (`--host-queries`),
# and its elaborated program must be the same (5). Such translation units
# are listed (for example glibc 2.34 and later test `__has_attribute` for
# `__alloc_align__` and `__alloc_size__`, which GCC has and the frontend
# ignores, and SQLite tests `__has_attribute(fallthrough)`). A translation
# unit whose difference depends on the external GCC's version
# (VERSION_DEPENDENT, below) must differ as recorded, and is listed.
#
#  1. every .c file under tests/, in its dialect (`-std=` on its first line,
#     gnu17 otherwise), also elaborating both texts; the programs of
#     tests/elementwise with and without --elementwise-builtins, on the
#     native target only;
#  2. every standard header in every dialect;
#  3. the real code in the cache of tests/realcode/run.sh and musl.sh (musl,
#     with its generated headers and flags), if it has been
#     fetched (this script never fetches), as in normal use and with the
#     host's answers for both (`cpp-agree --host-queries`);
#  4. a mutation self-test: each kind of change to the internal output must
#     be reported as a mismatch, on a fixture that agrees unmutated;
#  5. `lean-cfront --cpp=internal` against `lean-cfront --cpp=external` on the
#     corpus, the header translation units and the real code: the same
#     `--emit=summary` output, exit status and non-preprocessor diagnostics
#     (identifier, file and line: columns are exact with --cpp=internal and
#     columns of the preprocessed text with --cpp=external);
#  6. the header tests (tests/headers/*.sh: macro values, <tgmath.h>, the
#     frontend's own headers and the rest) with each preprocessor.
#
# CFRONTEND_TARGET and CC select another target and its compiler (as for
# tests/headers/limits.sh, with CFRONTEND_RUN to run its programs);
# tests/aarch64/run.sh runs this for aarch64-linux, with the header tests
# that support another target.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
AGREE="${CPP_AGREE:-$ROOT/.lake/build/bin/cpp-agree}"
CACHE="${CFRONTEND_REALCODE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/cfrontend/realcode}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0

for exe in "$BIN" "$AGREE"; do
  [ -x "$exe" ] || { echo "FAIL: $exe is not an executable (run lake build)"; exit 1; }
done
# Another target than x86-64 Linux: CFRONTEND_TARGET names it and CC is a
# compiler for it (tests/aarch64/run.sh); every run gets --target and --cc.
if [ -n "${CFRONTEND_TARGET:-}" ]; then
  for exe in BIN AGREE; do
    printf '#!/bin/sh\nexec "%s" --target=%s --cc=%s "$@"\n' "${!exe}" "$CFRONTEND_TARGET" \
      "${CC:-cc}" > "$WORK/$exe"
    chmod +x "$WORK/$exe"; printf -v "$exe" '%s' "$WORK/$exe"
  done
  echo "target $CFRONTEND_TARGET, compiler ${CC:-cc}"
fi

stdof() {
  local s
  s=$(head -1 "$1" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p')
  echo "${s:-gnu17}"
}

# Known differences that depend on the version of the external GCC. The
# frontend follows GCC 14, its reference, so the built-in preprocessor keeps
# GCC 14's behaviour, and from some later version on the external
# preprocessor has that GCC's. Each entry is FILE|MAJOR|DIAGNOSTIC|SUMMARY|
# REASON: with an external GCC of major version MAJOR or later, the corpus
# file FILE (relative to the root) is accepted by the external preprocessor,
# without a diagnostic, and elaborates to SUMMARY (the output of
# --emit=summary after `translation unit FILE: `, `\n` between its
# lines), and the built-in
# preprocessor rejects it with the one diagnostic DIAGNOSTIC (LINE:COL:
# error: MESSAGE). It must differ exactly so, in 1 and 5 (otherwise the
# entry is stale, and the run fails); with an older GCC, or another
# compiler, it is checked as any other file. A MAJOR of 0 is a difference
# by design, with every GCC and Clang: in the ISO dialects the built-in preprocessor
# rejects the GNU extensions in `#if` and `#line` as -pedantic-errors does,
# which the external one is not run with (docs/PREPROCESSING.md,
# "Differences from GCC"; #626, #603).
VERSION_DEPENDENT=(
  "tests/elab/fail/if-gnu-escape-c17.c|0|4:13: error: the escape sequence '\\e' requires a GNU dialect or '__extension__' [lex.bad-escape]|2 external declarations\\nobject x: int, external linkage, tentative definition, align 4\\nfunction main: int (void), external linkage, external definition|in an ISO dialect, a GNU escape in #if is an error, as with -pedantic-errors"
  "tests/elab/fail/if-binary-constant-c17.c|0|4:5: error: binary constant '0b1' requires C23, a GNU dialect or '__extension__' [lex.binary-constant]|2 external declarations\\nobject x: int, external linkage, tentative definition, align 4\\nfunction main: int (void), external linkage, external definition|in an ISO dialect, a binary constant in #if before C23 is an error, as with -pedantic-errors"
  "tests/elab/fail/line-gnu-escape-c17.c|0|4:10: error: the escape sequence '\\e' requires a GNU dialect [cpp.line]|1 external declarations\\nfunction main: int (void), external linkage, external definition|in an ISO dialect, a GNU escape in a #line file name is an error, as with -pedantic-errors"
  'tests/elab/fail/cpp-line-bad-ucn.c|15|4:10: error: \u0041 is not a valid universal character [cpp.line]|1 external declarations\nobject x: int, external linkage, tentative definition, align 4|GCC 15 accepts a universal character name of the basic character set (\u0041) before C23, with only a -Wpedantic warning, where GCC 14 rejects it in every dialect (C11 6.4.3p2)'
)
# Differences by design in 5 only, elaborating with either preprocessor
# from the command line: FILE|REASON. The external preprocessor's text has
# less than the built-in one's tokens (docs/DIALECTS.md, docs/PREPROCESSING.md):
# where each escape sequence is from, where a macro invocation ends, where
# a token of an argument is written, and
# that a diagnostic is about a `#if` line. The two must differ (otherwise the entry is stale, and the run
# fails); in 1, which compares texts, the file is checked as any other.
ELAB_BY_DESIGN=(
  "tests/elab/ok/escape-to-system-header.c|an escape sequence in a character constant is read where the constant is used, here in a system header, not in the main file whose macro has it, which only the built-in preprocessor's tokens tell; from the text, as GCC 14 reads its own preprocessed output, it is the main file's (#628, #634)"
  "tests/elab/fail/escape-macro-arg-multiline.c|an escape diagnostic in a macro's argument is at the closing ')' of the invocation, on a later line than the macro name, which only the built-in preprocessor's tokens tell (#634)"
  "tests/elab/fail/escape-macro-arg-directive.c|an escape diagnostic in a chained call's argument is at its closing ')', after an #if between the arguments, on a later line than the macro name, which only the built-in preprocessor's tokens tell (#634)"
  "tests/elab/fail/escape-macro-arg-line-back.c|an escape diagnostic in a chained call's argument is at its closing ')', after a #line between the arguments, on another presumed line than the macro name, which only the built-in preprocessor's tokens tell (#634)"
  "tests/elab/fail/if-char-from-macro.c|the built-in preprocessor's diagnostic about a #if character constant has the lexer's identifier (lex.bad-escape), the external one's is cpp.error (#628)"
  "tests/elab/fail/if-escape-macro-chain-ends.c|the built-in preprocessor's diagnostic about a #if character constant has the lexer's identifier (lex.bad-escape), the external one's is cpp.error (#628, #642)"
  "tests/elab/fail/number-macro-arg-multiline.c|an invalid pp-number in a macro's argument is where it is written, on a later line than the macro name, which only the built-in preprocessor's tokens tell (#642)"
  "tests/elab/fail/number-macro-arg-line-zero.c|an invalid pp-number in a macro's argument is where it is written, after a #line between the arguments, on another presumed line than the macro name, which only the built-in preprocessor's tokens tell (#642)"
  "tests/elab/fail/binary-constant-macro-arg.c|a binary constant in a macro's argument is reported where it is written, on a later line than the macro name, which only the built-in preprocessor's tokens tell (#642)"
)
# by_design DIR FILE: FILE is in ELAB_BY_DESIGN; sets bd_reason.
by_design() {
  local e bd_file
  [ "$1" = "$ROOT" ] || return 1
  for e in "${ELAB_BY_DESIGN[@]}"; do
    IFS='|' read -r bd_file bd_reason <<< "$e"
    [ "$bd_file" = "$2" ] && return 0
  done
  return 1
}
# The external preprocessor's compiler, and its GCC major version (empty if
# it is not GCC: Clang also defines __GNUC__).
EXT_CC=cc; [ -n "${CFRONTEND_TARGET:-}" ] && EXT_CC=${CC:-cc}
EXT_GCC=$(printf '__clang__ __GNUC__\n' | "$EXT_CC" -E -P -x c - 2> /dev/null | tr -d ' \t\n')
case $EXT_GCC in __clang__[0-9]*) EXT_GCC=${EXT_GCC#__clang__} ;; *) EXT_GCC="" ;; esac
# version_dependent DIR FILE: FILE is a known version-dependent difference
# with this external GCC; sets vd_since, vd_diag, vd_summary and vd_reason.
version_dependent() {
  local e
  [ "$1" = "$ROOT" ] || return 1
  for e in "${VERSION_DEPENDENT[@]}"; do
    IFS='|' read -r vd_file vd_since vd_diag vd_summary vd_reason <<< "$e"
    [ "$vd_file" = "$2" ] || continue
    # A difference by design holds with any external compiler (Clang too).
    [ "$vd_since" = 0 ] && return 0
    [ -n "$EXT_GCC" ] && [ "$EXT_GCC" -ge "$vd_since" ] && return 0
  done
  return 1
}
# known_note FILE: the note on a known difference, for the summary line.
known_note() {
  if [ "$vd_since" = 0 ]; then echo "; $1 differs by design, with $EXT_CC: $vd_reason"
  else echo "; $1 differs as known from GCC $vd_since on, with GCC $EXT_GCC: $vd_reason"; fi
}

# agree DIR FLAGS... -- FILES...: every file agrees. Without --host-queries,
# a file that disagrees passes if it agrees with --host-queries (it differs
# only through the answers to the attribute queries); it is listed. A known
# version-dependent difference must differ as recorded.
agree() {
  local dir=$1; shift
  local flags=() rest=() notes="" f line
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  if [ $# = 0 ]; then echo "FAIL: no translation units"; fail=1; return; fi
  for f in "$@"; do
    if ! version_dependent "$dir" "$f"; then rest+=("$f"); continue; fi
    (cd "$dir" && "$AGREE" "${flags[@]}" "$f") > "$WORK/agree1.txt" 2>&1; local c1=$?
    line=$(grep '^MISMATCH ' "$WORK/agree1.txt")
    if [ $c1 = 1 ] && [ "$line" = "MISMATCH $f: external succeeded (), internal failed ($f:$vd_diag)" ]; then
      notes+=$(known_note "$f")
    else
      echo "FAIL $f: not the known difference with GCC $EXT_GCC (external accepts, internal: $vd_diag), exit $c1:"
      head -5 "$WORK/agree1.txt" | cut -c1-600; fail=1
    fi
  done
  [ ${#rest[@]} = 0 ] && { echo "${notes#; }"; return; }
  (cd "$dir" && "$AGREE" "${flags[@]}" "${rest[@]}") > "$WORK/agree.txt" 2>&1; local c=$?
  if [ $c = 0 ]; then echo "$(tail -1 "$WORK/agree.txt")$notes"; return; fi
  local diff=()
  mapfile -t diff < <(sed -n 's/^MISMATCH \([^ ]*\): .*/\1/p' "$WORK/agree.txt")
  case " ${flags[*]} " in *" --host-queries "*) diff=();; esac
  if [ $c = 1 ] && [ ${#diff[@]} -gt 0 ] && (cd "$dir" && "$AGREE" --host-queries "${flags[@]}" \
      "${diff[@]}") > "$WORK/agree2.txt" 2>&1; then
    echo "$(tail -1 "$WORK/agree.txt"); the ${#diff[@]} that disagree agree with" \
      "the host's answers to the attribute queries: ${diff[*]}$notes"
  elif [ $c = 1 ] && [ ${#diff[@]} -gt 0 ]; then
    # Those that disagree even with the host's answers.
    echo "${#diff[@]} disagree; with the host's answers to the attribute queries:"
    grep -v '^ok ' "$WORK/agree2.txt" | cut -c1-600 | head -20; fail=1
  else
    grep -v '^ok ' "$WORK/agree.txt" | cut -c1-600 | head -20; fail=1
  fi
}

# The non-preprocessor diagnostics of a run: identifier, file and line.
# The built-in preprocessor's errors about an identifier or pp-number it
# cannot read, as GCC 14's preprocessor rejects them, have the lexer's
# identifiers, `lex.bad-ucn` and `lex.bad-ident-start` (#600, #626): the
# external one's are `cpp.error`, so these are excluded as those are (the
# places of both are compared in 1).
diags() {
  grep -E '\[[a-z]' "$1" | grep -v -E '\[(cpp\.[a-z.-]*|lex\.bad-ucn|lex\.bad-ident-start)\]$' \
    | sed -E 's/^(.*:[0-9]+):[0-9]+: /\1: /' | sort || true
}

# same DIR FLAGS... -- FILES...: elaboration agrees.
same() {
  local dir=$1; shift
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  local n=0 bad=0
  if [ $# = 0 ]; then echo "FAIL: no translation units"; fail=1; return; fi
  local notes=""
  for f in "$@"; do
    (cd "$dir" && "$BIN" --cpp=external "${flags[@]}" --emit=summary "$f" > "$WORK/e.out" 2> "$WORK/e.err"); local ce=$?
    (cd "$dir" && "$BIN" --cpp=internal "${flags[@]}" --emit=summary "$f" > "$WORK/i.out" 2> "$WORK/i.err"); local ci=$?
    # Exit statuses from 126 on are failures to run, or crashes.
    if [ $ce -ge 126 ] || [ $ci -ge 126 ]; then
      echo "FAIL elaboration of $f ${flags[*]}: exit $ce external, $ci internal"; bad=1
    elif version_dependent "$dir" "$f"; then
      # The external preprocessor accepts it, without a diagnostic, and it
      # elaborates as recorded; the built-in one gives the one diagnostic.
      if [ $ce = 0 ] && [ $ci = 1 ] && ! [ -s "$WORK/e.err" ] \
          && cmp -s "$WORK/e.out" <(printf 'translation unit %s: %b\n' "$f" "$vd_summary") \
          && [ "$(grep -E ': (error|warning|note): ' "$WORK/i.err")" = "$f:$vd_diag" ]; then
        notes+=$(known_note "$f")
      else
        echo "FAIL elaboration of $f ${flags[*]}: not the known difference with GCC $EXT_GCC" \
          "(external accepts, internal: $vd_diag), exit $ce external, $ci internal"
        head -3 "$WORK/i.err"; bad=1
      fi
    elif by_design "$dir" "$f"; then
      if [ $ce != $ci ] || ! cmp -s "$WORK/e.out" "$WORK/i.out" \
          || [ "$(diags "$WORK/e.err")" != "$(diags "$WORK/i.err")" ]; then
        notes+="; $f differs by design: $bd_reason"
      else
        echo "FAIL elaboration of $f ${flags[*]}: listed as a difference by design, but agrees"; bad=1
      fi
    elif [ $ce != $ci ] || ! cmp -s "$WORK/e.out" "$WORK/i.out" \
        || [ "$(diags "$WORK/e.err")" != "$(diags "$WORK/i.err")" ]; then
      echo "FAIL elaboration of $f ${flags[*]}: exit $ce external, $ci internal"
      diff <(cat "$WORK/e.out"; diags "$WORK/e.err") <(cat "$WORK/i.out"; diags "$WORK/i.err") | head -10
      bad=1
    fi
    n=$((n+1))
  done
  [ $bad = 0 ] && echo "ok elaboration: $n translation units$notes" || fail=1
}

# A positive control for `same`: a translation unit that both preprocessors
# must elaborate, with a declaration in the summary.
printf 'int control_object;\n' > "$WORK/control.c"
for mode in external internal; do
  if ! "$BIN" --cpp=$mode --emit=summary "$WORK/control.c" > "$WORK/c.out" 2> "$WORK/c.err" \
      || ! grep -q 'control_object' "$WORK/c.out"; then
    echo "FAIL: positive control with --cpp=$mode"; cat "$WORK/c.err"; exit 1
  fi
done

# 1. The corpus, grouped by dialect.
cd "$ROOT"
# (Not tests/elementwise, whose programs need --elementwise-builtins: 1b.)
mapfile -t corpus < <(find tests -name '*.c' -not -path 'tests/elementwise/*' | sort)
[ ${#corpus[@]} -gt 100 ] || { echo "FAIL: only ${#corpus[@]} corpus files found"; fail=1; }
for std in c99 c11 c17 c23 gnu11 gnu17 gnu23; do
  files=()
  for f in "${corpus[@]}"; do [ "$(stdof "$f")" = $std ] && files+=("$f"); done
  [ ${#files[@]} = 0 ] && continue
  echo -n "corpus [-std=$std]: "
  agree "$ROOT" --elaborate -std=$std -- "${files[@]}"
done

# 1b. Clang's elementwise builtins (tests/elementwise), with the option that
# accepts them, which both preprocessors' __has_builtin answers, and
# without it; a program that includes the pinned Lean toolchain's lean.h
# only when it is installed. On the native target only (the programs are
# written for it, and the toolchain's headers are the host's).
ewfiles=(tests/elementwise/progs/*.c); ewflags=()
if [ -n "${CFRONTEND_TARGET:-}" ]; then
  echo "elementwise builtins: skipped on $CFRONTEND_TARGET (native target only)"
else
  LEANP=$(command -v lean > /dev/null && lean --print-prefix 2> /dev/null) || LEANP=""
  if [ -n "$LEANP" ]; then ewflags=(-I "$LEANP/include")
  else mapfile -t ewfiles < <(grep -L '<lean/lean.h>' "${ewfiles[@]}"); fi
  echo -n "elementwise builtins: "
  agree "$ROOT" --elaborate --elementwise-builtins "${ewflags[@]}" -- "${ewfiles[@]}"
  echo -n "elementwise builtins, without the option: "
  agree "$ROOT" --elaborate "${ewflags[@]}" -- "${ewfiles[@]}"
fi

# 2. The standard headers, one translation unit each, in every dialect.
HEADERS="assert.h complex.h ctype.h errno.h fenv.h float.h inttypes.h iso646.h
limits.h locale.h math.h setjmp.h signal.h stdalign.h stdarg.h stdatomic.h
stdbool.h stddef.h stdint.h stdio.h stdlib.h stdnoreturn.h string.h tgmath.h
threads.h time.h uchar.h wchar.h wctype.h stdbit.h stdckdint.h"
mkdir -p "$WORK/h"
hfiles=()
for h in $HEADERS; do echo "#include <$h>" > "$WORK/h/${h%.h}.c"; hfiles+=("${h%.h}.c"); done
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
  echo -n "headers [-std=$std]: "
  agree "$WORK/h" -std=$std -- "${hfiles[@]}"
done

# 3. Real code, from the cache of tests/realcode/run.sh.
rc="$WORK/rc"; mkdir -p "$rc"
CTS=5c7275656d751de0e68b2d340a95b5681858ed07
realcode=()
unpack() {  # unpack NAME COMMAND...: a failure to unpack a cached archive fails the run
  local name=$1; shift
  if "$@"; then realcode+=("$name"); else echo "FAIL: cannot unpack $name from $CACHE"; fail=1; fi
}
[ -f "$CACHE/zlib-1.3.1.tar.gz" ] && unpack zlib tar xzf "$CACHE/zlib-1.3.1.tar.gz" -C "$rc"
[ -f "$CACHE/lua-5.4.7.tar.gz" ] && unpack lua tar xzf "$CACHE/lua-5.4.7.tar.gz" -C "$rc"
[ -f "$CACHE/sqlite-amalgamation-3470200.zip" ] && unpack sqlite python3 -I -c \
  "import zipfile,sys; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])" \
  "$CACHE/sqlite-amalgamation-3470200.zip" "$rc"
[ -f "$CACHE/c-testsuite-$CTS.tar.gz" ] && unpack cts tar xzf "$CACHE/c-testsuite-$CTS.tar.gz" -C "$rc"
# musl, from the cache of tests/realcode/musl.sh, in its own directory, with
# its generated headers made outside the tree (tests/realcode/musl-setup.sh).
if [ -f "$CACHE/musl-1.2.5.tar.gz" ]; then
  . "$ROOT/tests/realcode/musl-setup.sh"
  mkdir -p "$rc/musl" && unpack musl tar xzf "$CACHE/musl-1.2.5.tar.gz" -C "$rc/musl"
  if [ "${realcode[-1]:-}" = musl ] && ! musl_gen "$rc/musl/musl-1.2.5" "$WORK/musl-gen"; then
    echo "FAIL: cannot make musl's generated headers"; fail=1; unset 'realcode[-1]'
  fi
fi
if [ ${#realcode[@]} = 0 ]; then
  echo "real code: not in the cache (run tests/realcode/run.sh), skipped"
  # Recorded for scripts/test.sh, whose full tier requires it.
  if [ -n "${CFRONTEND_SKIP_LOG:-}" ]; then echo "the real code is not in the cache" >> "$CFRONTEND_SKIP_LOG"; fi
fi
# The C files of a directory (rcrun fails the run when there are none, since
# an empty list would pass).
cfiles() { (cd "$1" 2>/dev/null && ls -- *.c 2>/dev/null) || true; }
# rcrun FUNCTION [FLAGS...]: FUNCTION DIR FLAGS... PROJECT-FLAGS... -- FILES... for
# each project.
rcrun() {
  local fn=$1; shift
  local d files
  for p in "${realcode[@]}"; do
    case $p in
      zlib) d="$rc/zlib-1.3.1"; files=$(cfiles "$d"); files="$files test/example.c test/minigzip.c"
        pflags=(-std=gnu17 -I. -DZ_HAVE_UNISTD_H);;
      lua) d="$rc/lua-5.4.7/src"; files=$(cfiles "$d")
        pflags=(-std=gnu17 -DLUA_COMPAT_5_3 -DLUA_USE_LINUX -DLUA_USE_JUMPTABLE=0);;
      sqlite) d="$rc/sqlite-amalgamation-3470200"; files="sqlite3.c shell.c"
        pflags=(-std=gnu17 -DSQLITE_THREADSAFE=0);;
      cts) d="$rc/c-testsuite-$CTS/tests/single-exec"; files=$(cfiles "$d")
        pflags=(-std=gnu17);;
      # The C files of libc.a, the generic ones that x86_64's replace and
      # oldmalloc's (as tests/realcode/musl.sh), with musl's flags (C99).
      musl) d="$rc/musl/musl-1.2.5"
        files=$( (musl_sources "$d"; musl_replaced "$d"; musl_unselected "$d") | grep '\.c$')
        [ "$(echo "$files" | wc -l)" -gt 1000 ] || { echo "FAIL: only some of musl's files"; fail=1; }
        musl_flags "$WORK/musl-gen"; pflags=(-std=c99 "${musl_flags[@]}");;
    esac
    if [ -z "$files" ] || { [ $p != musl ] && [ -z "$(cfiles "$d")" ]; }; then
      echo "FAIL: no C files in $d"; fail=1; continue
    fi
    echo -n "$p: "
    # shellcheck disable=SC2086
    $fn "$d" "$@" "${pflags[@]}" -- $files
  done
}
echo "real code, as in normal use:"
rcrun agree --elaborate
echo "real code, with the host's answers to __has_attribute for both:"
rcrun agree --elaborate --host-queries

# 4. Mutation self-test: every mutation of the internal output is reported
# as a mismatch (exit 1 and a MISMATCH line), on a fixture that agrees.
probe="$ROOT/tests/elab/ok/$(cd "$ROOT/tests/elab/ok" && ls *.c | head -1)"
if ! (cd "$ROOT" && "$AGREE" "$probe") > "$WORK/m.txt" 2>&1 || ! grep -q '^ok ' "$WORK/m.txt"; then
  echo "FAIL mutation self-test: $probe does not agree unmutated"; cat "$WORK/m.txt"; fail=1
else
  caught=0
  for m in 1 2 3 4 5 6 7; do
    (cd "$ROOT" && "$AGREE" --mutate=$m "$probe") > "$WORK/m.txt" 2>&1; c=$?
    if [ $c = 1 ] && grep -q '^MISMATCH ' "$WORK/m.txt"; then caught=$((caught+1))
    else echo "FAIL mutation self-test: mutation $m of $probe was not reported (exit $c)"; fail=1; fi
  done
  echo "mutation self-test: $caught of 7 mutations reported"
  # agree's fallback to the host's answers does not accept a real mismatch.
  if (fail=0; agree "$ROOT" --mutate=1 -- "$probe" > /dev/null; exit $fail); then
    echo "FAIL mutation self-test: agree accepts mutation 1 of $probe"; fail=1
  fi
fi

# 5. Elaboration with either preprocessor, from the command line.
for std in c99 c11 c17 c23 gnu11 gnu17 gnu23; do
  files=()
  for f in "${corpus[@]}"; do [ "$(stdof "$f")" = $std ] && files+=("$f"); done
  [ ${#files[@]} = 0 ] && continue
  echo -n "corpus [-std=$std]: "
  same "$ROOT" -std=$std -- "${files[@]}"
done
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
  echo -n "headers [-std=$std]: "
  same "$WORK/h" -std=$std -- "${hfiles[@]}"
done
if [ -z "${CFRONTEND_TARGET:-}" ]; then
  echo -n "elementwise builtins: "
  same "$ROOT" --elementwise-builtins "${ewflags[@]}" -- "${ewfiles[@]}"
  echo -n "elementwise builtins, without the option: "
  same "$ROOT" "${ewflags[@]}" -- "${ewfiles[@]}"
fi
echo "real code:"
rcrun same

# 6. The header tests with each preprocessor (scripts/test.sh runs them with
# the default one too). For another target, only those that support one:
# tgmath.sh, stdarg-stddef.sh and math.sh run their programs on the host.
HEADER_TESTS="run limits tgmath own-headers stdarg-stddef math"
[ -n "${CFRONTEND_TARGET:-}" ] && HEADER_TESTS="run limits own-headers"
for mode in internal external; do
  printf '#!/bin/sh\nexec "%s" --cpp=%s "$@"\n' "$BIN" "$mode" > "$WORK/lean-cfront-$mode"
  chmod +x "$WORK/lean-cfront-$mode"
  for t in $HEADER_TESTS; do
    if LEAN_CFRONT="$WORK/lean-cfront-$mode" bash "$ROOT/tests/headers/$t.sh" > "$WORK/h.txt" 2>&1; then
      echo "ok tests/headers/$t.sh with --cpp=$mode"
    else
      echo "FAIL tests/headers/$t.sh with --cpp=$mode"; grep -i 'fail' "$WORK/h.txt" | head -10; fail=1
    fi
  done
done

[ $fail = 0 ] && echo "preprocessor agreement: all agree"
exit $fail
