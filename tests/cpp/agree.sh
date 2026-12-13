#!/usr/bin/env bash
# Agreement of the built-in preprocessor (--cpp=internal) with the external
# one (--cpp=external) (docs/PREPROCESSING.md, "The agreement test"; PLAN.md,
# Testing 8). For each translation unit both preprocessors run with the same
# options and their outputs are lexed by the frontend's lexer; the tokens,
# with their presumed file and line and their system-header flag, must be
# the same (tests/CFrontendTests/CppAgree.lean). Where both fail, their
# errors must be at the same places. Unless said otherwise, both run as in
# normal use: the built-in preprocessor answers `__has_attribute` and
# `__has_c_attribute` for this frontend, the external one for the host.
#
#  1. every .c file under tests/, in its dialect (`-std=` on its first line,
#     gnu17 otherwise), also elaborating both texts;
#  2. every standard header in every dialect;
#  3. the real code in the cache of tests/realcode/run.sh, if it has been
#     fetched (this script never fetches): as in normal use, except for the
#     translation units in QUERY_DIFFERENCES, which test an attribute that
#     the host has and this frontend does not honour; those must differ in
#     normal use (so the exception cannot outlive its reason) and agree
#     with the host's answers for both (`cpp-agree --host-queries`), as must
#     every other real-code translation unit;
#  4. a mutation self-test: each kind of change to the internal output must
#     be reported as a mismatch, on a fixture that agrees unmutated;
#  5. `lean-cfront --cpp=internal` against `lean-cfront --cpp=external` on the
#     corpus, the header translation units and the real code: the same
#     `--emit=summary` output, exit status and non-preprocessor diagnostics
#     (identifier, file and line: columns are exact with --cpp=internal and
#     columns of the preprocessed text with --cpp=external);
#  6. the header tests (tests/headers/*.sh: macro values, <tgmath.h>, the
#     frontend's own headers and the rest) with each preprocessor.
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

# Translation units that test `__has_attribute` for an attribute the host has
# and the frontend ignores, so that the two preprocessors take different
# paths in normal use (their elaborated programs must still agree, 5):
#   sqlite3.c: `__has_attribute(fallthrough)` selects
#   `__attribute__((fallthrough));` with GCC and an empty statement here.
QUERY_DIFFERENCES="sqlite3.c"

stdof() {
  local s
  s=$(head -1 "$1" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p')
  echo "${s:-gnu17}"
}

# agree DIR FLAGS... -- FILES...
agree() {
  local dir=$1; shift
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  if [ $# = 0 ]; then echo "FAIL: no translation units"; fail=1; return; fi
  if ! (cd "$dir" && "$AGREE" "${flags[@]}" "$@") > "$WORK/agree.txt" 2>&1; then
    grep -v '^ok ' "$WORK/agree.txt" | cut -c1-600 | head -20; fail=1
  else
    tail -1 "$WORK/agree.txt"
  fi
}

# differ DIR FLAGS... -- FILE: the file must disagree (and nothing else go wrong).
differ() {
  local dir=$1; shift
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  (cd "$dir" && "$AGREE" "${flags[@]}" "$@") > "$WORK/agree.txt" 2>&1; local c=$?
  if [ $c = 1 ] && grep -q '^MISMATCH ' "$WORK/agree.txt"; then
    echo "differs as expected: $*"
  else
    echo "FAIL: $* was expected to differ in normal use (exit $c); remove it from QUERY_DIFFERENCES"
    tail -3 "$WORK/agree.txt"; fail=1
  fi
}

# The non-preprocessor diagnostics of a run: identifier, file and line.
diags() {
  grep -E '\[[a-z]' "$1" | grep -v -E '\[cpp\.[a-z.-]*\]$' \
    | sed -E 's/^(.*:[0-9]+):[0-9]+: /\1: /' | sort || true
}

# same DIR FLAGS... -- FILES...: elaboration agrees.
same() {
  local dir=$1; shift
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  local n=0 bad=0
  if [ $# = 0 ]; then echo "FAIL: no translation units"; fail=1; return; fi
  for f in "$@"; do
    (cd "$dir" && "$BIN" --cpp=external "${flags[@]}" --emit=summary "$f" > "$WORK/e.out" 2> "$WORK/e.err"); local ce=$?
    (cd "$dir" && "$BIN" --cpp=internal "${flags[@]}" --emit=summary "$f" > "$WORK/i.out" 2> "$WORK/i.err"); local ci=$?
    # Exit statuses from 126 on are failures to run, or crashes.
    if [ $ce -ge 126 ] || [ $ci -ge 126 ]; then
      echo "FAIL elaboration of $f ${flags[*]}: exit $ce external, $ci internal"; bad=1
    elif [ $ce != $ci ] || ! cmp -s "$WORK/e.out" "$WORK/i.out" \
        || [ "$(diags "$WORK/e.err")" != "$(diags "$WORK/i.err")" ]; then
      echo "FAIL elaboration of $f ${flags[*]}: exit $ce external, $ci internal"
      diff <(cat "$WORK/e.out"; diags "$WORK/e.err") <(cat "$WORK/i.out"; diags "$WORK/i.err") | head -10
      bad=1
    fi
    n=$((n+1))
  done
  [ $bad = 0 ] && echo "ok elaboration: $n translation units" || fail=1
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
mapfile -t corpus < <(find tests -name '*.c' | sort)
[ ${#corpus[@]} -gt 100 ] || { echo "FAIL: only ${#corpus[@]} corpus files found"; fail=1; }
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
  files=()
  for f in "${corpus[@]}"; do [ "$(stdof "$f")" = $std ] && files+=("$f"); done
  [ ${#files[@]} = 0 ] && continue
  echo -n "corpus [-std=$std]: "
  agree "$ROOT" --elaborate -std=$std -- "${files[@]}"
done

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
[ ${#realcode[@]} = 0 ] && echo "real code: not in the cache (run tests/realcode/run.sh), skipped"
# The C files of a directory (rcrun fails the run when there are none, since
# an empty list would pass).
cfiles() { (cd "$1" 2>/dev/null && ls -- *.c 2>/dev/null) || true; }
# rcrun FUNCTION [FLAGS...]: FUNCTION DIR FLAGS... PROJECT-FLAGS... -- FILES... for
# each project (without the files of QUERY_DIFFERENCES when NORMAL=1).
rcrun() {
  local fn=$1; shift
  local d files f keep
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
    esac
    if [ -z "$(cfiles "$d")" ]; then echo "FAIL: no C files in $d"; fail=1; continue; fi
    if [ "${NORMAL:-0}" = 1 ]; then
      keep=""
      for f in $files; do
        case " $QUERY_DIFFERENCES " in *" $f "*) differ "$d" "${pflags[@]}" -- "$f";;
          *) keep="$keep $f";; esac
      done
      files=$keep
    fi
    echo -n "$p: "
    # shellcheck disable=SC2086
    $fn "$d" "$@" "${pflags[@]}" -- $files
  done
}
echo "real code, as in normal use:"
NORMAL=1 rcrun agree --elaborate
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
fi

# 5. Elaboration with either preprocessor, from the command line.
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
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
echo "real code:"
rcrun same

# 6. The header tests with each preprocessor (scripts/test.sh runs them with
# the default one too).
for mode in internal external; do
  printf '#!/bin/sh\nexec "%s" --cpp=%s "$@"\n' "$BIN" "$mode" > "$WORK/lean-cfront-$mode"
  chmod +x "$WORK/lean-cfront-$mode"
  for t in run limits tgmath own-headers stdarg-stddef math; do
    if LEAN_CFRONT="$WORK/lean-cfront-$mode" bash "$ROOT/tests/headers/$t.sh" > "$WORK/h.txt" 2>&1; then
      echo "ok tests/headers/$t.sh with --cpp=$mode"
    else
      echo "FAIL tests/headers/$t.sh with --cpp=$mode"; grep -i 'fail' "$WORK/h.txt" | head -10; fail=1
    fi
  done
done

[ $fail = 0 ] && echo "preprocessor agreement: all agree"
exit $fail
