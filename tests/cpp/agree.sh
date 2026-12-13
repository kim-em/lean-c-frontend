#!/usr/bin/env bash
# Agreement of the built-in preprocessor (--cpp=internal) with the external
# one (docs/PREPROCESSING.md, "The built-in preprocessor"; PLAN.md,
# Testing 8). For each translation unit both preprocessors run with the same
# options and their outputs are lexed by the frontend's lexer; the tokens,
# with their presumed file and line and their system-header flag, must be
# the same (tests/CFrontendTests/CppAgree.lean). Where both fail, their
# errors must be at the same places. The `__has_attribute` and
# `__has_c_attribute` queries are answered by the host compiler for both, so
# that the external answers are compared (`__has_builtin`, `__has_feature`
# and `__has_extension` describe the frontend with both preprocessors).
#
#  1. every .c file under tests/, in its dialect (`-std=` on its first line,
#     gnu17 otherwise);
#  2. every standard header in every dialect;
#  3. the real code in the cache of tests/realcode/run.sh, if it has been
#     fetched (this script never fetches);
#  4. a mutation self-test: each kind of change to the internal tokens must
#     be caught;
#  5. elaboration. For the corpus and the real code, the two preprocessed
#     texts (with the host's `__has_*` answers for both) must elaborate to
#     the same `--emit=summary` output with the same diagnostics
#     (`cpp-agree --elaborate`). For the corpus, `lean-cfront --cpp=internal`
#     must also give the same output, exit status and non-preprocessor
#     diagnostics as `lean-cfront --cpp=external`. (The real code is not
#     compared that way: with --cpp=internal `__has_attribute` and
#     `__has_c_attribute` describe this frontend, with --cpp=external the
#     host compiler, and real code takes other paths where the answers
#     differ.)
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
AGREE="${CPP_AGREE:-$ROOT/.lake/build/bin/cpp-agree}"
CACHE="${CFRONTEND_REALCODE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/cfrontend/realcode}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0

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
  if ! (cd "$dir" && "$AGREE" "${flags[@]}" "$@") > "$WORK/agree.txt" 2>&1; then
    grep -v '^ok ' "$WORK/agree.txt" | cut -c1-600 | head -20; fail=1
  else
    tail -1 "$WORK/agree.txt"
  fi
}

# The non-preprocessor diagnostics of a run, with their positions.
diags() { grep -E '\[[a-z]' "$1" | grep -v -E '\[cpp\.[a-z.-]*\]$' | sort || true; }

# same DIR FLAGS... -- FILES...: elaboration agrees.
same() {
  local dir=$1; shift
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  local n=0 bad=0
  for f in "$@"; do
    (cd "$dir" && "$BIN" "${flags[@]}" --emit=summary "$f" > "$WORK/e.out" 2> "$WORK/e.err"); local ce=$?
    (cd "$dir" && "$BIN" --cpp=internal "${flags[@]}" --emit=summary "$f" > "$WORK/i.out" 2> "$WORK/i.err"); local ci=$?
    if [ $ce != $ci ] || ! cmp -s "$WORK/e.out" "$WORK/i.out" \
        || [ "$(diags "$WORK/e.err")" != "$(diags "$WORK/i.err")" ]; then
      echo "FAIL elaboration of $f ${flags[*]}: exit $ce external, $ci internal"
      diff <(cat "$WORK/e.out"; diags "$WORK/e.err") <(cat "$WORK/i.out"; diags "$WORK/i.err") | head -10
      bad=1
    fi
    n=$((n+1))
  done
  [ $bad = 0 ] && echo "ok elaboration: $n translation units" || fail=1
}

# 1. The corpus, grouped by dialect.
cd "$ROOT"
mapfile -t corpus < <(find tests -name '*.c' | sort)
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
if [ -f "$CACHE/zlib-1.3.1.tar.gz" ]; then
  tar xzf "$CACHE/zlib-1.3.1.tar.gz" -C "$rc"; realcode+=(zlib)
fi
if [ -f "$CACHE/lua-5.4.7.tar.gz" ]; then
  tar xzf "$CACHE/lua-5.4.7.tar.gz" -C "$rc"; realcode+=(lua)
fi
if [ -f "$CACHE/sqlite-amalgamation-3470200.zip" ]; then
  python3 -I -c "import zipfile,sys; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])" \
    "$CACHE/sqlite-amalgamation-3470200.zip" "$rc"; realcode+=(sqlite)
fi
if [ -f "$CACHE/c-testsuite-$CTS.tar.gz" ]; then
  tar xzf "$CACHE/c-testsuite-$CTS.tar.gz" -C "$rc"; realcode+=(cts)
fi
[ ${#realcode[@]} = 0 ] && echo "real code: not in the cache (run tests/realcode/run.sh), skipped"
rcrun() {  # rcrun FUNCTION: FUNCTION DIR [--elaborate] FLAGS... -- FILES... for each project
  local d
  for p in "${realcode[@]}"; do
    case $p in
      zlib) d="$rc/zlib-1.3.1"; echo -n "zlib: "
        $1 "$d" --elaborate -std=gnu17 -I. -DZ_HAVE_UNISTD_H -- $(cd "$d" && ls *.c) test/example.c test/minigzip.c;;
      lua) d="$rc/lua-5.4.7/src"; echo -n "lua: "
        $1 "$d" --elaborate -std=gnu17 -DLUA_COMPAT_5_3 -DLUA_USE_LINUX -DLUA_USE_JUMPTABLE=0 -- $(cd "$d" && ls *.c);;
      sqlite) d="$rc/sqlite-amalgamation-3470200"; echo -n "sqlite: "
        $1 "$d" --elaborate -std=gnu17 -DSQLITE_THREADSAFE=0 -- sqlite3.c shell.c;;
      cts) d="$rc/c-testsuite-$CTS/tests/single-exec"; echo -n "c-testsuite: "
        $1 "$d" --elaborate -std=gnu17 -- $(cd "$d" && ls *.c);;
    esac
  done
}
rcrun agree

# 4. Mutation self-test: every mutation of the internal tokens is caught.
probe="$ROOT/tests/elab/ok/$(cd "$ROOT/tests/elab/ok" && ls *.c | head -1)"
for m in 1 2 3 4 5; do
  if (cd "$ROOT" && "$AGREE" --mutate=$m "$probe") > /dev/null 2>&1; then
    echo "FAIL mutation self-test: mutation $m of $probe was not caught"; fail=1
  fi
done
[ $fail = 0 ] && echo "ok mutation self-test: 5 mutations caught"

# 5. Elaboration with either preprocessor, from the command line (the
# comparison of the elaborated texts was part of 1 and 3).
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
  files=()
  for f in "${corpus[@]}"; do [ "$(stdof "$f")" = $std ] && files+=("$f"); done
  [ ${#files[@]} = 0 ] && continue
  echo -n "corpus [-std=$std]: "
  same "$ROOT" -std=$std -- "${files[@]}"
done

[ $fail = 0 ] && echo "preprocessor agreement: all agree"
exit $fail
