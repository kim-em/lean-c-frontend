#!/usr/bin/env bash
# Real code (PLAN.md, Testing 9): fetch pinned releases, verify their
# checksums, and for every translation unit:
#  - it elaborates without errors and passes the checker (`--emit=c`, which
#    runs the checker), and its JSON encoding decodes to the same program;
#  - the --emit=c output elaborates again without any diagnostic, to the
#    same declarations, composite and enum tables, static data and
#    normalised function bodies as the original (`--emit=decls`, under the
#    normalisation of docs/AST.md; PLAN.md, Testing 6), and printing it
#    again gives the same text;
#  - GCC compiles the --emit=c output (-O0 -std=gnu17, PLAN.md, Outputs;
#    -Werror=implicit-function-declaration, and without GCC's warning that an
#    inline definition refers to internal linkage), and the external symbols
#    it defines (nm -g) are those of the original compiled by GCC.
# Then each project's own tests run against the programs linked from the
# --emit=c output, and against the programs GCC builds from the original
# sources with the same flags (the reference); the results must agree:
#  - zlib: example, and minigzip at several levels and strategies (the
#    compressed bytes identical, and each build decompressing the other's);
#  - Lua: the test suite in its basic mode (`lua -e"_U=true" all.lua`);
#  - SQLite: the shell running tests/realcode/sqlite-smoke.sql on a database
#    file;
#  - c-testsuite: each program's output is its `.expected` file, and it
#    exits with 0 (the suite's own runner, runners/single-exec/posix).
# The round trip through the core is lean-verified-c-compiler's test.
# Sources are fetched at test time and never committed. Each archive is
# extracted into a new, empty directory.
#
# Units are processed in parallel: CFRONTEND_REALCODE_JOBS jobs (default
# the number of processors, at most 8).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
NM="${NM:-nm}"
CACHE="${CFRONTEND_REALCODE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/cfrontend/realcode}"
JOBS="${CFRONTEND_REALCODE_JOBS:-$(n=$(nproc 2>/dev/null || echo 2); [ "$n" -gt 8 ] && n=8; echo "$n")}"
mkdir -p "$CACHE"
fail=0
export BIN GCC NM

fetch() { # name url sha256
  local f="$CACHE/$1"
  if [ ! -f "$f" ] || ! echo "$3  $f" | sha256sum -c --quiet - 2>/dev/null; then
    curl -sSfL --retry 3 -o "$f.tmp" "$2" || { echo "FAIL fetching $2"; return 1; }
    mv "$f.tmp" "$f"
  fi
  echo "$3  $f" | sha256sum -c --quiet - || { echo "FAIL checksum of $1"; rm -f "$f"; return 1; }
}

# unpack ARCHIVE: extracts into a new, empty directory and prints its path.
unpack() {
  local d
  d=$(mktemp -d "$work/src.XXXXXX") || return 1
  case $1 in
    *.zip) python3 -I -c "import zipfile,sys; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])" "$1" "$d" ;;
    *) tar xzf "$1" -C "$d" ;;
  esac || return 1
  echo "$d"
}

# unit LABEL DIR OUT STD KIND FILE FLAGS...: the checks of one translation unit
# FILE (relative to DIR), with its outputs in OUT: OUT/NAME.c (the --emit=c
# output), OUT/NAME.o (it compiled) and OUT/ref/NAME.o (the original
# compiled). KIND `prog` (c-testsuite) also links and runs both against
# FILE.expected. Prints one FAIL line (and details) and returns 1 on
# failure.
unit() {
  # (A worker is a new shell: the script's options do not reach it.)
  set -o pipefail
  local label=$1 dir=$2 out=$3 std=$4 kind=$5 f=$6; shift 6
  local name b e
  name="$label/$f"; b=$(basename "$f" .c); e="$out/$b"
  bad() { echo "FAIL $name: $1"; [ -n "${2:-}" ] && head -5 "$2" | sed 's/^/  /'; return 1; }
  cd "$dir" || { bad "no directory $dir"; return 1; }
  "$BIN" --cc="$GCC" -std="$std" "$@" -w --emit=c "$f" -o "$e.c" 2> "$e.err" ||
    { bad "--emit=c failed" "$e.err"; return 1; }
  # The JSON encoding decodes to the same program (PLAN.md, Testing 6).
  "$BIN" --cc="$GCC" -std="$std" "$@" -w --emit=json-roundtrip "$f" > /dev/null 2> "$e.err" ||
    { bad "JSON round trip" "$e.err"; return 1; }
  # The output elaborates again without diagnostics, to the same text.
  "$BIN" --cc="$GCC" -std=gnu17 --emit=c "$e.c" -o "$e.2.c" 2> "$e.err" ||
    { bad "the --emit=c output does not elaborate" "$e.err"; return 1; }
  [ -s "$e.err" ] && { bad "the --emit=c output elaborates with diagnostics" "$e.err"; return 1; }
  cmp -s "$e.c" "$e.2.c" || { bad "printing the --emit=c output again changes it"; return 1; }
  rm -f "$e.2.c"
  # The output is the same program as the original, normalised.
  "$BIN" --cc="$GCC" -std="$std" "$@" -w --emit=decls "$f" > "$e.d0" 2> "$e.err" &&
    "$BIN" --cc="$GCC" -std=gnu17 --emit=decls "$e.c" > "$e.d1" 2>> "$e.err" ||
    { bad "--emit=decls failed" "$e.err"; return 1; }
  diff -u "$e.d0" "$e.d1" > "$e.err" ||
    { bad "the --emit=c output elaborates to another program (--emit=decls)" "$e.err"; return 1; }
  rm -f "$e.d0" "$e.d1"
  "$GCC" -O0 -std=gnu17 -Werror=implicit-function-declaration -c "$e.c" -o "$e.o" 2> "$e.err" ||
    { bad "GCC rejects the --emit=c output" "$e.err"; return 1; }
  if grep -q 'in inline function .* which is not static' "$e.err"; then
    bad "the --emit=c output refers to internal linkage from an inline definition" "$e.err"; return 1
  fi
  "$GCC" -O0 -std="$std" "$@" -w -c "$f" -o "$out/ref/$b.o" 2> "$e.err" ||
    { bad "GCC rejects the original" "$e.err"; return 1; }
  local s1 s2
  "$NM" -g --defined-only "$out/ref/$b.o" > "$e.nm0" 2> "$e.err" &&
    "$NM" -g --defined-only "$e.o" > "$e.nm1" 2>> "$e.err" ||
    { bad "the symbol inventory failed ($NM)" "$e.err"; return 1; }
  s1=$(awk 'NF { print $(NF-1), $NF }' "$e.nm0"); s2=$(awk 'NF { print $(NF-1), $NF }' "$e.nm1")
  [ "$s1" = "$s2" ] || { diff <(echo "$s1") <(echo "$s2") > "$e.err"; bad "the defined external symbols differ" "$e.err"; return 1; }
  if [ "$kind" = prog ]; then
    # c-testsuite's runner: stdout and stderr together are the expected
    # output, and the exit status is 0.
    local x
    for x in "$e" "$out/ref/$b"; do
      "$GCC" -o "$x.bin" "$x.o" -lm 2> "$e.err" || { bad "linking $x.o failed" "$e.err"; return 1; }
      local who="the --emit=c build" rc=0
      [ "$x" = "$e" ] || who="GCC's build of the original"
      (cd "$out" && timeout -k 5 60 "$x.bin" > "$x.output" 2>&1) || rc=$?
      [ $rc = 0 ] || { bad "$who exits with $rc"; return 1; }
      diff -u "$f.expected" "$x.output" > "$e.err" ||
        { bad "$who: output differs from $f.expected" "$e.err"; return 1; }
    done
  fi
  return 0
}
export -f unit

# units LABEL DIR OUT STD KIND FLAGS... -- FILES...: `unit` on every file, JOBS at
# a time. An empty list of files is a failure: it means that the extraction,
# or the layout of the sources, is not what this script expects. Sets
# `units_ok` when all passed.
units() {
  local label=$1 dir=$2 out=$3 std=$4 kind=$5; shift 5
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  units_ok=0
  if [ ! -d "$dir" ] || [ $# -eq 0 ]; then
    echo "FAIL $label: no translation units found in $dir"; fail=1; return
  fi
  mkdir -p "$out/ref"
  local t0=$SECONDS log="$out/units.log" xs=0
  printf '%s\0' "$@" | xargs -0 -I{} -P "$JOBS" bash -c 'unit "$@"' _ "$label" "$dir" "$out" "$std" "$kind" {} "${flags[@]}" > "$log" 2>&1 || xs=1
  local nf
  nf=$(grep -c '^FAIL' "$log")
  cat "$log"
  if [ "$nf" = 0 ] && [ $xs = 0 ]; then
    units_ok=1
    echo "ok $label: $# translation units elaborated, checked, round-tripped through --emit=c and compiled ($((SECONDS - t0)) s)"
  else
    echo "FAIL $label: $nf of $# translation units failed"; fail=1
  fi
}

# same NAME FILE1 FILE2: the two results agree.
same() {
  if ! cmp -s "$2" "$3"; then
    echo "FAIL $1: the --emit=c build and the reference differ:"; diff "$2" "$3" | head -20 | sed 's/^/  /'; fail=1; return 1
  fi
}

work=$(mktemp -d); trap 'rm -rf "$work"' EXIT

# zlib 1.3.1 (zlib licence).
if fetch zlib-1.3.1.tar.gz https://github.com/madler/zlib/releases/download/v1.3.1/zlib-1.3.1.tar.gz \
    9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23; then
  src=$(unpack "$CACHE/zlib-1.3.1.tar.gz") || { echo "FAIL extracting zlib"; fail=1; }
  d="$src/zlib-1.3.1"; o="$work/zlib"
  units zlib "$d" "$o" gnu17 lib -I. -DZ_HAVE_UNISTD_H -- $(cd "$d" 2>/dev/null && ls *.c) test/example.c test/minigzip.c
  if [ $units_ok = 1 ]; then
    zok=1
    lib=$(cd "$d" && ls *.c | sed 's/\.c$/.o/')
    for b in "$o" "$o/ref"; do
      for p in example minigzip; do
        (cd "$b" && "$GCC" -o "$p" "$p.o" $lib) || { echo "FAIL zlib: linking $b/$p"; fail=1; zok=0; }
      done
    done
    if [ $zok = 1 ]; then
      # zlib's own tests (its Makefile's `test`): example, and minigzip
      # compressing and decompressing.
      for b in "$o" "$o/ref"; do
        mkdir -p "$b/run"
        (cd "$b/run" && timeout -k 5 120 "$b/example" "$b/run/foo.gz") > "$b/example.out" 2>&1 ||
          { echo "FAIL zlib: $b/example exits with $?"; fail=1; zok=0; }
        # (`set -o pipefail`: each stage's status counts.)
        echo "hello world" | timeout -k 5 60 "$b/minigzip" | timeout -k 5 60 "$b/minigzip" -d > "$b/hello.out" 2>&1 &&
          [ "$(cat "$b/hello.out")" = "hello world" ] || { echo "FAIL zlib: $b/minigzip on hello world"; fail=1; zok=0; }
      done
      same "zlib example" "$o/example.out" "$o/ref/example.out" || zok=0
      # minigzip on a larger input: the compressed bytes agree, and each
      # build decompresses the other's.
      cat "$d"/*.c "$d"/*.h > "$work/zlib-input"
      for lv in -1 -6 -9 -f -h -r; do
        timeout -k 5 120 "$o/minigzip" $lv < "$work/zlib-input" > "$work/z-emit$lv.gz" &&
          timeout -k 5 120 "$o/ref/minigzip" $lv < "$work/zlib-input" > "$work/z-ref$lv.gz" &&
          same "zlib minigzip $lv" "$work/z-emit$lv.gz" "$work/z-ref$lv.gz" &&
          timeout -k 5 120 "$o/minigzip" -d < "$work/z-ref$lv.gz" | cmp -s - "$work/zlib-input" &&
          timeout -k 5 120 "$o/ref/minigzip" -d < "$work/z-emit$lv.gz" | cmp -s - "$work/zlib-input" ||
          { echo "FAIL zlib: minigzip $lv"; fail=1; zok=0; }
      done
      [ $zok = 1 ] && echo "ok zlib: example and minigzip (6 modes) agree with the reference"
    fi
  fi
else fail=1; fi

# Lua 5.4.7 (MIT), and its test suite. LUA_USE_JUMPTABLE=0: the jump table
# needs computed goto (`&&label`), which PLAN.md does not accept.
if fetch lua-5.4.7.tar.gz https://www.lua.org/ftp/lua-5.4.7.tar.gz \
    9fbf5e28ef86c69858f6d3d34eccc32e911c1a28b4120ff3e84aaa70cfbf1e30; then
  src=$(unpack "$CACHE/lua-5.4.7.tar.gz") || { echo "FAIL extracting Lua"; fail=1; }
  d="$src/lua-5.4.7/src"; o="$work/lua"
  units Lua "$d" "$o" gnu17 lib -DLUA_COMPAT_5_3 -DLUA_USE_LINUX -DLUA_USE_JUMPTABLE=0 -- $(cd "$d" 2>/dev/null && ls *.c)
  if [ $units_ok = 1 ] && fetch lua-5.4.7-tests.tar.gz https://www.lua.org/tests/lua-5.4.7-tests.tar.gz \
      8a4898ffe4c7613c8009327a0722db7a41ef861d526c77c5b46114e59ebf811e; then
    lok=1
    # The interpreter, as the Makefile's `linux` target links it (luac.c is
    # the separate compiler).
    core=$(cd "$d" && ls *.c | grep -v '^luac\.c$' | sed 's/\.c$/.o/')
    for b in "$o" "$o/ref"; do
      (cd "$b" && "$GCC" -o lua $core -lm -Wl,-E -ldl) || { echo "FAIL Lua: linking $b/lua"; fail=1; lok=0; }
    done
    if [ $lok = 1 ]; then
      # The basic mode (https://www.lua.org/tests/), each run in its own copy
      # of the suite. It passes when it prints "final OK"; the two runs also
      # go through the same files and tests (the rest of the logs has times,
      # memory use and figures from randomly seeded runs).
      for b in "$o" "$o/ref"; do
        t=$(unpack "$CACHE/lua-5.4.7-tests.tar.gz") || { echo "FAIL extracting the Lua tests"; fail=1; lok=0; continue; }
        # Without the caller's LUA_INIT hooks.
        (cd "$t/lua-5.4.7-tests" && timeout -k 10 900 env -u LUA_INIT -u LUA_INIT_5_4 "$b/lua" -e"_U=true" all.lua) > "$b/tests.log" 2>&1 ||
          { echo "FAIL Lua: the test suite with $b/lua exits with $?:"; tail -5 "$b/tests.log" | sed 's/^/  /'; fail=1; lok=0; }
        grep -q '^final OK' "$b/tests.log" || { echo "FAIL Lua: no final OK with $b/lua"; fail=1; lok=0; }
        # (A test's random choice, `testing short-circuit optimizations (1)`,
        # is dropped.)
        grep -E '^(testing |\*\*\*\*\* FILE |OK$|final OK)' "$b/tests.log" | sed 's/ ([0-9]*)$//' > "$b/tests.cmp"
      done
      same "Lua test suite" "$o/tests.cmp" "$o/ref/tests.cmp" || lok=0
      # The suite ran: all.lua runs 26 files and 51 groups of tests in this
      # mode (5.4.7).
      nfiles=$(grep -c '^\*\*\*\*\* FILE' "$o/tests.cmp"); ngroups=$(grep -c '^testing ' "$o/tests.cmp")
      if [ "$nfiles" -lt 26 ] || [ "$ngroups" -lt 51 ]; then
        echo "FAIL Lua: the test suite ran $nfiles files and $ngroups test groups (expected at least 26 and 51)"; fail=1; lok=0
      fi
      [ $lok = 1 ] && echo "ok Lua: the test suite in basic mode passes ($nfiles files, $ngroups test groups, final OK), as with the reference"
    fi
  elif [ $units_ok = 1 ]; then fail=1; fi
else fail=1; fi

# SQLite 3.47.2 amalgamation and shell (public domain), in the default
# thread-safe configuration (pthread mutexes, __sync_synchronize), with its
# atomic intrinsics (__atomic_load_n and __atomic_store_n, which it uses
# because __has_extension(c_atomic) is 1; docs/PREPROCESSING.md, Feature
# queries).
if fetch sqlite-amalgamation-3470200.zip https://www.sqlite.org/2024/sqlite-amalgamation-3470200.zip \
    aa73d8748095808471deaa8e6f34aa700e37f2f787f4425744f53fdd15a89c40; then
  src=$(unpack "$CACHE/sqlite-amalgamation-3470200.zip") || { echo "FAIL extracting SQLite"; fail=1; }
  d="$src/sqlite-amalgamation-3470200"; o="$work/sqlite"
  units SQLite "$d" "$o" gnu17 lib -- sqlite3.c shell.c
  if [ $units_ok = 1 ]; then
    sok=1
    for b in "$o" "$o/ref"; do
      (cd "$b" && "$GCC" -o sqlite3 shell.o sqlite3.o -lpthread -ldl -lm) || { echo "FAIL SQLite: linking $b/sqlite3"; fail=1; sok=0; }
    done
    if [ $sok = 1 ]; then
      for b in "$o" "$o/ref"; do
        mkdir -p "$b/run"
        # `-init /dev/null`: without the caller's ~/.sqliterc.
        timeout -k 5 300 "$b/sqlite3" -init /dev/null -bail "$b/run/smoke.db" < "$ROOT/tests/realcode/sqlite-smoke.sql" > "$b/smoke.out" 2>&1 ||
          { echo "FAIL SQLite: the smoke query with $b/sqlite3 exits with $?:"; tail -5 "$b/smoke.out" | sed 's/^/  /'; fail=1; sok=0; }
      done
      same "SQLite smoke query" "$o/smoke.out" "$o/ref/smoke.out" || sok=0
      # The script's output: 53 lines.
      nl=$(wc -l < "$o/smoke.out")
      [ "$nl" = 53 ] || { echo "FAIL SQLite: the smoke query printed $nl lines, expected 53"; fail=1; sok=0; }
      [ $sok = 1 ] && echo "ok SQLite: the smoke query ($nl lines) agrees with the reference"
    fi
  fi
  # PLAN.md, Testing 11: under 2 seconds and 1 GB (here including
  # probing the host compiler and preprocessing).
  echo -n "sqlite3.c budget: "
  python3 -I "$ROOT/tests/perf/budget.py" 2 1024 \
    "$BIN" -std=gnu17 -w "$d/sqlite3.c" || fail=1
  # The same, writing the JSON encoding (48 MB). This budget is ours, not
  # PLAN.md's: about 1.3 times the summary run's time on CI runners, with
  # headroom for the slower ones.
  echo -n "sqlite3.c budget with --emit=json: "
  python3 -I "$ROOT/tests/perf/budget.py" 3 1024 \
    "$BIN" -std=gnu17 -w --emit=json -o "$work/sqlite3.json" "$d/sqlite3.c" || fail=1
else fail=1; fi

# c-testsuite single-exec tests (MIT; some cases are LGPL, from TinyCC:
# fetched, never committed). Exclusions, each with its reason:
#   00144  `p = i ? 0 : (const void *)0;` discards a qualifier, a constraint
#          violation (C11 6.5.16.1p1) that PLAN.md makes an error;
#   00204  long double values (PLAN.md, Accepted language);
#   00210  the `stdcall` attribute changes the ABI (rejected by PLAN.md);
#   00216  initialises a flexible array member, a GNU extension not
#          supported.
CTS=5c7275656d751de0e68b2d340a95b5681858ed07
if fetch "c-testsuite-$CTS.tar.gz" "https://github.com/c-testsuite/c-testsuite/archive/$CTS.tar.gz" \
    010008bf4b5671f947ae7e8d693a1c959a4a4d795fa7227c0abb1f95de45f7e7; then
  src=$(unpack "$CACHE/c-testsuite-$CTS.tar.gz") || { echo "FAIL extracting c-testsuite"; fail=1; }
  d="$src/c-testsuite-$CTS/tests/single-exec"
  units c-testsuite "$d" "$work/cts" gnu17 prog -- $(cd "$d" 2>/dev/null && ls *.c | grep -v -E '^(00144|00204|00210|00216)\.c$')
  [ $units_ok = 1 ] && echo "ok c-testsuite: every program prints its expected output and exits with 0, built from --emit=c and from the original"
else fail=1; fi

[ $fail = 0 ] && echo "real code: all passed"
exit $fail
