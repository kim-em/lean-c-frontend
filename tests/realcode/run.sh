#!/usr/bin/env bash
# Real code (PLAN.md, Testing 9): fetch pinned releases, verify their
# checksums, and for every translation unit:
#  - it passes the reconstruction test with both preprocessors
#    (`--emit=reconstruct`, PLAN.md, Source fidelity);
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
# the number of processors, at most 8). The helpers are in lib.sh; musl and
# libc-test are in musl.sh.
. "$(dirname "$0")/lib.sh"

# zlib 1.3.1 (zlib licence).
if staged_skipped zlib; then :
elif fetch zlib-1.3.1.tar.gz https://github.com/madler/zlib/releases/download/v1.3.1/zlib-1.3.1.tar.gz \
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

# Lua 5.4.7 (MIT), and its test suite, with its default jump table in
# lvm.c (LUA_USE_JUMPTABLE: GNU labels as values, `&&label` and `goto *e`).
if staged_skipped Lua; then :
elif fetch lua-5.4.7.tar.gz https://www.lua.org/ftp/lua-5.4.7.tar.gz \
    9fbf5e28ef86c69858f6d3d34eccc32e911c1a28b4120ff3e84aaa70cfbf1e30; then
  src=$(unpack "$CACHE/lua-5.4.7.tar.gz") || { echo "FAIL extracting Lua"; fail=1; }
  d="$src/lua-5.4.7/src"; o="$work/lua"
  units Lua "$d" "$o" gnu17 lib -DLUA_COMPAT_5_3 -DLUA_USE_LINUX -- $(cd "$d" 2>/dev/null && ls *.c)
  # The staged oracle hashes the units again as tests/cpp/agree.sh
  # elaborates them, without the jump table (#501).
  if [ -n "${STAGED_HASHES:-}" ]; then
    staged_hash_config Lua "$d" gnu17 -DLUA_COMPAT_5_3 -DLUA_USE_LINUX -DLUA_USE_JUMPTABLE=0 -- $(cd "$d" 2>/dev/null && ls *.c)
  fi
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
# queries); and sqlite3.c under the profile that rejects atomics, where
# that answer is 0.
if staged_skipped SQLite; then :
elif fetch sqlite-amalgamation-3470200.zip https://www.sqlite.org/2024/sqlite-amalgamation-3470200.zip \
    aa73d8748095808471deaa8e6f34aa700e37f2f787f4425744f53fdd15a89c40; then
  src=$(unpack "$CACHE/sqlite-amalgamation-3470200.zip") || { echo "FAIL extracting SQLite"; fail=1; }
  d="$src/sqlite-amalgamation-3470200"; o="$work/sqlite"
  units SQLite "$d" "$o" gnu17 lib -- sqlite3.c shell.c
  # The staged oracle hashes sqlite3.c in the two other configurations
  # this script elaborates it in (below), and both units as
  # tests/cpp/agree.sh elaborates them, single-threaded, as entries of
  # their own (#501).
  if [ -n "${STAGED_HASHES:-}" ]; then
    staged_hash_config SQLite "$d" gnu17 --reject=atomics -- sqlite3.c
    staged_hash_config SQLite "$d" gnu17 --reject=atomics -DSQLITE_MEMORY_BARRIER= -- sqlite3.c
    staged_hash_config SQLite "$d" gnu17 -DSQLITE_THREADSAFE=0 -- sqlite3.c shell.c
  fi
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
  # PLAN.md, Testing 11: under 2 seconds on a typical CI runner and 1 GB
  # (here including probing the host compiler and preprocessing). The time
  # is in calibration units (decision 92): 15.75 units are 2 s on the
  # median CI runner, whose calibration takes 127 ms (the derivation is in
  # tests/perf/budget.py, MEDIAN_CALIBRATION_MS). Not when hashing for the
  # staged oracle.
  if [ -z "${STAGED_HASHES:-}" ]; then
    echo -n "sqlite3.c budget: "
    python3 -I "$ROOT/tests/perf/budget.py" --units="$BIN" 15.75 1024 \
      "$BIN" -std=gnu17 -w "$d/sqlite3.c" || fail=1
    # The same, writing the JSON encoding (48 MB). This budget is ours, not
    # PLAN.md's: about 1.3 times the summary run's time on CI runners, with
    # headroom; 23.6 units are 3 s on the median runner.
    echo -n "sqlite3.c budget with --emit=json: "
    python3 -I "$ROOT/tests/perf/budget.py" --units="$BIN" 23.6 1024 \
      "$BIN" -std=gnu17 -w --emit=json -o "$work/sqlite3.json" "$d/sqlite3.c" || fail=1
    # Under the profile that rejects atomics (#330), with both
    # preprocessors: __has_extension(c_atomic) is 0, so SQLite takes its
    # plain loads and stores (SQLITE_ATOMIC_INTRINSICS 0), and the one
    # rejection left is sqlite3MemoryBarrier's __sync_synchronize, which
    # SQLite chooses by its GCC_VERSION (the frontend's __GNUC__ is 4.2.1),
    # not by a feature test; with its own override, SQLITE_MEMORY_BARRIER
    # defined empty, sqlite3.c elaborates without errors.
    for cpp in internal external; do
      "$BIN" --cpp=$cpp -std=gnu17 -w --reject=atomics "$d/sqlite3.c" > "$work/sqlite-atomics.out" 2>&1
      st=$?; errs=$(grep -c ': error: ' "$work/sqlite-atomics.out")
      if [ $st = 1 ] && [ "$errs" = 1 ] &&
          grep -q 'sqlite3\.c:29650:[0-9]*: error: .*(__sync_synchronize) \[profile\.atomics\]' "$work/sqlite-atomics.out"; then
        echo "ok SQLite: under --reject=atomics [--cpp=$cpp], only __sync_synchronize is rejected"
      else
        echo "FAIL SQLite: under --reject=atomics [--cpp=$cpp], exit $st with $errs errors, expected one, at __sync_synchronize:"
        grep ': error: ' "$work/sqlite-atomics.out" | head -5 | sed 's/^/  /'; fail=1
      fi
      if "$BIN" --cpp=$cpp -std=gnu17 -w --reject=atomics -DSQLITE_MEMORY_BARRIER= "$d/sqlite3.c" > "$work/sqlite-atomics.out" 2>&1; then
        echo "ok SQLite: sqlite3.c elaborates under --reject=atomics with -DSQLITE_MEMORY_BARRIER= [--cpp=$cpp]"
      else
        echo "FAIL SQLite: sqlite3.c under --reject=atomics with -DSQLITE_MEMORY_BARRIER= [--cpp=$cpp]:"
        grep ': error: ' "$work/sqlite-atomics.out" | head -5 | sed 's/^/  /'; fail=1
      fi
    done
  fi
else fail=1; fi

# c-testsuite single-exec tests (MIT; some cases are LGPL, from TinyCC:
# fetched, never committed). Exclusions, each with its reason:
#   00144  `p = i ? 0 : (const void *)0;` discards a qualifier, a constraint
#          violation (C11 6.5.16.1p1) that PLAN.md makes an error;
#   00210  the `stdcall` attribute changes the ABI (rejected by PLAN.md).
# The staged oracle hashes them too, as c-testsuite-excluded (#502).
# (00216, which initialises flexible array members of static objects, is
# not excluded: PLAN.md accepts that GNU extension since #214, #582.)
CTS=5c7275656d751de0e68b2d340a95b5681858ed07
cts_excluded=(00144.c 00210.c)
if staged_skipped c-testsuite && staged_skipped c-testsuite-excluded; then :
elif fetch "c-testsuite-$CTS.tar.gz" "https://github.com/c-testsuite/c-testsuite/archive/$CTS.tar.gz" \
    010008bf4b5671f947ae7e8d693a1c959a4a4d795fa7227c0abb1f95de45f7e7; then
  src=$(unpack "$CACHE/c-testsuite-$CTS.tar.gz") || { echo "FAIL extracting c-testsuite"; fail=1; }
  d="$src/c-testsuite-$CTS/tests/single-exec"
  units c-testsuite "$d" "$work/cts" gnu17 prog -- $(cd "$d" 2>/dev/null && ls *.c | grep -v -x -F -f <(printf '%s\n' "${cts_excluded[@]}"))
  if [ -n "${STAGED_HASHES:-}" ]; then
    for f in "${cts_excluded[@]}"; do [ -f "$d/$f" ] || { echo "FAIL c-testsuite: excluded file $f is not a test"; fail=1; }; done
    staged_hash_excluded c-testsuite-excluded "$d" gnu17 -- "${cts_excluded[@]}"
  fi
  [ $units_ok = 1 ] && echo "ok c-testsuite: every program prints its expected output and exits with 0, built from --emit=c and from the original"
else fail=1; fi

[ -n "${STAGED_HASHES:-}" ] && staged_finish run.sh
[ $fail = 0 ] && echo "real code: all passed"
exit $fail
