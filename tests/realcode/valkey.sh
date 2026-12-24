#!/usr/bin/env bash
# Valkey (PLAN.md, Testing 9: "Redis or curl, as a larger application"):
# Valkey 8.1.13 (BSD-3-Clause, its COPYING; Valkey is the BSD-licensed
# continuation of Redis 7.2), every C file that its Makefiles compile for
# the server, valkey-cli, valkey-benchmark and the unit tests, with its
# bundled dependencies, through the --emit=c round trip; then the programs
# built from the --emit=c output run Valkey's unit tests and a smoke script
# against a server, and must agree with GCC's build of the original.
#
# 1. The sources are those of src/Makefile's ENGINE_SERVER_OBJ,
#    ENGINE_CLI_OBJ and ENGINE_BENCHMARK_OBJ and its unit tests (unit/*.c),
#    read from the Makefile (not run), with the default options on Linux
#    except MALLOC=libc (no jemalloc): no TLS, RDMA or systemd. Its
#    dependencies are built as deps/Makefile builds them: hiredis's OBJ,
#    linenoise.c, Lua's `all` target (liblua.a, lua.c, luac.c and print.c),
#    hdr_histogram.c and fpconv_dtoa.c. jemalloc (not used with
#    MALLOC=libc) and fast_float (C++, used only with USE_FAST_FLOAT=yes)
#    are not built. src/release.h, which mkreleasehdr.sh makes from git and
#    the time, is written here with fixed values. The test modules of
#    tests/modules (its Makefile's TEST_MODULES, for tests/unit/moduleapi)
#    are built too, as that Makefile builds them.
# 2. Every C file goes through `unit` (lib.sh) with its Makefile's dialect
#    and flags: -std=gnu11 and the include path of deps for src/, -std=c99
#    for hiredis and hdr_histogram (with HDR_MALLOC_INCLUDE), and GCC's
#    default dialect, gnu17, for linenoise, fpconv and Lua (with LUA_ANSI,
#    ENABLE_CJSON_GLOBAL and LUA_USE_MKSTEMP); both GCC builds are -O0.
#    The files of src/ listed in valkey-exclusions.txt are not: each must
#    fail to elaborate, with exit status 1 and exactly the errors its listed
#    reasons account for (excluded.py), so that no exclusion hides another
#    error. Their objects in the --emit=c build are GCC's, from the
#    original.
# 3. Two builds are linked, as the Makefiles link them: valkey-server,
#    valkey-cli, valkey-benchmark and valkey-unit-tests (with libvalkey.a,
#    the server's objects), from the --emit=c objects (and the excluded
#    files' GCC objects), and the reference, from GCC's objects of every
#    original file. Their defined external symbols must be the same, apart
#    from those listed in valkey-ref-only.txt, which GCC's object of a file
#    defines and the --emit=c one does not, each with its reason (code for
#    GCC 5 and later; the frontend presents itself as GCC 4.2.1): `unit`
#    (lib.sh, UNIT_REF_ONLY) checks that, file by file. Each build's test
#    modules are linked from its objects of them.
# 4. Valkey's unit tests (valkey-unit-tests, every test file, with a fixed
#    seed): every test passes in both builds, and the two print the same
#    results, test by test.
# 5. The smoke test: each valkey-server (with `port 0`, so that it listens on
#    no TCP socket, only on a Unix domain socket in a new directory, mode
#    700) runs tests/realcode/valkey-smoke.txt, sent by its own valkey-cli:
#    strings, bit operations, lists, hashes, sets, sorted sets, streams,
#    HyperLogLog, geo, Lua scripts (with cjson, cmsgpack, struct and bit)
#    and functions, transactions, DEBUG RELOAD (an RDB saved and loaded
#    again) and SAVE. The two outputs (--no-raw) must be the same, with no
#    error reply, and the expected number of lines (the script prints
#    nothing that depends on the time). Every valkey-cli call has a
#    deadline. Each build's valkey-check-rdb then checks the RDB file
#    of the other build's server, and valkey-benchmark runs a short load
#    against its server. Nothing listens on a network interface.
# 6. Valkey's own test suite (tests/, in Tcl), every unit of its all_tests,
#    of unit/moduleapi (with the --emit=c build's test modules) and of the
#    older sentinel and cluster runners, but those excluded, each with its
#    reason, with the --emit=c build's programs, on 127.0.0.1 only; see
#    below. It needs tclsh.
#
# CFRONTEND_REALCODE_JOBS jobs run at a time (lib.sh).
. "$(dirname "$0")/lib.sh"
HERE="$ROOT/tests/realcode"
EXCL="$HERE/valkey-exclusions.txt"
t0=$SECONDS
VER=8.1.13

# Self-tests of valkey-flake.py, the retry guard of the unit tests (below):
# valkey-flake.log is a run with the flake (forced, by adding the partner of
# the first entry before iterating), cut to its results, assertions and
# leak reports. flake NAME WANT STATUS: the guard on $work/flake.log.
flake() {
  local got=0
  python3 -I "$HERE/valkey-flake.py" "$work/flake.log" "$3" || got=1
  if [ $got != "$2" ]; then echo "FAIL self-test: $1 (guard says $got, expected $2)"; fail=1
  else echo "ok self-test: $1"; fi
}
FL="$HERE/valkey-flake.log"
cp "$FL" "$work/flake.log"; flake "the flake is run again" 0 1
flake "a timeout is final" 1 124
flake "a crash is final" 1 139
sed '/test_safe_iterator$/a [\x1b[31mtest_sdsTest - unit/test_sds.c:42\x1b[0m] Failed assertion: x\n[\x1b[31mfail\x1b[0m] - test_sds.c:test_sdsTest' "$FL" > "$work/flake.log"
flake "the flake and another failure is final" 1 1
sed 's/Failed assertion: hashtableAdd(ht, entry + count)/Failed assertion: entry_counts[j] <= 1/' "$FL" > "$work/flake.log"
flake "another assertion in test_safe_iterator is final" 1 1
sed '$d' "$FL" > "$work/flake.log"
flake "a run that did not finish is final" 1 1
sed '/test_safe_iterator$/a [\x1b[31mserverAssert - hashtable.c:1\x1b[0m] - x' "$FL" > "$work/flake.log"
flake "a serverAssert is final" 1 1

# Not fetched when the staged collection hashes none of its projects.
if staged_skipped valkey && staged_skipped hiredis && staged_skipped linenoise && staged_skipped lua && staged_skipped hdr_histogram && staged_skipped fpconv && staged_skipped valkey-modules && staged_skipped valkey-excluded; then staged_finish valkey.sh; fi
fetch valkey-$VER.tar.gz https://github.com/valkey-io/valkey/archive/refs/tags/$VER.tar.gz \
  a7209703940c745f2b687c41d6f0b902e07037da2ba32093e9c5f29fa1fb9ccc || exit 1
src=$(unpack "$CACHE/valkey-$VER.tar.gz") || { echo "FAIL extracting Valkey"; exit 1; }
V="$src/valkey-$VER"
S="$V/src"; D="$V/deps"
[ -f "$S/Makefile" ] || { echo "FAIL Valkey: no $S/Makefile"; exit 1; }
grep -q "^#define VALKEY_VERSION \"$VER\"" "$S/version.h" || { echo "FAIL Valkey: src/version.h is not $VER"; exit 1; }
grep -q '^SPDX-License-Identifier: BSD-3-Clause' "$V/COPYING" || { echo "FAIL Valkey: COPYING is not BSD-3-Clause"; exit 1; }

# src/release.h, as mkreleasehdr.sh writes it outside a git checkout, with a
# fixed build identifier.
printf '%s\n' '#define REDIS_GIT_SHA1 "00000000"' '#define REDIS_GIT_DIRTY "0"' \
  '#define REDIS_BUILD_ID "cfrontend"' '#include "version.h"' \
  '#define REDIS_BUILD_ID_RAW SERVER_NAME VALKEY_VERSION REDIS_BUILD_ID REDIS_GIT_DIRTY REDIS_GIT_SHA1' \
  > "$S/release.h"

# mkvar FILE VAR: the words of the make variable VAR (a `VAR=`, `VAR =` or
# `VAR:=` line and its continuation lines), with .o replaced by .c.
mkvar() {
  awk -v v="$2" '
    !go && ($1 == v "=" || $1 == v ":=" || index($0, v "=") == 1 || index($0, v ":=") == 1 || ($1 == v && $2 == "=")) {
      go = 1; sub(/^[^=]*=[ \t]*/, "") }
    go { c = sub(/\\[ \t]*$/, ""); printf "%s ", $0; if (!c) exit }' "$1" |
    tr -s ' \t' '\n\n' | grep . | sed 's/\.o$/.c/'
}
mapfile -t server < <(mkvar "$S/Makefile" ENGINE_SERVER_OBJ)
mapfile -t cli < <(mkvar "$S/Makefile" ENGINE_CLI_OBJ)
mapfile -t bench < <(mkvar "$S/Makefile" ENGINE_BENCHMARK_OBJ)
mapfile -t unittests < <(cd "$S" && ls unit/*.c)
mapfile -t vsrc < <(printf '%s\n' "${server[@]}" "${cli[@]}" "${bench[@]}" "${unittests[@]}" | sort -u)
mapfile -t hiredis < <(mkvar "$D/hiredis/Makefile" OBJ)
mapfile -t lua < <(mkvar "$D/lua/src/Makefile" CORE_O; mkvar "$D/lua/src/Makefile" LIB_O)
luaall=("${lua[@]}" lua.c luac.c print.c)
# The test modules of tests/unit/moduleapi: tests/modules/Makefile's
# TEST_MODULES, each a shared object made from the C file of its name.
M="$V/tests/modules"
mapfile -t modules < <(mkvar "$M/Makefile" TEST_MODULES | sed 's/\.so$/.c/')
# Valkey 8.1.13: 106 server, 18 cli and 17 benchmark files and 24 unit test
# files (135 different ones); 7 hiredis files and 35 of Lua's library; 46
# test modules.
if [ ${#server[@]} != 106 ] || [ ${#cli[@]} != 18 ] || [ ${#bench[@]} != 17 ] || [ ${#unittests[@]} != 24 ] ||
   [ ${#vsrc[@]} != 135 ] || [ ${#hiredis[@]} != 7 ] || [ ${#lua[@]} != 35 ] || [ ${#modules[@]} != 46 ]; then
  echo "FAIL Valkey: ${#server[@]} server, ${#cli[@]} cli, ${#bench[@]} benchmark, ${#unittests[@]} unit test files" \
    "(${#vsrc[@]} in all), ${#hiredis[@]} hiredis and ${#lua[@]} Lua files and ${#modules[@]} test modules" \
    "(expected 106, 18, 17, 24 (135), 7, 35 and 46)"
  exit 1
fi
for f in "${vsrc[@]}" ; do [ -f "$S/$f" ] || { echo "FAIL Valkey: no source src/$f"; exit 1; }; done
for f in "${modules[@]}" ; do [ -f "$M/$f" ] || { echo "FAIL Valkey: no source tests/modules/$f"; exit 1; }; done

# The exclusions: `FILE REASON[,REASON...]` lines (the reasons are defined in
# the file).
mapfile -t excluded < <(awk '!/^#/ && NF == 2 && $1 != "reason" { print $1 }' "$EXCL")
declare -A is_src is_excl
for f in "${vsrc[@]}"; do is_src[$f]=1; done
for f in "${excluded[@]}"; do
  is_excl[$f]=1
  [ -n "${is_src[$f]:-}" ] || { echo "FAIL Valkey: excluded file $f is not a source"; fail=1; }
done
included=()
for f in "${vsrc[@]}"; do [ -n "${is_excl[$f]:-}" ] || included+=("$f"); done

o="$work/valkey"
export UNIT_KEEP_DIRS=1
# The symbols that only GCC's build defines, with their reasons (lib.sh).
REFONLY="$HERE/valkey-ref-only.txt"
export UNIT_REF_ONLY="$REFONLY"
vflags=(-I../deps/hiredis -I../deps/linenoise -I../deps/lua/src -I../deps/hdr_histogram -I../deps/fpconv)
units valkey "$S" "$o/src" gnu11 lib "${vflags[@]}" -- "${included[@]}"; ok=$units_ok
units hiredis "$D/hiredis" "$o/hiredis" c99 lib -- "${hiredis[@]}"; [ $units_ok = 1 ] || ok=0
units linenoise "$D/linenoise" "$o/linenoise" gnu17 lib -- linenoise.c; [ $units_ok = 1 ] || ok=0
units lua "$D/lua/src" "$o/lua" gnu17 lib -DLUA_ANSI -DENABLE_CJSON_GLOBAL -DLUA_USE_MKSTEMP -- "${luaall[@]}"
[ $units_ok = 1 ] || ok=0
units hdr_histogram "$D/hdr_histogram" "$o/hdr_histogram" c99 lib '-DHDR_MALLOC_INCLUDE="hdr_redis_malloc.h"' -- hdr_histogram.c
[ $units_ok = 1 ] || ok=0
units fpconv "$D/fpconv" "$o/fpconv" gnu17 lib -- fpconv_dtoa.c; [ $units_ok = 1 ] || ok=0
# The test modules, as tests/modules/Makefile compiles them (-std=gnu11,
# -I../../src, position-independent, -fno-common; at -O0 here, as the rest).
# (valkey-ref-only.txt is src/'s: tests/modules/cluster.c is not src/'s.)
UNIT_REF_ONLY= UNIT_GCC_FLAGS="-fPIC -fno-common" units valkey-modules "$M" "$o/modules" gnu11 lib -I../../src -- "${modules[@]}"
[ $units_ok = 1 ] || ok=0

if [ -n "${STAGED_HASHES:-}" ]; then
  staged_hash_excluded valkey-excluded "$S" gnu11 "${vflags[@]}" -- "${excluded[@]}"
  staged_finish valkey.sh
fi

# excluded_unit FILE FLAGS...: the frontend's diagnostics of an excluded file
# (for excluded.py), and GCC's object of it.
excluded_unit() {
  local f=$1; shift
  local e="$o/excl/${f%.c}"
  mkdir -p "$(dirname "$e")" "$(dirname "$o/src/ref/${f%.c}")"
  cd "$S" || return 1
  "$BIN" --cc="$GCC" -std=gnu11 "$@" -w --diagnostics=json "$f" > /dev/null 2> "$e.json"
  echo $? > "$e.rc"
  "$GCC" -O0 -std=gnu11 "$@" -w -c "$f" -o "$o/src/ref/${f%.c}.o" 2> "$e.gcc" ||
    { echo "FAIL valkey/$f: GCC rejects the original"; head -5 "$e.gcc" | sed 's/^/  /'; return 1; }
}
export -f excluded_unit
export o S
t1=$SECONDS
printf '%s\0' "${excluded[@]}" | xargs -0 -I{} -P "$JOBS" bash -c 'excluded_unit "$@"' _ {} "${vflags[@]}" ||
  { echo "FAIL Valkey: the excluded files"; fail=1; ok=0; }
if python3 -I "$HERE/excluded.py" --project valkey "$EXCL" "$o/excl" "${excluded[@]}"; then
  echo "ok valkey: ${#excluded[@]} excluded files fail with the errors their reasons account for ($((SECONDS - t1)) s)"
else
  fail=1; ok=0
fi
[ $ok = 1 ] || { echo "FAIL Valkey: no build ($((SECONDS - t0)) s)"; exit 1; }

# The two builds. obj BUILD DIR FILE: the object of FILE (of src/ when DIR
# is src) in BUILD (emit or ref).
obj() {
  if [ "$1" = ref ] || { [ "$2" = src ] && [ -n "${is_excl[$3]:-}" ]; }; then echo "$o/$2/ref/${3%.c}.o"
  else echo "$o/$2/${3%.c}.o"; fi
}
libs=(-lm -ldl -pthread -lrt)
for w in emit ref; do
  b="$o/bin-$w"; mkdir -p "$b"
  sobj=(); for f in "${server[@]}"; do sobj+=("$(obj $w src "$f")"); done
  cobj=(); for f in "${cli[@]}"; do cobj+=("$(obj $w src "$f")"); done
  bobj=(); for f in "${bench[@]}"; do bobj+=("$(obj $w src "$f")"); done
  uobj=(); for f in "${unittests[@]}"; do uobj+=("$(obj $w src "$f")"); done
  hobj=(); for f in "${hiredis[@]}"; do hobj+=("$(obj $w hiredis "$f")"); done
  lobj=(); for f in "${lua[@]}"; do lobj+=("$(obj $w lua "$f")"); done
  rm -f "$b"/*.a
  ar rcs "$b/libhiredis.a" "${hobj[@]}" && ar rcs "$b/liblua.a" "${lobj[@]}" &&
    ar rcs "$b/libhdrhistogram.a" "$(obj $w hdr_histogram hdr_histogram.c)" &&
    ar rcs "$b/libfpconv.a" "$(obj $w fpconv fpconv_dtoa.c)" && ar rcs "$b/libvalkey.a" "${sobj[@]}" ||
    { echo "FAIL Valkey: ar ($w)"; exit 1; }
  deps=("$b/libhiredis.a" "$b/liblua.a" "$b/libhdrhistogram.a" "$b/libfpconv.a")
  "$GCC" -rdynamic -o "$b/valkey-server" "${sobj[@]}" "${deps[@]}" "${libs[@]}" 2> "$b/ld.err" &&
    "$GCC" -rdynamic -o "$b/valkey-cli" "${cobj[@]}" "$b/libhiredis.a" "$(obj $w linenoise linenoise.c)" "${libs[@]}" 2>> "$b/ld.err" &&
    "$GCC" -rdynamic -o "$b/valkey-benchmark" "${bobj[@]}" "$b/libhiredis.a" "$b/libhdrhistogram.a" "${libs[@]}" 2>> "$b/ld.err" &&
    "$GCC" -rdynamic -o "$b/valkey-unit-tests" "${uobj[@]}" "$b/libvalkey.a" "${deps[@]}" "${libs[@]}" 2>> "$b/ld.err" ||
    { echo "FAIL Valkey: linking the $w build:"; head -10 "$b/ld.err" | sed 's/^/  /'; exit 1; }
  # valkey-check-rdb is the server under another name (the Makefile installs
  # a copy).
  cp "$b/valkey-server" "$b/valkey-check-rdb"
  # The test modules, linked as tests/modules/Makefile links them (-shared).
  mkdir -p "$b/modules"
  for f in "${modules[@]}"; do
    "$GCC" -shared -o "$b/modules/${f%.c}.so" "$(obj $w modules "$f")" 2>> "$b/ld.err" ||
      { echo "FAIL Valkey: linking the $w build's test module ${f%.c}.so:"; tail -5 "$b/ld.err" | sed 's/^/  /'; exit 1; }
  done
  for p in valkey-server valkey-cli valkey-benchmark valkey-unit-tests; do
    "$NM" -g --defined-only "$b/$p" 2> /dev/null | awk 'NF == 3 { print $2, $3 }' | sort > "$b/$p.syms"
  done
done
# (The symbols of valkey-ref-only.txt are left out of the reference's.)
mapfile -t refonly < <(awk '!/^#/ && NF >= 2 { print $2 }' "$REFONLY")
for p in valkey-server valkey-cli valkey-benchmark valkey-unit-tests; do
  grep -vxF -f <(printf 'T %s\n' "${refonly[@]}") "$o/bin-ref/$p.syms" > "$o/bin-ref/$p.syms2"
  if [ ! -s "$o/bin-emit/$p.syms" ] || ! cmp -s "$o/bin-emit/$p.syms" "$o/bin-ref/$p.syms2"; then
    echo "FAIL Valkey: $p defines other external symbols in the two builds:"
    diff "$o/bin-emit/$p.syms" "$o/bin-ref/$p.syms2" | head -5 | sed 's/^/  /'; fail=1
  fi
done
echo "ok valkey: built from ${#included[@]} --emit=c objects of src/, $((${#hiredis[@]} + ${#luaall[@]} + 3)) of deps/ and ${#excluded[@]} excluded files' GCC objects, and ${#modules[@]} test modules from --emit=c objects ($((SECONDS - t0)) s)"

# Valkey's unit tests, every file, with a fixed seed (64 bytes, in hex), each
# build in a new directory.
SEED=1f31b5de546347745641f4e91de127a6b9cb72e5c00375ca6e8597817333d3cdc8efbaa8aeaebff7743157b0dc6a0b6b71816ed2f487056944506db00f4789d6
t1=$SECONDS
#
# The seed does not make one test deterministic: test_hashtable.c's
# test_safe_iterator keys its table by the addresses of a stack array, which
# ASLR moves on every run, and for about 1 address in 700 Valkey 8.1.13's
# safe iterator returns one of the original entries twice. GCC's build of
# the original fails that way as often as the --emit=c one (a harness with
# the array at fixed addresses fails at the same addresses with either
# build's hashtable.o). A run that completed with exactly that failure and
# its fallout (valkey-flake.py) is run again, up to 4 runs in all; any other
# failure, a timeout or a crash is final.
uok=1
for w in emit ref; do
  r="$o/unit-$w"; mkdir -p "$r"
  for attempt in 1 2 3 4; do
    (cd "$r" && timeout -k 10 600 "$o/bin-$w/valkey-unit-tests" --seed "$SEED" > "$r/out" 2>&1); st=$?
    [ $st != 0 ] && [ $attempt != 4 ] && python3 -I "$HERE/valkey-flake.py" "$r/out" "$st" || break
    echo "note: the unit tests of the $w build hit test_safe_iterator's address-dependent failure (run $attempt); running them again"
  done
  [ $st = 0 ] ||
    { echo "FAIL Valkey: the unit tests of the $w build exit with $st:"; sed 's/\x1b\[[0-9;]*m//g' "$r/out" | grep -E '^\[(fail|serverAssert)' | head -5 | sed 's/^/  /'; tail -3 "$r/out" | sed 's/^/  /'; fail=1; uok=0; }
  # The results, test by test (the colour codes removed).
  sed 's/\x1b\[[0-9;]*m//g' "$r/out" | grep -E '^\[(ok|fail|START|END)\]|^[0-9]+ test suites executed' > "$r/results"
done
same "Valkey unit tests" "$o/unit-emit/results" "$o/unit-ref/results" || uok=0
nok=$(grep -c '^\[ok\]' "$o/unit-emit/results"); nfail=$(grep -c '^\[fail\]' "$o/unit-emit/results")
nfiles=$(grep -c '^\[END\]' "$o/unit-emit/results")
# Every unit test file but test_main.c, the runner: 23 in Valkey 8.1.13.
if [ "$nfail" != 0 ] || [ "$nfiles" != $((${#unittests[@]} - 1)) ]; then
  echo "FAIL Valkey: the unit tests ran $nfiles files (expected $((${#unittests[@]} - 1))), $nfail failed"; fail=1; uok=0
fi
[ $uok = 1 ] && echo "ok valkey: the unit tests pass ($nok tests in $nfiles files), as with the reference ($((SECONDS - t1)) s)"

# The smoke test. serve BUILD: starts BUILD's server in a new directory,
# listening on no TCP port and on a Unix domain socket only, and waits until
# it answers.
t1=$SECONDS
serve() {
  local w=$1 r="$o/smoke-$1"
  mkdir -p "$r" && chmod 700 "$r"
  "$o/bin-$w/valkey-server" --port 0 --bind 127.0.0.1 --unixsocket "$r/sock" --unixsocketperm 700 \
    --dir "$r" --dbfilename dump.rdb --save '' --appendonly no --daemonize no --logfile "$r/server.log" \
    --enable-debug-command local --io-threads 1 --protected-mode yes > "$r/server.out" 2>&1 &
  echo $! > "$r/pid"
  local i
  for i in $(seq 1 100); do
    [ -S "$r/sock" ] && timeout -k 2 5 "$o/bin-$w/valkey-cli" -s "$r/sock" PING 2> /dev/null | grep -q PONG && return 0
    kill -0 "$(cat "$r/pid")" 2> /dev/null || break
    sleep 0.1
  done
  echo "FAIL Valkey: the $w server does not start:"; tail -5 "$r/server.log" | sed 's/^/  /'; return 1
}
stop() { # BUILD
  local r="$o/smoke-$1" p
  p=$(cat "$r/pid" 2> /dev/null) || return 0
  timeout -k 2 10 "$o/bin-$1/valkey-cli" -s "$r/sock" SHUTDOWN NOSAVE > /dev/null 2>&1
  timeout 20 tail --pid="$p" -f /dev/null 2> /dev/null || kill -9 "$p" 2> /dev/null
  rm -f "$r/pid"
}
# The number of lines that valkey-smoke.txt prints (--no-raw).
SMOKE_LINES=334
trap 'stop emit; stop ref; [ "${CFRONTEND_REALCODE_KEEP:-0}" = 1 ] || rm -rf "$work"' EXIT
sok=1
for w in emit ref; do
  r="$o/smoke-$w"
  serve $w || { fail=1; sok=0; continue; }
  timeout -k 10 300 "$o/bin-$w/valkey-cli" --no-raw -s "$r/sock" < "$HERE/valkey-smoke.txt" > "$r/smoke.out" 2>&1 ||
    { echo "FAIL Valkey: the smoke script with the $w build exits with $?"; tail -5 "$r/smoke.out" | sed 's/^/  /'; fail=1; sok=0; }
  timeout -k 10 300 "$o/bin-$w/valkey-benchmark" -s "$r/sock" -n 2000 -c 4 -q \
      -t ping,set,get,incr,lpush,rpush,lpop,rpop,sadd,hset,spop,zadd,lrange_100,mset > "$r/bench.out" 2>&1 ||
    { echo "FAIL Valkey: valkey-benchmark with the $w build exits with $?"; tail -5 "$r/bench.out" | sed 's/^/  /'; fail=1; sok=0; }
  stop $w
  nb=$(tr '\r' '\n' < "$r/bench.out" | grep -c 'requests per second')
  # (14 tests: ping runs as PING_INLINE and PING_MBULK, and LRANGE_100 after
  # the LPUSH that fills its list, so 16 results.)
  [ "$nb" = 16 ] || { echo "FAIL Valkey: valkey-benchmark with the $w build ran $nb tests, expected 16"; fail=1; sok=0; }
done
if [ $sok = 1 ]; then
  same "Valkey smoke script" "$o/smoke-emit/smoke.out" "$o/smoke-ref/smoke.out" || sok=0
  # Every command succeeds: valkey-cli exits with 0 after an error reply
  # in this mode, so the replies are checked, and their number.
  for w in emit ref; do
    if grep -q '^(error)' "$o/smoke-$w/smoke.out"; then
      echo "FAIL Valkey: the smoke script has error replies with the $w build:"
      grep -n '^(error)' "$o/smoke-$w/smoke.out" | head -5 | sed 's/^/  /'; fail=1; sok=0
    fi
  done
  nl=$(wc -l < "$o/smoke-emit/smoke.out")
  [ "$nl" = $SMOKE_LINES ] || { echo "FAIL Valkey: the smoke script printed $nl lines, expected $SMOKE_LINES"; fail=1; sok=0; }
  # Each build's valkey-check-rdb on the other's RDB file.
  for w in emit ref; do
    x=ref; [ $w = ref ] && x=emit
    timeout -k 10 120 "$o/bin-$w/valkey-check-rdb" "$o/smoke-$x/dump.rdb" > "$o/smoke-$w/check-rdb.out" 2>&1 &&
      grep -q 'RDB looks OK' "$o/smoke-$w/check-rdb.out" ||
      { echo "FAIL Valkey: valkey-check-rdb of the $w build on the $x build's dump.rdb:"; tail -5 "$o/smoke-$w/check-rdb.out" | sed 's/^/  /'; fail=1; sok=0; }
  done
  [ $sok = 1 ] && echo "ok valkey: the smoke script ($nl lines of replies) agrees with the reference; valkey-check-rdb accepts each build's RDB file; valkey-benchmark runs 16 tests ($((SECONDS - t1)) s)"
fi

# Valkey's own test suite (tests/, in Tcl), with the programs of the
# --emit=c build in place of src/'s and its test modules in place of
# tests/modules's. Every unit of Valkey's three Tcl runners but those of
# TCL_EXCLUDED, each with its reason:
# - test_helper.tcl (runtest, runtest-moduleapi): the units of its
#   all_tests, every .tcl file of tests/unit, unit/type, unit/cluster and
#   integration (134 in Valkey 8.1.13), and those of its --moduleapi list,
#   every .tcl file of tests/unit/moduleapi (48), with the test modules of
#   tests/modules (built above, as runtest-moduleapi builds them), in one
#   run, JOBS clients at a time;
# - the older runners of instances.tcl, one unit at a time, after it (they
#   take ports from 20000 and 30000, test_helper.tcl from 21111, and
#   find_available_port looks for a free one either way): tests/sentinel
#   (runtest-sentinel, 18 units, with 5 sentinels and 5 servers) and then
#   tests/cluster (runtest-cluster, 6 units, with 20 cluster nodes).
# Valkey's one other suite, tests/rdma (runtest-rdma), is not run: it needs
# a server built with RDMA (BUILD_RDMA, which needs librdmacm and
# libibverbs, which the build and the container lack) and a soft-RoCE
# device, which its run.py makes as root (modprobe rdma_rxe, `rdma link
# add` on a network interface; there is no such device on loopback), which
# neither CI's runner nor a container with no network can do.
#
# Loopback only: every server and test client is on 127.0.0.1, and
# nothing listens on another address (not even ::1).
# - Connections: tests/sentinel's sentinel.conf, the start of each
#   sentinel's configuration, monitors a primary at 10.0.0.1 (that no test
#   uses, and that would be another host where the suite has the host's
#   network): the extracted copy's is at 127.0.0.1, port 1, where nothing
#   listens.
# - Servers: tests/assets/default.conf has `bind 127.0.0.1`; the extracted
#   copy's minimal.conf and minimal-cluster.conf, which have no `bind` (so
#   all interfaces), get `bind 127.0.0.1`; and instances.tcl, which writes
#   the configuration of each server and sentinel of the older runners
#   with no `bind`, writes `bind 127.0.0.1` in each (which CONFIG REWRITE
#   and SENTINEL FLUSHCONFIG keep, for the units that restart them).
# - Tcl listeners: find_available_port (support/util.tcl) probes a port
#   with `socket -server 127.0.0.1 PORT` (whose 127.0.0.1 is the callback,
#   not the address, so every interface), and the fake servers of
#   tests/helpers listen with `socket -server accept $port`: the extracted
#   copies listen on 127.0.0.1 (-myaddr).
# - Servers started by hand with no `bind` get `--bind 127.0.0.1`: two
#   cluster nodes of tests/unit/cluster, with `--port 0` (they are meant to
#   stop before their cluster bus listens), and four servers of
#   unit/moduleapi: check-rdb-module-eof's, which listens before it fails
#   to load its RDB file, and moduleconfigs's three, meant to stop before
#   they listen (valkey-tcl-listeners.txt).
# - Before the run, every line of the units run, of tests/support,
#   tests/helpers and test_helper.tcl and of the older runners
#   (instances.tcl, and their run.tcl, includes and helpers) that could
#   open a listener (a `bind`, `socket -server`, `-myaddr`, minimal.conf, a
#   server started by hand, a non-loopback address) must be one of those
#   reviewed in valkey-tcl-listeners.txt, which says why each listens on
#   127.0.0.1 only.
# - During each run, valkey-listen.py watches the runner's TCP sockets (10
#   times a second), and stops the run (its process group) and fails it as
#   soon as one of its processes (or, in a network namespace of its own,
#   anything) listens on another address than 127.0.0.1, or if it cannot
#   read them.
# - Each run starts only the units asked for (--single): test_helper.tcl,
#   which would run all of all_tests (the excluded units too) when they are
#   as many as all_tests or more, is changed to take them always, and its
#   list of the units it would run is checked before the run; the units
#   that each runner started are checked after it.
# - Where an unprivileged network namespace is available (unshare -rn), the
#   suite runs in one, with only its loopback interface, and with no IPv6
#   address on it (as in a container with no network); locally, run the
#   harness in a container with no network (`docker run --network=none`),
#   as a user whose group has a name there (unit/other's unixsocketgroup
#   test names the group of a new file: a group without a name in the
#   container's /etc/group fails it with either build).
#
# Failures, as libc-test's (musl.sh, #554), runner by runner: a unit that
# fails is run once more, and only a failure on the second run counts;
# each re-run is logged with the first run's errors. A unit that fails
# again is run with the reference build too, which tells a difference
# between the builds (a frontend bug) from a unit that fails with GCC's
# build as well (so its exclusion, with a reason, is missing). A unit
# fails with test_helper.tcl when an error is reported in it, or when it
# did not finish: an exception or a timeout stops the whole run, and fails
# every unit then running or with work queued by run_solo, which runs
# after the unit is reported done. With an older runner, when a test of
# it fails (FAILED, or a leak of file descriptors to a sentinel's
# scripts), or when it did not finish (it was running when the run
# stopped, or did not start); a crash report found when the run ends
# (instances.tcl looks for them in every instance's log only then) names
# no unit, and fails every unit of the run.
#
# The time budget: the three runners' runs, re-runs included, within 40
# minutes, so that the nightly job stays within its 360 (it took about 210
# in nightly run 51273216484, and its Valkey step 881 s, about 12.7 minutes
# of it the 130 units of all_tests with CI's 4 clients). On a development
# host with 8 clients, about 8 minutes for test_helper.tcl (the units' own
# times add up to about 52 minutes, 4 of them unit/moduleapi's, so about
# 13.5 with CI's 4; the longest units, integration/replication-psync and
# integration/replication, take about 4 minutes each), then about 3 for
# tests/sentinel and 4.5 for tests/cluster, which run one unit at a time
# whatever the number of clients: about 21 minutes in CI, leaving 19 for
# re-runs. No unit is left out for its time.
#
# The units left out, by reason:
declare -A TCL_EXCLUDED=(
  # Needs a non-loopback address: unit/networking sets `bind *` (CONFIG
  # SET), starts a server from minimal.conf to test its default
  # bind of every interface (`* -::*`), and listens with `socket -server
  # accept 0`, on every interface. (unit/introspection's one test that
  # connects from a non-loopback address is skipped instead, below.)
  [unit/networking]=non-loopback
  # Its servers bind ::1 as well as 127.0.0.1 (overrides `bind {127.0.0.1
  # ::1}`, to test IPv6 announcements), and here servers bind 127.0.0.1
  # only.
  [unit/cluster/announce-client-ip]=ipv6-listener
  # Needs TLS, which the build leaves out (BUILD_TLS=no, as by default):
  # unit/tls's tests run only with --tls, which needs valkey-tls.so.
  [unit/tls]=tls
  # Needs another version of the server (--other-server-path, the
  # needs:other-server tag), which the pinned build does not provide.
  [integration/cross-version-replication]=other-server
  [unit/moduleapi/cross-version-cluster]=other-server
  # (And, where localhost is not 127.0.0.1 first, tests/sentinel's
  # 08-hostname-conf, localhost-not-127.0.0.1: see below.)
)
# The tests skipped in the units that run, each with its reason (--skiptest,
# test_helper.tcl's units only):
TCL_SKIPPED=(
  # unit/introspection: with minimal.conf bound to 127.0.0.1, this test's
  # client from a non-loopback address (hostname -I) cannot connect; it
  # needs a non-loopback address.
  "cannot modify protected configuration - local"
)
# (Valkey's own defaults skip its tests tagged large-memory, needs:other-server
# and those that need --tls; they are reported as [ignore] or [skip].)
tclsh=$(command -v tclsh8.6 || command -v tclsh9.0 || command -v tclsh || true)
if [ -z "$tclsh" ]; then
  if [ -n "${CI:-}" ]; then
    echo "FAIL Valkey: no tclsh, so Valkey's Tcl tests cannot run (CI installs tcl)"; fail=1
  else
    echo "NOTE ********************************************************************"
    echo "NOTE valkey: no tclsh here, so Valkey's own Tcl tests were NOT run;"
    echo "NOTE install tcl to run them (CI does)."
    echo "NOTE ********************************************************************"
    # Recorded for scripts/test.sh, whose full tier requires them.
    if [ -n "${CFRONTEND_SKIP_LOG:-}" ]; then echo "tclsh is not installed (Valkey's Tcl tests)" >> "$CFRONTEND_SKIP_LOG"; fi
  fi
else
  t1=$SECONDS
  tok=1
  T="$V/tests"
  # Self-test of valkey-listen.py's reading of /proc/net/tcp and tcp6: of
  # these sockets, those listening on 127.0.0.1 (or ::ffff:127.0.0.1) and
  # the one connected from 10.0.0.10 pass, and those listening on 0.0.0.0,
  # 127.0.0.2, 10.0.0.10, ::1, :: and ::ffff:10.0.0.10 do not.
  printf '%s\n' '  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode' \
    '   0: 0100007F:5BA0 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 111 1 0 100 0 0 10 0' \
    '   1: 00000000:5BA1 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 112 1 0 100 0 0 10 0' \
    '   2: 0200007F:5BA2 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 113 1 0 100 0 0 10 0' \
    '   3: 0A00000A:5BA3 0100007F:0000 01 00000000:00000000 00:00000000 00000000  1000        0 114 1 0 100 0 0 10 0' \
    '   4: 0A00000A:5BA4 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 115 1 0 100 0 0 10 0' \
    '   5: 00000000000000000000000001000000:5BA5 00000000000000000000000000000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 211 1 0 100 0 0 10 0' \
    '   6: 00000000000000000000000000000000:5BA6 00000000000000000000000000000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 212 1 0 100 0 0 10 0' \
    '   7: 0000000000000000FFFF00000100007F:5BA7 00000000000000000000000000000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 213 1 0 100 0 0 10 0' \
    '   8: 0000000000000000FFFF00000A00000A:5BA8 00000000000000000000000000000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 214 1 0 100 0 0 10 0' \
    > "$o/listen-selftest"
  if [ "$(python3 -I "$HERE/valkey-listen.py" --classify "$o/listen-selftest" | tr '\n' ' ')" != \
       "0.0.0.0:23457 127.0.0.2:23458 10.0.0.10:23460 [0000:0000:0000:0000:0000:0000:0000:0001]:23461 [0000:0000:0000:0000:0000:0000:0000:0000]:23462 [0000:0000:0000:0000:0000:ffff:0a00:000a]:23464 " ]; then
    echo "FAIL Valkey: valkey-listen.py does not tell 127.0.0.1 from other addresses:"
    python3 -I "$HERE/valkey-listen.py" --classify "$o/listen-selftest" | sed 's/^/  /'; tok=0
  fi
  # legacy_failed OUT UNITS...: the UNITS (DIR/tests/NAME) that failed in
  # OUT, the output of an older runner (instances.tcl) on them, one per
  # line (see above): a unit with a failed test, one that did not finish
  # (the last one started, if the run did not end with its verdict) or did
  # not start, and every unit if a crash report was found.
  legacy_failed() {
    local out=$1; shift
    awk -v units="$*" '
      /Testing unit: / { cur = $0; sub(/.*Testing unit: /, "", cur); sub(/\.tcl$/, "", cur); started[cur] = 1; next }
      /(^|: )FAILED: |^ERROR: Sentinel has leaked fds/ { if (cur != "") bad[cur] = 1; else crash = 1 }
      /^\*\*\* Crash report found in / { crash = 1 }
      /^GOOD! No errors\.$|^WARNING [0-9]+ test\(s\) failed\.$/ { finished = 1 }
      END {
        if (!finished && cur != "") bad[cur] = 1
        n = split(units, u, " ")
        for (i = 1; i <= n; i++) {
          b = u[i]; sub(/.*\//, "", b)
          if (crash || !(b in started) || (b in bad)) print u[i]
        }
      }' "$out"
  }
  # Its self-test, on runs of three units, a, b and c, cut to the lines it
  # reads: (1) all pass; (2) b fails; (3) the run stops in b; (4) a crash
  # report; (5) b leaks file descriptors and the run stops before c.
  lt=(sentinel/tests/a sentinel/tests/b sentinel/tests/c)
  printf '%s\n' 'Testing unit: a.tcl' '12:00:00> x: OK' 'Testing unit: b.tcl' 'Testing unit: c.tcl' 'Cleaning up...' 'GOOD! No errors.' > "$o/legacy-st1"
  printf '%s\n' 'Testing unit: a.tcl' 'Testing unit: b.tcl' '12:00:00> x: FAILED: expected 1' '(Jumping to next unit after error)' 'Testing unit: c.tcl' 'WARNING 1 test(s) failed.' > "$o/legacy-st2"
  printf '%s\n' 'Testing unit: a.tcl' 'Testing unit: b.tcl' 'WARNING: Aborting the test.' 'Cleaning up...' > "$o/legacy-st3"
  printf '%s\n' 'Testing unit: a.tcl' 'Testing unit: b.tcl' 'Testing unit: c.tcl' 'Cleaning up...' '*** Crash report found in valkey_3/log.txt ***' 'WARNING 1 test(s) failed.' > "$o/legacy-st4"
  printf '%s\n' 'Testing unit: a.tcl' 'Testing unit: b.tcl' 'ERROR: Sentinel has leaked fds to scripts:' 'FAILED: caught an error in the test x' > "$o/legacy-st5"
  lgot=""
  for i in 1 2 3 4 5; do lgot+="$(legacy_failed "$o/legacy-st$i" "${lt[@]}" | sed 's|.*/||' | paste -sd, -);"; done
  [ "$lgot" = ";b;b,c;a,b,c;b,c;" ] ||
    { echo "FAIL Valkey: the self-test of the older runners' failures (legacy_failed) gives $lgot, expected ;b;b,c;a,b,c;b,c;"; tok=0; }
  ns=()
  nsup='ip link set lo up && { [ ! -e /proc/sys/net/ipv6/conf/lo/disable_ipv6 ] || echo 1 > /proc/sys/net/ipv6/conf/lo/disable_ipv6; }'
  if unshare -rn sh -c "$nsup" 2> /dev/null; then ns=(unshare -rn sh -c "$nsup"' && exec "$@"' sh); fi
  # tests/sentinel's 08-hostname-conf has the sentinels resolve `localhost`
  # (resolve-hostnames, announce-hostnames), and Valkey takes the first
  # address getaddrinfo gives: where that is ::1 (with IPv6 on loopback, in
  # the host's network), the sentinels look for the servers at ::1, where
  # they do not listen, with either build. There it is left out (it needs
  # localhost to be 127.0.0.1); in a namespace of the suite's own, or in a
  # container with no network, it runs.
  lhost=$("${ns[@]}" python3 -I -c 'import socket; print(socket.getaddrinfo("localhost", None, 0, socket.SOCK_STREAM)[0][4][0])' 2>&1)
  if [ "$lhost" != 127.0.0.1 ]; then
    TCL_EXCLUDED[sentinel/tests/08-hostname-conf]=localhost-not-127.0.0.1
    echo "note: localhost is $lhost first here, not 127.0.0.1: tests/sentinel's 08-hostname-conf is left out"
  fi
  # The units: all_tests and the --moduleapi units (test_helper.tcl), and
  # the older runners' (DIR/tests/*.tcl, as instances.tcl's run_tests finds
  # them), but the excluded ones.
  [ "$(awk '/^set test_dirs \{$/ { f = 1; next } f && /^\}$/ { exit } f { printf "%s ", $1 }' "$T/test_helper.tcl")" = "unit unit/type unit/cluster integration " ] ||
    { echo "FAIL Valkey: tests/test_helper.tcl's test_dirs are not unit, unit/type, unit/cluster and integration"; tok=0; }
  grep -q '^set moduleapi_test_dir unit/moduleapi$' "$T/test_helper.tcl" ||
    { echo "FAIL Valkey: tests/test_helper.tcl's --moduleapi units are not those of unit/moduleapi"; tok=0; }
  mapfile -t tcl_all < <(cd "$T" && for d in unit unit/type unit/cluster integration; do for f in "$d"/*.tcl; do echo "${f%.tcl}"; done; done | sort)
  mapfile -t tcl_mod < <(cd "$T" && for f in unit/moduleapi/*.tcl; do echo "${f%.tcl}"; done | sort)
  mapfile -t tcl_sent < <(cd "$T" && for f in sentinel/tests/*.tcl; do echo "${f%.tcl}"; done | sort)
  mapfile -t tcl_clus < <(cd "$T" && for f in cluster/tests/*.tcl; do echo "${f%.tcl}"; done | sort)
  [ ${#tcl_all[@]} = 134 ] && [ ${#tcl_mod[@]} = 48 ] && [ ${#tcl_sent[@]} = 18 ] && [ ${#tcl_clus[@]} = 6 ] ||
    { echo "FAIL Valkey: ${#tcl_all[@]} Tcl units in all_tests, ${#tcl_mod[@]} in unit/moduleapi, ${#tcl_sent[@]} of tests/sentinel and ${#tcl_clus[@]} of tests/cluster, expected 134, 48, 18 and 6"; tok=0; }
  declare -A tcl_why=()
  for u in "${!TCL_EXCLUDED[@]}"; do tcl_why[$u]=${TCL_EXCLUDED[$u]}; done
  declare -A is_tcl=()
  for u in "${tcl_all[@]}" "${tcl_mod[@]}" "${tcl_sent[@]}" "${tcl_clus[@]}"; do is_tcl[$u]=1; done
  for u in "${!tcl_why[@]}"; do
    [ -n "${is_tcl[$u]:-}" ] || { echo "FAIL Valkey: excluded Tcl unit $u is not a unit of the three runners"; tok=0; }
  done
  # (tcl_main: test_helper.tcl's.)
  tcl_main=(); tcl_sentinel=(); tcl_cluster=()
  for u in "${tcl_all[@]}" "${tcl_mod[@]}"; do [ -n "${tcl_why[$u]:-}" ] || tcl_main+=("$u"); done
  for u in "${tcl_sent[@]}"; do [ -n "${tcl_why[$u]:-}" ] || tcl_sentinel+=("$u"); done
  for u in "${tcl_clus[@]}"; do [ -n "${tcl_why[$u]:-}" ] || tcl_cluster+=("$u"); done
  # The extracted copy's listeners, on 127.0.0.1 (see above).
  sed -i 's/socket -server 127\.0\.0\.1 /socket -server list -myaddr 127.0.0.1 /' "$T/support/util.tcl"
  sed -i 's/^socket -server accept \$port$/socket -server accept -myaddr 127.0.0.1 $port/' \
    "$T/helpers/fake_redis_node.tcl" "$T/helpers/fake_dual_channel_primary_reset.tcl"
  sed -i 's/^\( *set pid \[exec \$::VALKEY_SERVER_BIN --port 0\) \\$/\1 --bind 127.0.0.1 \\/' \
    "$T/unit/cluster/misc.tcl" "$T/unit/cluster/replicaof-cycle.tcl"
  sed -i 's/^\( *\$::VALKEY_SERVER_BIN --port \$port\) --dir /\1 --bind 127.0.0.1 --dir /' "$T/unit/moduleapi/check-rdb-module-eof.tcl"
  sed -i 's/^\( *catch {exec src\/valkey-server\) --/\1 --bind 127.0.0.1 --/' "$T/unit/moduleapi/moduleconfigs.tcl"
  sed -i 's/^\( *\)puts \$cfg "dir \.\/\$dirname"$/\1puts $cfg "bind 127.0.0.1"\n&/' "$T/instances.tcl"
  sed -i 's/^sentinel monitor setmaster 10\.0\.0\.1 30000 2$/sentinel monitor setmaster 127.0.0.1 1 2/' "$T/sentinel/tests/includes/sentinel.conf"
  for c in minimal minimal-cluster; do
    # (minimal-cluster.conf's last line has no newline.)
    grep -q '^bind' "$T/assets/$c.conf" || printf '\nbind 127.0.0.1\n' >> "$T/assets/$c.conf"
  done
  # test_helper.tcl reports the unit of each error and exception
  # (`[failed-unit]: tests/UNIT.tcl`), for the re-runs. Its own record of a
  # client's unit, active_clients_file, cannot be used: when a client is
  # done, signal_idle_client gives it its next unit before the record of the
  # last one is removed, which removes the new one's.
  # When a timeout or an exception stops the run, every unit then running
  # (cf_mark_all) and every one with run_solo work still queued fails too.
  # The units of --single are the units run: test_helper.tcl takes them
  # only when they are fewer than all_tests (or than the --moduleapi
  # list), and otherwise runs all_tests, excluded units too. With
  # CF_LIST_UNITS set in its environment, it prints the units it would run
  # (`cf-unit: UNIT`) and exits, before it starts anything (tcl_run).
  marker='        if {[info exists ::cf_unit($fd)]} { puts "\\[failed-unit\\]: $::cf_unit($fd)" }'
  markall='proc cf_mark_all {} { foreach c $::active_clients { if {[info exists ::cf_unit($c)]} { puts "\\[failed-unit\\]: $::cf_unit($c)" } }; foreach t $::run_solo_tests { puts "\\[failed-unit\\]: [lindex $t 1]" } }'
  sed -i -e 's/^        send_data_packet \$fd run \[lindex \$::all_tests \$::next_test\]$/        set ::cf_unit($fd) "tests\/[lindex $::all_tests $::next_test].tcl"\n&/' \
    -e 's/^        set solo_data \[lpop ::run_solo_tests\]$/&\n        set ::cf_unit($fd) [lindex $solo_data 1]/' \
    -e "/elseif {\$status eq {err}} {\$/,/^        puts \$err\$/ s/^        puts \\\$err\$/&\n$marker/" \
    -e "s/^    } elseif {\\\$status eq {exception}} {\$/&\n$marker\n        cf_mark_all/" \
    -e "s/^        set err \"\\\\\\[\\[colorstr red TIMEOUT\\]\\\\\\]: clients state report follows.\"\$/&\n        cf_mark_all/" \
    -e "s/^proc test_server_cron {} {\$/$markall\n&/" \
    -e 's/^if {\[llength \$filtered_tests\] < \[llength \$::all_tests\]} {$/if {[llength $::single_tests] > 0 || [llength $filtered_tests] < [llength $::all_tests]} {/' \
    -e 's/^proc attach_to_replication_stream_on_connection {conn} {$/if {[info exists ::env(CF_LIST_UNITS)]} { foreach t $::all_tests { puts "cf-unit: $t" }; exit 0 }\n&/' \
    "$T/test_helper.tcl"
  [ "$(grep -c 'socket -server list -myaddr 127\.0\.0\.1 ' "$T/support/util.tcl")" = 2 ] &&
    [ "$(grep -c 'socket -server' "$T/support/util.tcl")" = 2 ] &&
    [ "$(grep -c '^socket -server accept -myaddr 127\.0\.0\.1 \$port$' "$T/helpers/fake_redis_node.tcl" "$T/helpers/fake_dual_channel_primary_reset.tcl" | grep -c ':1$')" = 2 ] &&
    [ "$(grep -c 'failed-unit' "$T/test_helper.tcl")" = 3 ] && [ "$(grep -c 'set ::cf_unit' "$T/test_helper.tcl")" = 2 ] &&
    [ "$(grep -c '^ *cf_mark_all$' "$T/test_helper.tcl")" = 2 ] && [ "$(grep -c '^proc cf_mark_all ' "$T/test_helper.tcl")" = 1 ] &&
    [ "$(grep -c '^if {\[llength \$::single_tests\] > 0 || ' "$T/test_helper.tcl")" = 1 ] &&
    [ "$(grep -c 'CF_LIST_UNITS' "$T/test_helper.tcl")" = 1 ] &&
    [ "$(grep -c 'VALKEY_SERVER_BIN --port 0 --bind 127\.0\.0\.1 ' "$T/unit/cluster/misc.tcl" "$T/unit/cluster/replicaof-cycle.tcl" | grep -c ':1$')" = 2 ] &&
    [ "$(grep -c 'VALKEY_SERVER_BIN --port \$port --bind 127\.0\.0\.1 --dir ' "$T/unit/moduleapi/check-rdb-module-eof.tcl")" = 1 ] &&
    [ "$(grep -c 'exec src/valkey-server --bind 127\.0\.0\.1 --' "$T/unit/moduleapi/moduleconfigs.tcl")" = 3 ] &&
    [ "$(grep -c '^ *puts \$cfg "bind 127\.0\.0\.1"$' "$T/instances.tcl")" = 1 ] &&
    [ "$(grep -c '^sentinel monitor ' "$T/sentinel/tests/includes/sentinel.conf")" = 1 ] &&
    grep -qx 'sentinel monitor setmaster 127\.0\.0\.1 1 2' "$T/sentinel/tests/includes/sentinel.conf" ||
    { echo "FAIL Valkey: tests/support/util.tcl, tests/helpers, tests/test_helper.tcl, tests/unit/cluster, tests/unit/moduleapi, tests/instances.tcl or tests/sentinel is not as expected"; tok=0; }
  for c in default minimal minimal-cluster; do
    [ "$(grep -c '^[ \t]*bind' "$T/assets/$c.conf")" = 1 ] && grep -qx 'bind 127\.0\.0\.1' "$T/assets/$c.conf" ||
      { echo "FAIL Valkey: tests/assets/$c.conf does not bind 127.0.0.1 only"; tok=0; }
  done
  # The lines that could open a listener, against valkey-tcl-listeners.txt
  # (exec_instance and prgname: the older runners' servers and sentinels).
  LRE='\bbind\b|socket -server|-myaddr|minimal(-cluster)?\.conf|exec src/valkey-(server|sentinel)|VALKEY_(SERVER|SENTINEL)_BIN --|0\.0\.0\.0|hostname -I|exec_instance|\bprgname\b'
  mapfile -t scan < <(cd "$T" && printf '%s\n' test_helper.tcl support/*.tcl helpers/*.tcl instances.tcl \
    sentinel/run.tcl sentinel/tests/includes/* sentinel/tests/helpers/* cluster/run.tcl cluster/cluster.tcl cluster/tests/includes/* cluster/tests/helpers/*)
  for u in "${tcl_main[@]}" "${tcl_sentinel[@]}" "${tcl_cluster[@]}"; do scan+=("$u.tcl"); done
  (cd "$T" && grep -HE "$LRE" "${scan[@]}" | sed 's/:[ \t]*/: /') | sort > "$o/tcl-listeners"
  declare -A in_scan=()
  for f in "${scan[@]}"; do in_scan[$f]=1; done
  : > "$o/tcl-listeners-reviewed"
  while IFS= read -r line; do
    case $line in '#'*|'') continue ;; esac
    f=${line%%: *}
    if [ -n "${in_scan[$f]:-}" ]; then echo "$line" >> "$o/tcl-listeners-reviewed"
    elif [ -z "${is_tcl[${f%.tcl}]:-}" ]; then echo "FAIL Valkey: valkey-tcl-listeners.txt names $f, not a scanned file or a unit"; tok=0; fi
  done < "$HERE/valkey-tcl-listeners.txt"
  sort -o "$o/tcl-listeners-reviewed" "$o/tcl-listeners-reviewed"
  if ! cmp -s "$o/tcl-listeners" "$o/tcl-listeners-reviewed"; then
    echo "FAIL Valkey: lines that could open a listener, not as reviewed in valkey-tcl-listeners.txt (< found, > reviewed):"
    diff "$o/tcl-listeners" "$o/tcl-listeners-reviewed" | grep '^[<>]' | head -20 | sed 's/^/  /'; tok=0
  fi
  for w in emit ref; do
    for p in valkey-check-aof valkey-sentinel; do cp "$o/bin-$w/valkey-server" "$o/bin-$w/$p"; done
  done
  skips=(); for s in "${TCL_SKIPPED[@]}"; do skips+=(--skiptest "$s"); done
  # tcl_run NAME BUILD SUITE UNITS...: BUILD's programs in src/ and its test
  # modules in tests/modules, and SUITE's runner (main: test_helper.tcl,
  # JOBS clients; sentinel or cluster: tests/SUITE/run.tcl) on UNITS, into
  # $o/tcl-NAME.out, watched by valkey-listen.py, within what is left of
  # the budget (tcl_deadline); $o/tcl-NAME.failed has the units that
  # failed, one per line. Returns 1 if the run failed in a way that names
  # no unit, listened off 127.0.0.1, or could not start.
  # Each run is a process group of its own (timeout's: `timeout` makes one,
  # whose leader keeps the subshell's PID through each exec), which is
  # killed when it is over, so that nothing it started (a helper's fake
  # server after an exception, say) outlives it.
  tcl_run() {
    local name=$1 w=$2 suite=$3 u p f tpid mpid rc mrc left args=() cmd=() pass; shift 3
    : > "$o/tcl-$name.out"; : > "$o/tcl-$name.failed"
    left=$((tcl_deadline - SECONDS))
    [ $left -ge 60 ] || { echo "FAIL Valkey: no time left in the Tcl tests' budget for the $name run"; return 1; }
    for p in valkey-server valkey-cli valkey-benchmark valkey-check-aof valkey-check-rdb valkey-sentinel; do
      cp "$o/bin-$w/$p" "$S/$p" || { echo "FAIL Valkey: cannot put the $w build's $p in src/"; return 1; }
    done
    for f in "${modules[@]}"; do
      cp "$o/bin-$w/modules/${f%.c}.so" "$M/${f%.c}.so" || { echo "FAIL Valkey: cannot put the $w build's ${f%.c}.so in tests/modules"; return 1; }
    done
    if [ "$suite" = main ]; then
      for u in "$@"; do args+=(--single "$u"); done
      cmd=(tests/test_helper.tcl --clients "$JOBS" --timeout 600 "${skips[@]}" "${args[@]}")
      pass='All tests passed without errors'
    else
      # (--single P runs the units whose path matches *P*.)
      for u in "$@"; do args+=(--single "/${u##*/}.tcl"); done
      cmd=(tests/$suite/run.tcl "${args[@]}")
      pass='GOOD! No errors.'
    fi
    # Only the units asked for: test_helper.tcl's list of them, before the
    # run (it starts nothing then).
    if [ "$suite" = main ] && ! cmp -s <(printf '%s\n' "$@" | sort -u) \
         <(cd "$V" && CF_LIST_UNITS=1 timeout -k 5 60 "$tclsh" "${cmd[@]}" 2>&1 | sed -n 's/^cf-unit: //p' | sort -u); then
      echo "FAIL Valkey: test_helper.tcl would not run exactly the units asked for in the $name run; not run"; return 1
    fi
    rm -f "$o/tcl-$name.stop"
    # (VALKEY_BIN_DIR, which set_executable_path.tcl would take instead,
    # names the programs just put in src/.)
    (cd "$V" || exit 1; export VALKEY_BIN_DIR="$S"
     exec "${ns[@]}" timeout -k 10 "$left" "$tclsh" "${cmd[@]}" > "$o/tcl-$name.out" 2>&1) &
    tpid=$!
    python3 -I "$HERE/valkey-listen.py" "$tpid" "$o/tcl-$name.listen" "$o/tcl-$name.stop" &
    mpid=$!
    wait $tpid; rc=$?
    touch "$o/tcl-$name.stop"; wait $mpid; mrc=$?
    if kill -0 -- "-$tpid" 2> /dev/null; then
      echo "note: Valkey's Tcl tests ($name) left processes behind; killing them:"
      python3 -I "$HERE/valkey-listen.py" --group "$tpid" | head -10 | sed 's/^/  /'
      kill -KILL -- "-$tpid" 2> /dev/null
    fi
    sed -i 's/\x1b\[[0-9;]*m//g' "$o/tcl-$name.out"
    # And, after it, only the units asked for were started.
    local extra
    if [ "$suite" = main ]; then
      extra=$(comm -13 <(printf '%s\n' "$@" | sort -u) \
        <(sed -n 's/.*Testing \(\(unit\|integration\)\/[^ ]*\)$/\1/p' "$o/tcl-$name.out" | sort -u))
    else
      extra=$(comm -13 <(for u in "$@"; do echo "${u##*/}"; done | sort -u) \
        <(sed -n 's/.*Testing unit: \(.*\)\.tcl$/\1/p' "$o/tcl-$name.out" | sort -u))
    fi
    if [ -n "$extra" ]; then
      echo "FAIL Valkey: the Tcl tests ($name) ran units not asked for:"; echo "$extra" | head -10 | sed 's/^/  /'; return 1
    fi
    if [ "$suite" = main ]; then
      # Failed: those named by [failed-unit], and those not done.
      # (A server's output can come first on the line: `W[55/132 done]: ...`.)
      { sed -n 's|.*\[failed-unit\]: tests/\(.*\)\.tcl$|\1|p' "$o/tcl-$name.out"
        comm -23 <(printf '%s\n' "$@" | sort -u) \
          <(sed -n 's|.*\[[0-9]*/[0-9]* done\]: \([^ ]*\) (.*|\1|p' "$o/tcl-$name.out" | sort -u); } | sort -u > "$o/tcl-$name.failed"
    else
      legacy_failed "$o/tcl-$name.out" "$@" | sort -u > "$o/tcl-$name.failed"
    fi
    if [ $mrc != 0 ]; then
      echo "FAIL Valkey: the Tcl tests ($name) listened on an address other than 127.0.0.1:"
      head -10 "$o/tcl-$name.listen" | sed 's/^/  /'; return 1
    fi
    if [ $rc != 0 ] || ! grep -qF "$pass" "$o/tcl-$name.out"; then
      if [ ! -s "$o/tcl-$name.failed" ]; then
        echo "FAIL Valkey: the Tcl tests ($name) failed (exit $rc), in no unit that can be named:"
        grep -E '^\[(err|exception|TIMEOUT)\]|FAILED|WARNING|Crash report' "$o/tcl-$name.out" | head -10 | sed 's/^/  /'; tail -5 "$o/tcl-$name.out" | sed 's/^/  /'
        return 1
      fi
    elif [ -s "$o/tcl-$name.failed" ]; then
      echo "FAIL Valkey: the Tcl tests ($name) pass, but these units did not finish:"; sed 's/^/  /' "$o/tcl-$name.failed"; return 1
    fi
    return 0
  }
  # unit_errors SUITE OUT UNIT: the error lines of OUT reported in UNIT: for
  # test_helper.tcl, each error's first line, before the [failed-unit] line
  # that names UNIT; for an older runner, the lines of its failures, and of
  # a crash report, between the start of UNIT and the next unit's.
  unit_errors() {
    if [ "$1" = main ]; then
      awk -v m="[failed-unit]: tests/$3.tcl" '/\[(err|exception|TIMEOUT)\]/ { e = $0; en = NR }
        substr($0, length($0) - length(m) + 1) == m && e != "" && !(en in seen) { print e; seen[en] = 1 }' "$2"
    else
      awk -v m="Testing unit: ${3##*/}.tcl" '/Testing unit: / { f = (substr($0, length($0) - length(m) + 1) == m) }
        f && /FAILED|WARNING: Aborting|leaked fds|^>>>>>>>>/ { print } /Crash report found/ { print }' "$2"
    fi
  }
  # tcl_check SUITE UNITS...: SUITE's runner on UNITS with the --emit=c
  # build, again on those that failed, and with the reference build on
  # those that failed again (see above); its runs are SUITE-emit,
  # SUITE-emit2 and SUITE-ref. Returns 1 if a unit failed.
  tcl_check() {
    local suite=$1 u rok cok=1; shift
    local -a again still
    tcl_run "$suite-emit" emit "$suite" "$@" || return 1
    [ -s "$o/tcl-$suite-emit.failed" ] || return 0
    mapfile -t again < "$o/tcl-$suite-emit.failed"
    for u in "${again[@]}"; do
      echo "note: Valkey's Tcl unit $u failed with the --emit=c build; running it again"
      unit_errors "$suite" "$o/tcl-$suite-emit.out" "$u" | head -5 | sed 's/^/  (first run): /'
    done
    tcl_run "$suite-emit2" emit "$suite" "${again[@]}" || return 1
    if [ -s "$o/tcl-$suite-emit2.failed" ]; then
      mapfile -t still < "$o/tcl-$suite-emit2.failed"
      rok=1; tcl_run "$suite-ref" ref "$suite" "${still[@]}" || rok=0
      for u in "${still[@]}"; do
        if [ $rok = 0 ]; then
          echo "FAIL Valkey: Tcl unit $u fails again with the --emit=c build (the reference run gave no verdict, above):"
        elif grep -qxF "$u" "$o/tcl-$suite-ref.failed"; then
          echo "FAIL Valkey: Tcl unit $u fails again with the --emit=c build, and with the reference too (an exclusion without a reason?):"
        else
          echo "FAIL Valkey: Tcl unit $u fails again with the --emit=c build, and passes with the reference:"
        fi
        unit_errors "$suite" "$o/tcl-$suite-emit2.out" "$u" | head -5 | sed 's/^/  /'
      done
      cok=0
    fi
    for u in "${again[@]}"; do
      grep -qxF "$u" "$o/tcl-$suite-emit2.failed" || echo "note: Valkey's Tcl unit $u passes on the second run"
    done
    [ $cok = 1 ]
  }
  # CFRONTEND_VALKEY_SUITES (for debugging; space-separated): runs only the
  # runners named (main, sentinel, cluster), and then fails.
  suites=${CFRONTEND_VALKEY_SUITES:-main sentinel cluster}
  if [ $tok = 1 ]; then
    tcl_deadline=$((SECONDS + 2400))
    where="in a network namespace"; [ ${#ns[@]} = 0 ] && where="on 127.0.0.1"
    declare -A nwhy=()
    for u in "${!tcl_why[@]}"; do nwhy[${tcl_why[$u]}]=$((${nwhy[${tcl_why[$u]}]:-0} + 1)); done
    why=$(for r in "${!nwhy[@]}"; do echo "${nwhy[$r]} $r"; done | sort -k2 | paste -sd, - | sed 's/,/, /g')
    for suite in main sentinel cluster; do
      [[ " $suites " == *" $suite "* ]] || continue
      t2=$SECONDS
      case $suite in
        main) units_run=("${tcl_main[@]}"); nall=$((${#tcl_all[@]} + ${#tcl_mod[@]})); what="test_helper.tcl's all_tests and unit/moduleapi" ;;
        sentinel) units_run=("${tcl_sentinel[@]}"); nall=${#tcl_sent[@]}; what="tests/sentinel" ;;
        cluster) units_run=("${tcl_cluster[@]}"); nall=${#tcl_clus[@]}; what="tests/cluster" ;;
      esac
      if tcl_check $suite "${units_run[@]}"; then
        if [ $suite = main ]; then
          nok=$(grep -c '^\[ok\]' "$o/tcl-main-emit.out"); nskip=$(grep -cE '^\[(skip|ignore)\]' "$o/tcl-main-emit.out")
          echo "ok valkey: Valkey's Tcl tests of $what pass with the --emit=c build ($nok tests in ${#units_run[@]} of $nall units, $nskip skipped; $where, $((SECONDS - t2)) s)"
        else
          nok=$(grep -cE '^[0-9]{2}:[0-9]{2}:[0-9]{2}> .*: OK$' "$o/tcl-$suite-emit.out")
          echo "ok valkey: Valkey's Tcl tests of $what pass with the --emit=c build ($nok tests in ${#units_run[@]} of $nall units; $where, $((SECONDS - t2)) s)"
        fi
      else
        tok=0
      fi
    done
  fi
  if [ $tok = 1 ] && [ -z "${CFRONTEND_VALKEY_SUITES:-}" ]; then
    echo "ok valkey: Valkey's Tcl tests pass with the --emit=c build (excluded: $why; $((SECONDS - t1)) s)"
  else
    [ $tok = 1 ] && echo "FAIL Valkey: only the Tcl runners $suites were run (CFRONTEND_VALKEY_SUITES)"
    fail=1
  fi
fi

[ $fail = 0 ] && echo "ok Valkey: all checks pass ($((SECONDS - t0)) s)"
exit $fail
