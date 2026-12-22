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
#    the time, is written here with fixed values.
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
#    (lib.sh, UNIT_REF_ONLY) checks that, file by file.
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
# 6. Valkey's own test suite (tests/, in Tcl), a subset of its units, with
#    the --emit=c build's programs; see below. It needs tclsh.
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
if staged_skipped valkey && staged_skipped hiredis && staged_skipped linenoise && staged_skipped lua && staged_skipped hdr_histogram && staged_skipped fpconv && staged_skipped valkey-excluded; then staged_finish valkey.sh; fi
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

# mkvar FILE VAR: the words of the make variable VAR (a `VAR=` or `VAR:=`
# line and its continuation lines), with .o replaced by .c.
mkvar() {
  awk -v v="$2" '
    !go && ($1 == v "=" || $1 == v ":=" || index($0, v "=") == 1 || index($0, v ":=") == 1) {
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
# Valkey 8.1.13: 106 server, 18 cli and 17 benchmark files and 24 unit test
# files (135 different ones); 7 hiredis files and 35 of Lua's library.
if [ ${#server[@]} != 106 ] || [ ${#cli[@]} != 18 ] || [ ${#bench[@]} != 17 ] || [ ${#unittests[@]} != 24 ] ||
   [ ${#vsrc[@]} != 135 ] || [ ${#hiredis[@]} != 7 ] || [ ${#lua[@]} != 35 ]; then
  echo "FAIL Valkey: ${#server[@]} server, ${#cli[@]} cli, ${#bench[@]} benchmark, ${#unittests[@]} unit test files" \
    "(${#vsrc[@]} in all), ${#hiredis[@]} hiredis and ${#lua[@]} Lua files (expected 106, 18, 17, 24 (135), 7 and 35)"
  exit 1
fi
for f in "${vsrc[@]}" ; do [ -f "$S/$f" ] || { echo "FAIL Valkey: no source src/$f"; exit 1; }; done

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
echo "ok valkey: built from ${#included[@]} --emit=c objects of src/, $((${#hiredis[@]} + ${#luaall[@]} + 3)) of deps/ and ${#excluded[@]} excluded files' GCC objects ($((SECONDS - t0)) s)"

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

# Valkey's own test suite (tests/, in Tcl), a subset of its units, with the
# programs of the --emit=c build in place of src/'s: the data types, and
# expiry, keyspace, bit operations, HyperLogLog, geo, transactions,
# scripting and functions, sorting, DUMP and MIGRATE, pub/sub, the
# protocol, authentication and ACLs. Its servers listen on 127.0.0.1
# (tests/assets/default.conf) and on a Unix domain socket, and its clients
# connect to 127.0.0.1. Its find_available_port probes a port with a
# listening socket on every interface (`socket -server 127.0.0.1 PORT`,
# whose 127.0.0.1 is the callback, not the address), so the extracted copy
# is changed to listen on 127.0.0.1; the units that listen elsewhere
# themselves (networking, introspection, the helpers' fake servers) are
# not run, and none of these mentions `bind` or `socket -server`. Where an
# unprivileged network namespace is available (unshare -rn), the suite
# runs in one, with only its loopback interface. Locally without tclsh the
# suite is skipped with a note; CI installs tcl (scripts/ci-toolchain.sh),
# and fails without it.
TCL_UNITS=(type/string type/incr type/list type/list-2 type/list-3 type/hash type/set type/zset
  type/stream type/stream-cgroups expire keyspace bitops bitfield hyperloglog geo multi scripting
  functions sort dump info-command pubsub protocol quit auth acl scan)
tclsh=$(command -v tclsh8.6 || command -v tclsh9.0 || command -v tclsh || true)
if [ -z "$tclsh" ]; then
  if [ -n "${CI:-}" ]; then
    echo "FAIL Valkey: no tclsh, so Valkey's Tcl tests cannot run (CI installs tcl)"; fail=1
  else
    echo "NOTE ********************************************************************"
    echo "NOTE valkey: no tclsh here, so Valkey's own Tcl tests (${#TCL_UNITS[@]} units) were NOT run;"
    echo "NOTE install tcl to run them (CI does)."
    echo "NOTE ********************************************************************"
    # Recorded for scripts/test.sh, whose full tier requires them.
    if [ -n "${CFRONTEND_SKIP_LOG:-}" ]; then echo "tclsh is not installed (Valkey's Tcl tests)" >> "$CFRONTEND_SKIP_LOG"; fi
  fi
else
  t1=$SECONDS
  tok=1
  for p in valkey-server valkey-cli valkey-benchmark; do cp "$o/bin-emit/$p" "$S/$p"; done
  for p in valkey-check-aof valkey-check-rdb valkey-sentinel; do cp "$o/bin-emit/valkey-server" "$S/$p"; done
  sed -i 's/socket -server 127\.0\.0\.1 /socket -server list -myaddr 127.0.0.1 /' "$V/tests/support/util.tcl"
  [ "$(grep -c 'socket -server list -myaddr 127\.0\.0\.1 ' "$V/tests/support/util.tcl")" = 2 ] &&
    [ "$(grep -c 'socket -server' "$V/tests/support/util.tcl")" = 2 ] &&
    grep -q '^bind 127\.0\.0\.1$' "$V/tests/assets/default.conf" ||
    { echo "FAIL Valkey: tests/support/util.tcl or tests/assets/default.conf is not as expected"; tok=0; }
  targs=()
  for u in "${TCL_UNITS[@]}"; do
    targs+=(--single "unit/$u")
    if grep -qE 'bind|socket -server|-myaddr' "$V/tests/unit/$u.tcl"; then
      echo "FAIL Valkey: tests/unit/$u.tcl may listen on another address"; tok=0
    fi
  done
  ns=()
  if unshare -rn sh -c 'ip link set lo up' 2> /dev/null; then ns=(unshare -rn sh -c 'ip link set lo up && exec "$@"' sh); fi
  if [ $tok = 1 ]; then
    (cd "$V" && timeout -k 10 1200 "${ns[@]}" "$tclsh" tests/test_helper.tcl --clients "$JOBS" --timeout 600 \
        "${targs[@]}" > "$o/tcl.out" 2>&1)
    rc=$?
    nok=$(grep -c '^\[ok\]' "$o/tcl.out"); nerr=$(grep -cE '^\[(err|exception)\]' "$o/tcl.out")
    if [ $rc != 0 ] || [ "$nerr" != 0 ] || ! grep -q 'All tests passed without errors' "$o/tcl.out"; then
      echo "FAIL Valkey: Valkey's Tcl tests with the --emit=c build (exit $rc, $nerr errors):"
      grep -E '^\[(err|exception)\]|^\*\*\*' "$o/tcl.out" | head -10 | sed 's/^/  /'; tail -5 "$o/tcl.out" | sed 's/^/  /'
      tok=0
    fi
  fi
  if [ $tok = 1 ]; then
    where="in a network namespace"; [ ${#ns[@]} = 0 ] && where="on 127.0.0.1"
    echo "ok valkey: Valkey's Tcl tests pass with the --emit=c build ($nok tests in ${#TCL_UNITS[@]} units, $where, $((SECONDS - t1)) s)"
  else
    fail=1
  fi
fi

[ $fail = 0 ] && echo "ok Valkey: all checks pass ($((SECONDS - t0)) s)"
exit $fail
