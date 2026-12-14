#!/usr/bin/env bash
# Real code (PLAN.md, Testing 9): fetch pinned releases, verify their
# checksums, and elaborate every translation unit without errors. Running
# each project's own tests through the core and the --emit=c round trip is
# added as those exist. Sources are fetched at test time and never
# committed.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
CACHE="${CFRONTEND_REALCODE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/cfrontend/realcode}"
mkdir -p "$CACHE"
fail=0

fetch() { # name url sha256
  local f="$CACHE/$1"
  if [ ! -f "$f" ] || ! echo "$3  $f" | sha256sum -c --quiet - 2>/dev/null; then
    curl -sSfL --retry 3 -o "$f.tmp" "$2" || { echo "FAIL fetching $2"; return 1; }
    mv "$f.tmp" "$f"
  fi
  echo "$3  $f" | sha256sum -c --quiet - || { echo "FAIL checksum of $1"; rm -f "$f"; return 1; }
}

# elab DIR STD FLAGS... -- FILES...: every file elaborates without errors,
# and its JSON encoding decodes to the same program.
# An empty list of files is a failure: it means that the extraction, or the
# layout of the sources, is not what this script expects.
elab() {
  local dir=$1 std=$2; shift 2
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  local n=0 bad=0
  if [ ! -d "$dir" ] || [ $# -eq 0 ]; then
    echo "FAIL $(basename "$dir"): no translation units found in $dir"; fail=1; return
  fi
  for f in "$@"; do
    if ! (cd "$dir" && "$BIN" -std="$std" "${flags[@]}" -w --emit=summary "$f" > /dev/null 2> "$CACHE/err.txt"); then
      echo "FAIL $(basename "$dir")/$f:"; head -5 "$CACHE/err.txt"; bad=1
    # The JSON encoding decodes to the same program (PLAN.md, Testing 6).
    elif ! (cd "$dir" && "$BIN" -std="$std" "${flags[@]}" -w --emit=json-roundtrip "$f" > /dev/null 2> "$CACHE/err.txt"); then
      echo "FAIL $(basename "$dir")/$f: JSON round trip:"; head -5 "$CACHE/err.txt"; bad=1
    fi
    n=$((n+1))
  done
  [ $bad = 0 ] && echo "ok $(basename "$dir"): $n translation units elaborated" || fail=1
}

work=$(mktemp -d); trap 'rm -rf "$work"' EXIT

# zlib 1.3.1 (zlib licence).
if fetch zlib-1.3.1.tar.gz https://github.com/madler/zlib/releases/download/v1.3.1/zlib-1.3.1.tar.gz \
    9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23; then
  tar xzf "$CACHE/zlib-1.3.1.tar.gz" -C "$work" || { echo "FAIL extracting zlib"; fail=1; }
  d="$work/zlib-1.3.1"
  elab "$d" gnu17 -I. -DZ_HAVE_UNISTD_H -- $(cd "$d" 2>/dev/null && ls *.c) test/example.c test/minigzip.c
else fail=1; fi

# Lua 5.4.7 (MIT). LUA_USE_JUMPTABLE=0: the jump table needs computed
# goto (`&&label`), which PLAN.md does not accept.
if fetch lua-5.4.7.tar.gz https://www.lua.org/ftp/lua-5.4.7.tar.gz \
    9fbf5e28ef86c69858f6d3d34eccc32e911c1a28b4120ff3e84aaa70cfbf1e30; then
  tar xzf "$CACHE/lua-5.4.7.tar.gz" -C "$work" || { echo "FAIL extracting Lua"; fail=1; }
  d="$work/lua-5.4.7/src"
  elab "$d" gnu17 -DLUA_COMPAT_5_3 -DLUA_USE_LINUX -DLUA_USE_JUMPTABLE=0 -- $(cd "$d" 2>/dev/null && ls *.c)
else fail=1; fi

# SQLite 3.47.2 amalgamation and shell (public domain), in the default
# thread-safe configuration (pthread mutexes, __sync_synchronize), with its
# atomic intrinsics (__atomic_load_n and __atomic_store_n, which it uses
# because __has_extension(c_atomic) is 1; docs/PREPROCESSING.md, Feature
# queries).
if fetch sqlite-amalgamation-3470200.zip https://www.sqlite.org/2024/sqlite-amalgamation-3470200.zip \
    aa73d8748095808471deaa8e6f34aa700e37f2f787f4425744f53fdd15a89c40; then
  python3 -I -c "import zipfile,sys; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])" \
    "$CACHE/sqlite-amalgamation-3470200.zip" "$work" || { echo "FAIL extracting SQLite"; fail=1; }
  d="$work/sqlite-amalgamation-3470200"
  elab "$d" gnu17 -- sqlite3.c shell.c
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
#   00162, 00207  variable-length arrays (milestone 10);
#   00204  long double values (PLAN.md, Accepted language);
#   00210  the `stdcall` attribute changes the ABI (rejected by PLAN.md);
#   00216  initialises a flexible array member, a GNU extension not
#          supported.
CTS=5c7275656d751de0e68b2d340a95b5681858ed07
if fetch "c-testsuite-$CTS.tar.gz" "https://github.com/c-testsuite/c-testsuite/archive/$CTS.tar.gz" \
    010008bf4b5671f947ae7e8d693a1c959a4a4d795fa7227c0abb1f95de45f7e7; then
  tar xzf "$CACHE/c-testsuite-$CTS.tar.gz" -C "$work" || { echo "FAIL extracting c-testsuite"; fail=1; }
  d="$work/c-testsuite-$CTS/tests/single-exec"
  elab "$d" gnu17 -- $(cd "$d" 2>/dev/null && ls *.c | grep -v -E '^(00144|00162|00204|00207|00210|00216)\.c$')
else fail=1; fi

[ $fail = 0 ] && echo "real code: all elaborated"
exit $fail
