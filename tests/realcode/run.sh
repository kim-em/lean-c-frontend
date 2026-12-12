#!/usr/bin/env bash
# Real code (PLAN.md, Testing 9): fetch pinned releases, verify their
# checksums, and elaborate every translation unit without errors. Running
# each project's own tests through the core and the --emit=c round trip is
# added as those exist. Sources are fetched at test time and never
# committed.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
CACHE="${LCF_REALCODE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-c-frontend/realcode}"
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

# elab DIR STD FLAGS... -- FILES...: every file elaborates without errors.
elab() {
  local dir=$1 std=$2; shift 2
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  local n=0 bad=0
  for f in "$@"; do
    if ! (cd "$dir" && "$BIN" -std="$std" "${flags[@]}" -w --emit=summary "$f" > /dev/null 2> "$CACHE/err.txt"); then
      echo "FAIL $(basename "$dir")/$f:"; head -5 "$CACHE/err.txt"; bad=1
    fi
    n=$((n+1))
  done
  [ $bad = 0 ] && echo "ok $(basename "$dir"): $n translation units elaborated" || fail=1
}

work=$(mktemp -d); trap 'rm -rf "$work"' EXIT

# zlib 1.3.1 (zlib licence).
if fetch zlib-1.3.1.tar.gz https://github.com/madler/zlib/releases/download/v1.3.1/zlib-1.3.1.tar.gz \
    9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23; then
  tar xzf "$CACHE/zlib-1.3.1.tar.gz" -C "$work"
  d="$work/zlib-1.3.1"
  elab "$d" gnu17 -I. -DZ_HAVE_UNISTD_H -- $(cd "$d" && ls *.c) test/example.c test/minigzip.c
else fail=1; fi

# Lua 5.4.7 (MIT). LUA_USE_JUMPTABLE=0: the jump table needs computed
# goto (`&&label`), which PLAN.md does not accept.
if fetch lua-5.4.7.tar.gz https://www.lua.org/ftp/lua-5.4.7.tar.gz \
    9fbf5e28ef86c69858f6d3d34eccc32e911c1a28b4120ff3e84aaa70cfbf1e30; then
  tar xzf "$CACHE/lua-5.4.7.tar.gz" -C "$work"
  d="$work/lua-5.4.7/src"
  elab "$d" gnu17 -DLUA_COMPAT_5_3 -DLUA_USE_LINUX -DLUA_USE_JUMPTABLE=0 -- $(cd "$d" && ls *.c)
else fail=1; fi

# SQLite 3.47.2 amalgamation and shell (public domain).
# SQLITE_THREADSAFE=0 until milestone 9: the mutex code uses
# __sync_synchronize.
if fetch sqlite-amalgamation-3470200.zip https://www.sqlite.org/2024/sqlite-amalgamation-3470200.zip \
    aa73d8748095808471deaa8e6f34aa700e37f2f787f4425744f53fdd15a89c40; then
  python3 -I -c "import zipfile,sys; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])" \
    "$CACHE/sqlite-amalgamation-3470200.zip" "$work"
  d="$work/sqlite-amalgamation-3470200"
  elab "$d" gnu17 -DSQLITE_THREADSAFE=0 -- sqlite3.c shell.c
else fail=1; fi

[ $fail = 0 ] && echo "real code: all elaborated"
exit $fail
