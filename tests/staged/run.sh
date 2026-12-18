#!/usr/bin/env bash
# The pre-split oracle of staged elaboration (PLAN.md, milestone 18 and
# Testing): the AST JSON, the diagnostics (as JSON) and the exit status of
# `--emit=json --diagnostics=json`, with the built-in preprocessor, must hash
# to what the elaborator before the split gave:
#  - on every C file of the corpus (tests/**/*.c but tests/aarch64 and
#    tests/realcode), for the default target, as recorded in
#    tests/staged/oracle.txt, whose header records the host compiler and C
#    library (with others, only the entries that depend on no header of
#    the host are compared, and the run says so: an entry that includes a
#    header of the host, directly or through the frontend's own headers,
#    has a third field, `host`, found when recording: its output names one
#    by its absolute path, or its preprocessed text does in a line marker,
#    or its hash changes with the path of the frontend's own headers);
#  - on the same files but tests/ldbl64 (x86-64 fixtures) for the second
#    target (--target=aarch64-linux, with the cross compiler $AARCH64_CC,
#    default aarch64-linux-gnu-gcc, as tests/aarch64/run.sh; skipped, and
#    said so, without one), as recorded in tests/staged/oracle-aarch64.txt
#    (with another cross compiler, the entries without `host`);
#  - with --realcode, on every translation unit of the real code
#    (tests/realcode/run.sh, musl.sh and valkey.sh, each unit with its
#    project's flags, and the projects' excluded files), as recorded in
#    tests/staged/oracle-realcode.txt. The real code includes the host's
#    system headers, so these hashes hold on a host with the same ones: the
#    file records the host's GCC and C library, and on another host the
#    check is skipped (and says so) before any project is run. Every
#    runner must hash all its units, or the run fails (and records
#    nothing).
# Because the recorded hashes come from another binary, a change to
# lowering that changes `elaborate` and `lower` alike cannot pass by
# agreeing with itself.
#
# Usage: run.sh                   check the built lean-cfront (or $LEAN_CFRONT)
#        run.sh --realcode        check the real code (fetches it, as
#                                 tests/realcode/run.sh does)
#        run.sh --update BIN REV  record the corpus outputs of BIN, a
#                                 lean-cfront built at commit REV (named in
#                                 the first line), for the default target
#        run.sh --update-aarch64 BIN REV    the second target's (needs the
#                                 cross compiler)
#        run.sh --update-realcode BIN REV   the real code's
#        run.sh --realcode PROJECT...       check only the real code of the
#                                 projects named (their units' labels, such
#                                 as Lua)
#        run.sh --rerecord NOTE ENTRY...    re-record only the entries named,
#                                 with the built lean-cfront (or
#                                 $LEAN_CFRONT): a corpus file (its path
#                                 from the repository's root, tests/...) in
#                                 oracle.txt and oracle-aarch64.txt, where
#                                 it is recorded (each skipped, and said so,
#                                 when recorded with another compiler); a
#                                 real-code unit (LABEL/FILE, as recorded,
#                                 such as Lua/lvm.c) in oracle-realcode.txt,
#                                 running only its projects (and failing on
#                                 another host). Each file changed gets a
#                                 line, after its header and earlier such
#                                 lines, `# re-recorded by WHAT, after the
#                                 split (NOTE): ENTRY...`, WHAT being
#                                 `lean-cfront built at` the checkout's
#                                 commit for the built binary, or the
#                                 binary's file name
#        run.sh --update-realcode-entries BIN NOTE ENTRY...
#                                 the same as `LEAN_CFRONT=BIN run.sh
#                                 --rerecord NOTE ENTRY...` (the real-code
#                                 interface, kept)
# An intended change of output re-records the oracle with --update, in a
# commit that lists the files whose hashes change and why; for an AST
# change made on purpose, only the affected entries are re-recorded (with
# --rerecord), with the branch's binary, once each file's change is checked
# to be exactly the intended one.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
ORACLE="$ROOT/tests/staged/oracle.txt"
ORACLE64="$ROOT/tests/staged/oracle-aarch64.txt"
ORACLERC="$ROOT/tests/staged/oracle-realcode.txt"
mode=check
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
case "${1:-}" in
  --update) mode=update; BIN=$2; REV=$3 ;;
  --realcode) mode=realcode; shift; STAGED_PROJECTS="$*" ;;
  --update-aarch64) mode=update-aarch64; BIN=$2; REV=$3 ;;
  --update-realcode) mode=update-realcode; BIN=$2; REV=$3 ;;
  --rerecord) mode=rerecord; NOTE=$2; shift 2; RENTRIES=("$@") ;;
  --update-realcode-entries) mode=rerecord; BIN=$2; NOTE=$3; shift 3; RENTRIES=("$@") ;;
esac
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
# put_entry ORACLE LINE: LINE replaces the entry of its path in ORACLE.
put_entry() {
  awk -v l="$2" 'BEGIN { split(l, a, " ") } $1 == a[1] { print l; next } { print }' "$1" > "$work/o" && cat "$work/o" > "$1"
}
# note ORACLE LINE: LINE is added after ORACLE's recording header and the
# earlier such lines.
note() {
  awk -v l="$2" 'NR > 1 && !done && !/^#/ { print l; done = 1 } { print } END { if (!done) print l }' "$1" > "$work/o" \
    && cat "$work/o" > "$1"
}
if [ $mode = rerecord ]; then
  # The entries, checked before anything is run: corpus files (tests/...)
  # and real-code units.
  [ ${#RENTRIES[@]} -gt 0 ] || { echo "FAIL --rerecord: no entries"; exit 1; }
  RFILES=(); RCENTRIES=()
  for e in "${RENTRIES[@]}"; do
    case $e in
      tests/*)
        [ -f "$ROOT/$e" ] || { echo "FAIL --rerecord: no file $e"; exit 1; }
        grep -q "^$e " "$ORACLE" "$ORACLE64" 2>/dev/null || { echo "FAIL --rerecord: $e is not recorded"; exit 1; }
        RFILES+=("$e") ;;
      *)
        awk -v e="$e" '$1 == e { found = 1 } END { exit !found }' "$ORACLERC" || { echo "FAIL --rerecord: $e is not recorded"; exit 1; }
        RCENTRIES+=("$e") ;;
    esac
  done
  # The real code is run for the projects of its entries only.
  [ ${#RCENTRIES[@]} = 0 ] || STAGED_PROJECTS=$(printf '%s\n' "${RCENTRIES[@]}" | sed 's#/.*##' | sort -u | paste -sd ' ' -)
  if [ "$BIN" = "$ROOT/.lake/build/bin/lean-cfront" ]; then
    by="lean-cfront built at $(git -C "$ROOT" rev-parse --short HEAD 2>/dev/null || echo unknown)"
  else
    by=$(basename "$BIN")
  fi
fi
export BIN
# The directory of the frontend's own headers (`Headers.directory`: under
# $XDG_CACHE_HOME, or $HOME/.cache) is in the output twice over: by its
# path, which the files table gives for each of them that it includes, and
# by its length, which moves every offset after an include of one
# (`loc.offset` counts the preprocessed translation unit, line markers
# included), even where no path is given. So every mode pins
# XDG_CACHE_HOME (and so the directory) to a path of one length on every
# host, `staged_cache` (the user's id in ten digits, so that users do not
# share it), and the path is replaced with `@HDRCACHE@` before hashing: the
# hashes do not depend on $HOME, or on the user.
staged_cache() { printf '/tmp/cfrontend-staged%s-%010d' "${1:-}" "$(id -u)"; }
# (The real code's downloads stay where tests/realcode/lib.sh keeps them.)
export CFRONTEND_REALCODE_CACHE="${CFRONTEND_REALCODE_CACHE:-${XDG_CACHE_HOME:-${HOME:-}/.cache}/cfrontend/realcode}"
export -f staged_cache
XDG_CACHE_HOME=$(staged_cache)
export XDG_CACHE_HOME
hdrcache() {
  local base=${XDG_CACHE_HOME:-${HOME:-}/.cache}
  base=$(printf '%s' "$base" | sed 's/[][\\.*^$#+?(){}|]/\\&/g')
  sed -E -e "s#$base/cfrontend/include-[^/\"]*#@HDRCACHE@#g"
}
export -f hdrcache
one() {  # one FILE [FLAG...]: its relative path and hash
  local f=$1 std flags=(); shift
  std=$(head -1 "$f" | grep -o -- '-std=[a-z0-9]*' | head -1 | sed 's/-std=//')
  case $f in */ldbl64/*) flags+=(-mlong-double-64) ;; esac
  local o h host=""
  o=$(mktemp)
  # run1 OUT: the output with the header directory under $XDG_CACHE_HOME.
  run1() {
    (cd "$(dirname "$f")" && { timeout 120 "$BIN" -std="${std:-gnu17}" "${flags[@]}" "$@" --cpp=internal --emit=json \
        --diagnostics=json "$(basename "$f")" 2>&1; echo "exit $?"; }) | hdrcache > "$o"
  }
  run1 "$@"
  h=$(sha256sum < "$o" | cut -c1-64)
  # An absolute path in the output (the files table names the headers
  # included by theirs; the corpus file itself is named relatively, and the
  # frontend's own headers are @HDRCACHE@) means a header of the host.
  grep -q -E '"/[^"/]+/' "$o" && host=" host"
  # When recording (STAGED_FLAGCHECK), so does a header of the host that
  # the output does not name, because it declares nothing there (as
  # <stdbool.h>), or that one of the frontend's own headers includes (as
  # their <stdarg.h> does the compiler's): the preprocessed text names it,
  # by its absolute path, in a line marker, and its path's length moves the
  # offsets after it. And so does, to be safe, an output that changes with
  # the length of the frontend's header directory.
  if [ -z "$host" ] && [ -n "${STAGED_FLAGCHECK:-}" ]; then
    # (The first marker only, by the output: with pipefail, `grep -q`'s
    # early exit would fail the pipeline.)
    [ -n "$( (cd "$(dirname "$f")" && timeout 120 "$BIN" -std="${std:-gnu17}" "${flags[@]}" "$@" --cpp=internal -E \
        "$(basename "$f")" 2>/dev/null) | hdrcache | grep -m1 -E '^# [0-9]+ "/')" ] && host=" host"
  fi
  if [ -z "$host" ] && [ -n "${STAGED_FLAGCHECK:-}" ]; then
    local h2
    h2=$(XDG_CACHE_HOME=$(staged_cache -alt); export XDG_CACHE_HOME; run1 "$@"; sha256sum < "$o" | cut -c1-64)
    [ "$h2" = "$h" ] || host=" host"
  fi
  rm -f "$o"
  echo "${f#"$ROOT"/} $h$host"
}
export -f one
export ROOT
AARCH64_CC="${AARCH64_CC:-aarch64-linux-gnu-gcc}"

# compare NAME WANT NOW: the recorded and the current hashes agree on the
# recorded files, which must all still exist (files added since are not
# compared).
fail=0
compare() {
  local name=$1 want0=$2 now0=$3
  local missing diffs n new want="$2.2" now="$3.2"
  cut -d' ' -f1,2 "$want0" > "$want"; cut -d' ' -f1,2 "$now0" > "$now"
  missing=$(join -v1 "$want" "$now" | wc -l)
  if [ "$missing" != 0 ]; then echo "FAIL $name: $missing recorded files are missing:"; join -v1 "$want" "$now" | head -5; fail=1; fi
  diffs=$(join "$want" "$now" | awk '$2 != $3 { print $1 }')
  if [ -n "$diffs" ]; then
    echo "FAIL $name: the output differs from the pre-split elaborator's on:"; echo "$diffs" | head -20; fail=1
  fi
  n=$(join "$want" "$now" | wc -l)
  new=$(join -v2 "$want" "$now" | wc -l)
  echo "$name: $n files compared, $(echo -n "$diffs" | grep -c . ) different, $new newer than the oracle"
}

# compare_independent NAME WANT NOW: compare, on the entries that depend
# on no header of the host, either as recorded (flagged `host`) or now: on
# a host with other system headers (and compiler), the files that include
# none of them are still checked.
compare_independent() {
  awk 'NF == 3 { print $1 }' "$2" "$3" | sort -u > "$2.host"
  awk 'NR == FNR { h[$1]; next } !($1 in h)' "$2.host" "$2" > "$2.ind"
  awk 'NR == FNR { h[$1]; next } !($1 in h)' "$2.host" "$3" > "$3.ind"
  compare "$1" "$2.ind" "$3.ind"
}

# The host's system headers, which the real code includes.
host() { echo "host: $("${GCC:-gcc}" -dumpfullversion 2>/dev/null || echo none) / $(ldd --version 2>/dev/null | head -1)"; }

export STAGED_PROJECTS="${STAGED_PROJECTS:-}"
if [ $mode = realcode ] || [ $mode = update-realcode ] || { [ $mode = rerecord ] && [ ${#RCENTRIES[@]} -gt 0 ]; }; then
  # The recorded host, checked before any project is run.
  if [ $mode != update-realcode ]; then
    [ -f "$ORACLERC" ] || { echo "FAIL real code: no $ORACLERC"; exit 1; }
    recorded=$(head -1 "$ORACLERC" | sed -n -E 's/^# recorded by lean-cfront built at [0-9a-f]+, before the split; (host: .+); unit sha256$/\1/p')
    [ -n "$recorded" ] || { echo "FAIL real code: the first line of $ORACLERC is not the recording header"; exit 1; }
    if [ "$recorded" != "$(host)" ]; then
      # (Entries are re-recorded only on the recording host.)
      [ $mode = realcode ] || { echo "FAIL real code: recorded on another host ($recorded; this is $(host))"; exit 1; }
      echo "skip real code: recorded on another host ($recorded; this is $(host))"; exit 0
    fi
  fi
  # The projects named must be recorded ones (a misspelt name would
  # otherwise compare nothing, and pass).
  for p in $STAGED_PROJECTS; do
    awk -v p="$p" '!/^#/ { split($1, a, "/"); if (a[1] == p) { found = 1; exit } } END { exit !found }' "$ORACLERC" ||
      { echo "FAIL real code: no project $p is recorded in $ORACLERC"; exit 1; }
  done
  : > "$work/rc"
  : > "$work/rc.done"
  # Every runner must hash all its units and say so (`staged_finish` in
  # tests/realcode/lib.sh): a partial collection fails, and never replaces
  # the recorded oracle.
  for s in run.sh musl.sh valkey.sh; do
    LEAN_CFRONT="$BIN" STAGED_HASHES="$work/rc" bash "$ROOT/tests/realcode/$s" > "$work/$s.log" 2>&1
    st=$?
    if [ $st != 0 ] || ! grep -qx "$s" "$work/rc.done"; then
      echo "FAIL real code: $s did not hash all its units (exit $st):"
      grep FAIL "$work/$s.log" | head -5; tail -3 "$work/$s.log"; fail=1
    fi
  done
  sort "$work/rc" > "$work/now"
  if [ $mode = update-realcode ]; then
    [ $fail = 0 ] || { echo "FAIL real code: not recorded"; exit 1; }
    { echo "# recorded by lean-cfront built at $REV, before the split; $(host); unit sha256"
      cat "$work/now"; } > "$ORACLERC"
    echo "oracle: $(wc -l < "$work/now") real-code units recorded"; exit 0
  fi
  if [ $mode = rerecord ]; then
    [ $fail = 0 ] || { echo "FAIL real code: not re-recorded"; exit 1; }
    for e in "${RCENTRIES[@]}"; do
      awk -v e="$e" '$1 == e { found = 1 } END { exit !found }' "$work/now" || { echo "FAIL real code: no unit $e"; exit 1; }
    done
    for e in "${RCENTRIES[@]}"; do put_entry "$ORACLERC" "$(awk -v e="$e" '$1 == e' "$work/now")"; done
    note "$ORACLERC" "# re-recorded by $by, after the split ($NOTE): ${RCENTRIES[*]}"
    echo "real code: ${#RCENTRIES[@]} entries re-recorded"
  else
    grep -v '^#' "$ORACLERC" > "$work/want"
    if [ -n "$STAGED_PROJECTS" ]; then
      # Only the projects named.
      for f in want now; do
        awk -v ps=" $STAGED_PROJECTS " '{ split($1, a, "/"); if (index(ps, " " a[1] " ")) print }' "$work/$f" > "$work/$f.p"
        mv "$work/$f.p" "$work/$f"
      done
    fi
    compare "staged elaboration oracle, real code${STAGED_PROJECTS:+ ($STAGED_PROJECTS)}" "$work/want" "$work/now"
    exit $fail
  fi
fi

files() {
  find "$ROOT/tests" -name '*.c' -not -path '*/aarch64/*' -not -path '*/realcode/*' | sort
}
# The files of the second target: the corpus but tests/ldbl64, whose
# fixtures are for x86-64's -mlong-double-64, which aarch64-linux refuses
# before reading the input (so their hashes would not test elaboration).
files64() { files | grep -v '/ldbl64/'; }
one64() { one "$1" --target=aarch64-linux --cc="$AARCH64_CC"; }
# The host compiler (`cc`, the frontend's default `--cc`), whose headers
# the default target's runs include, and the C library.
native() { echo "native: cc $(cc -dumpfullversion 2>/dev/null || echo none) $(cc -dumpmachine 2>/dev/null || echo none) / $(ldd --version 2>/dev/null | head -1)"; }
export -f one64
# The cross compiler, whose headers the second target's runs include.
cross() { echo "cross: $(basename "$AARCH64_CC") $("$AARCH64_CC" -dumpfullversion 2>/dev/null || echo none)"; }
# Recording finds the entries that change with the header directory.
case $mode in update|update-aarch64|rerecord) export STAGED_FLAGCHECK=1 ;; esac
if [ $mode = update ]; then
  files | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/now"
  { echo "# recorded by lean-cfront built at $REV, before the split; $(native); path sha256"; cat "$work/now"; } > "$ORACLE"
  echo "oracle: $(wc -l < "$work/now") files recorded"; exit 0
fi
if [ $mode = update-aarch64 ]; then
  command -v "$AARCH64_CC" > /dev/null || { echo "FAIL no cross compiler $AARCH64_CC (AARCH64_CC)"; exit 1; }
  export AARCH64_CC
  files64 | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one64 "$1"' _ {} | sort > "$work/now64"
  { echo "# recorded by lean-cfront built at $REV, before the split, with --target=aarch64-linux; $(cross); path sha256"
    cat "$work/now64"; } > "$ORACLE64"
  echo "oracle: $(wc -l < "$work/now64") files recorded for aarch64-linux"; exit 0
fi
if [ $mode = rerecord ]; then
  [ ${#RFILES[@]} -gt 0 ] || exit 0
  # rerecord ORACLE FN HOW: replace the entry of each listed file that
  # ORACLE records with FN's, and add a line saying so.
  rerecord() {
    local oracle=$1 fn=$2 how=$3 f changed=()
    for f in "${RFILES[@]}"; do
      grep -q "^$f " "$oracle" || continue
      put_entry "$oracle" "$("$fn" "$ROOT/$f")"
      changed+=("$f")
    done
    [ ${#changed[@]} = 0 ] && return
    note "$oracle" "# re-recorded by $by, after the split ($NOTE): ${changed[*]}"
    echo "$how: ${#changed[@]} entries re-recorded"
  }
  if [ "$(head -1 "$ORACLE" | sed -n -E 's/^# recorded by .*; (native: .+); path sha256$/\1/p')" = "$(native)" ]; then
    rerecord "$ORACLE" one "default target"
  else
    echo "skip the default target: recorded with another host compiler"
  fi
  if command -v "$AARCH64_CC" > /dev/null && [ "$(head -1 "$ORACLE64" | sed -n -E 's/^# recorded by .*; (cross: .+); path sha256$/\1/p')" = "$(cross)" ]; then
    export AARCH64_CC; rerecord "$ORACLE64" one64 "aarch64-linux"
  else
    echo "skip aarch64-linux: no cross compiler $AARCH64_CC (AARCH64_CC), or recorded with another"
  fi
  exit 0
fi
recn=$(head -1 "$ORACLE" | sed -n -E 's/^# recorded by lean-cfront built at [0-9a-f]+, before the split; (native: .+); path sha256$/\1/p')
if [ -z "$recn" ]; then
  echo "FAIL the first line of $ORACLE is not the recording header"; fail=1
elif [ "$recn" != "$(native)" ]; then
  echo "the default target: recorded with another host compiler ($recn; this is $(native)): only the files that include no system header are compared"
  files | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/now"
  grep -v '^#' "$ORACLE" > "$work/want"
  compare_independent "staged elaboration oracle, host-independent files" "$work/want" "$work/now"
else
  files | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/now"
  grep -v '^#' "$ORACLE" > "$work/want"
  compare "staged elaboration oracle" "$work/want" "$work/now"
fi
if ! command -v "$AARCH64_CC" > /dev/null; then
  echo "skip aarch64-linux: no cross compiler $AARCH64_CC (AARCH64_CC)"
elif [ ! -e "$ORACLE64" ]; then
  echo "FAIL aarch64-linux: no tests/staged/oracle-aarch64.txt (run.sh --update-aarch64)"; fail=1
elif ! rec64=$(head -1 "$ORACLE64" | sed -n -E 's/^# recorded by lean-cfront built at [0-9a-f]+, before the split, with --target=aarch64-linux; (cross: .+); path sha256$/\1/p') \
    || [ -z "$rec64" ]; then
  echo "FAIL aarch64-linux: the first line of $ORACLE64 is not the recording header"; fail=1
elif [ "$rec64" != "$(cross)" ]; then
  echo "aarch64-linux: recorded with another cross compiler ($rec64; this is $(cross)): only the files that include no system header are compared"
  export AARCH64_CC
  files64 | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one64 "$1"' _ {} | sort > "$work/now64"
  grep -v '^#' "$ORACLE64" > "$work/want64"
  compare_independent "staged elaboration oracle, aarch64-linux, host-independent files" "$work/want64" "$work/now64"
else
  export AARCH64_CC
  files64 | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one64 "$1"' _ {} | sort > "$work/now64"
  grep -v '^#' "$ORACLE64" > "$work/want64"
  compare "staged elaboration oracle, aarch64-linux" "$work/want64" "$work/now64"
fi
exit $fail
