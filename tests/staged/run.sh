#!/usr/bin/env bash
# The pre-split oracle of staged elaboration (PLAN.md, milestone 18 and
# Testing): the AST JSON, the diagnostics (as JSON) and the exit status of
# `--emit=json --diagnostics=json`, with the built-in preprocessor, must hash
# to what the elaborator before the split gave:
#  - on every C file of the corpus (tests/**/*.c but tests/aarch64 and
#    tests/realcode), for the default target, as recorded in
#    tests/staged/oracle.txt, whose header records the host compiler and C
#    library (with another, the check is skipped, and says so);
#  - on the same files but tests/ldbl64 (x86-64 fixtures) for the second
#    target (--target=aarch64-linux, with the cross compiler $AARCH64_CC,
#    default aarch64-linux-gnu-gcc, as tests/aarch64/run.sh; skipped, and
#    said so, without one), as recorded in tests/staged/oracle-aarch64.txt;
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
#        run.sh --update-realcode-entries BIN NOTE ENTRY...
#                                 re-record only the real-code entries named
#                                 (LABEL/FILE), with BIN, and add the line
#                                 `# NOTE` under the header
#        run.sh --rerecord NOTE FILE...
#                                 re-record only the corpus entries of
#                                 FILE... (paths under tests/), with the
#                                 built lean-cfront (or $LEAN_CFRONT), and
#                                 add the line `# NOTE` to the header
#        run.sh --rerecord-aarch64 NOTE FILE...
#                                 the same, for the second target (needs the
#                                 cross compiler)
# An intended change of output re-records the oracle with --update, in a
# commit that lists the files whose hashes change and why; for an AST
# change made on purpose, only the affected entries are re-recorded, with
# the branch's binary, once each file's change is checked to be exactly the
# intended one (--rerecord and --rerecord-aarch64 for the corpus,
# --update-realcode-entries for the real code).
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
  --update-realcode-entries) mode=update-realcode-entries; BIN=$2; NOTE=$3; shift 3; ENTRIES=("$@")
    STAGED_PROJECTS=$(printf '%s\n' "${ENTRIES[@]}" | sed 's#/.*##' | sort -u | paste -sd ' ' -) ;;
  --update-aarch64) mode=update-aarch64; BIN=$2; REV=$3 ;;
  --update-realcode) mode=update-realcode; BIN=$2; REV=$3 ;;
  --rerecord|--rerecord-aarch64)
    mode=${1#--}; NOTE=${2:?a note for the header}; shift 2
    [ $# -gt 0 ] || { echo "run.sh --$mode: no files" >&2; exit 2; }
    PICK=("$@") ;;
esac
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export BIN
invoke() {  # invoke FILE [FLAG...]: the frontend on FILE, with its exit status
  local f=$1 std flags=(); shift
  std=$(head -1 "$f" | grep -o -- '-std=[a-z0-9]*' | head -1 | sed 's/-std=//')
  case $f in */ldbl64/*) flags+=(-mlong-double-64) ;; esac
  (cd "$(dirname "$f")" && timeout 120 "$BIN" -std="${std:-gnu17}" "${flags[@]}" "$@" --cpp=internal --emit=json \
      --diagnostics=json "$(basename "$f")")
}
one() {  # one FILE [FLAG...]: its relative path and hash
  local f=$1 out; shift
  out=$({ invoke "$f" "$@" 2>&1; echo "exit $?"; } | sha256sum | cut -c1-64)
  echo "${f#"$ROOT"/} $out"
}
export -f invoke one
export ROOT
AARCH64_CC="${AARCH64_CC:-aarch64-linux-gnu-gcc}"

# compare NAME WANT NOW: the recorded and the current hashes agree on the
# recorded files, which must all still exist (files added since are not
# compared).
fail=0
compare() {
  local name=$1 want=$2 now=$3
  local missing diffs n new
  missing=$(join -v1 "$want" "$now" | wc -l)
  if [ "$missing" != 0 ]; then echo "FAIL $name: $missing recorded files are missing:"; join -v1 "$want" "$now" | head -5; fail=1; fi
  diffs=$(join "$want" "$now" | awk '$2 != $3 { print $1 }')
  if [ -n "$diffs" ]; then
    echo "FAIL $name: the output differs from the pre-split elaborator's on:"; echo "$diffs"; fail=1
  fi
  n=$(join "$want" "$now" | wc -l)
  new=$(join -v2 "$want" "$now" | wc -l)
  echo "$name: $n files compared, $(echo -n "$diffs" | grep -c . ) different, $new newer than the oracle"
}

# rerecord ORACLE FLAG...: re-records the entries of ORACLE named in PICK
# (each once, however it is spelt) with the built frontend and FLAG..., and
# adds `# NOTE` to the header after its comment lines. Nothing is replaced
# unless every file exists, is recorded, and the frontend ran on it to an
# end, with or without diagnostics (exit 0 or 1: not a launch failure, a
# timeout or a crash), and the merged oracle keeps every entry once, in
# bytewise order.
rerecord() {
  local oracle=$1 name st n; shift
  export LC_ALL=C
  local -A seen=()
  : > "$work/pick"
  for name in "${PICK[@]}"; do
    name=${name#"$ROOT"/}; name=${name#./}
    [ -n "${seen[$name]:-}" ] && continue
    seen[$name]=1
    [ -f "$ROOT/$name" ] || { echo "FAIL run.sh --$mode: no file $name" >&2; exit 2; }
    grep -q "^$name " "$oracle" || { echo "FAIL run.sh --$mode: $name is not in $(basename "$oracle")" >&2; exit 2; }
    invoke "$ROOT/$name" "$@" > /dev/null 2>&1; st=$?
    case $st in
      0|1) ;;
      *) echo "FAIL run.sh --$mode: $name: the frontend exited $st (a launch failure, a timeout or a crash)" >&2; exit 2 ;;
    esac
    one "$ROOT/$name" "$@" >> "$work/pick"
  done
  sort -o "$work/pick" "$work/pick" || exit 2
  grep -v '^#' "$oracle" > "$work/entries"
  sort -c "$work/entries" 2> /dev/null || { echo "FAIL run.sh --$mode: $(basename "$oracle") is not in bytewise order" >&2; exit 2; }
  join -a1 "$work/entries" "$work/pick" > "$work/joined" || { echo "FAIL run.sh --$mode: merging failed" >&2; exit 2; }
  awk 'NF == 3 { print $1, $3; next } { print }' "$work/joined" > "$work/merged" || exit 2
  # (Every entry once, and those picked with their new hashes.)
  n=$(wc -l < "$work/entries")
  [ "$(wc -l < "$work/merged")" = "$n" ] && [ "$(cut -d' ' -f1 "$work/merged" | sort -u | wc -l)" = "$n" ] &&
    [ -z "$(comm -23 "$work/pick" "$work/merged")" ] ||
    { echo "FAIL run.sh --$mode: the merged oracle lost or repeated entries" >&2; exit 2; }
  { grep '^#' "$oracle"; echo "# $NOTE"; cat "$work/merged"; } > "$work/oracle" &&
    mv "$work/oracle" "$oracle" || { echo "FAIL run.sh --$mode: $(basename "$oracle") not replaced" >&2; exit 2; }
  echo "oracle: $(wc -l < "$work/pick") entries of $(basename "$oracle") re-recorded"
}

# The host's system headers, which the real code includes.
host() { echo "host: $("${GCC:-gcc}" -dumpfullversion 2>/dev/null || echo none) / $(ldd --version 2>/dev/null | head -1)"; }

export STAGED_PROJECTS="${STAGED_PROJECTS:-}"
if [ $mode = realcode ] || [ $mode = update-realcode ] || [ $mode = update-realcode-entries ]; then
  # The recorded host, checked before any project is run.
  if [ $mode = realcode ] || [ $mode = update-realcode-entries ]; then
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
  if [ $mode = update-realcode-entries ]; then
    [ $fail = 0 ] || { echo "FAIL real code: not recorded"; exit 1; }
    cp "$ORACLERC" "$work/new"
    for e in "${ENTRIES[@]}"; do
      line=$(awk -v e="$e" '$1 == e' "$work/now")
      [ -n "$line" ] || { echo "FAIL real code: no unit $e"; exit 1; }
      awk -v e="$e" '$1 == e { found = 1 } END { exit !found }' "$work/new" || { echo "FAIL real code: $e is not recorded"; exit 1; }
      awk -v e="$e" -v l="$line" '$1 == e { print l; next } { print }' "$work/new" > "$work/new2" && mv "$work/new2" "$work/new"
    done
    # The note under the recording header (and any notes before it).
    awk -v n="# $NOTE" 'NR == 1 { print; next } !done && !/^#/ { print n; done = 1 } { print }' "$work/new" > "$ORACLERC"
    echo "oracle: ${#ENTRIES[@]} real-code entries re-recorded"; exit 0
  fi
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
if [ $mode = update ]; then
  files | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/now"
  { echo "# recorded by lean-cfront built at $REV, before the split; $(native); path sha256"; cat "$work/now"; } > "$ORACLE"
  echo "oracle: $(wc -l < "$work/now") files recorded"; exit 0
fi
# The cross compiler the second target's oracle was recorded with.
recorded_cross() {
  head -1 "$ORACLE64" | sed -n -E 's/^# recorded by lean-cfront built at [0-9a-f]+, before the split, with --target=aarch64-linux; (cross: .+); path sha256$/\1/p'
}
if [ $mode = rerecord ]; then
  rerecord "$ORACLE"; exit 0
fi
if [ $mode = rerecord-aarch64 ]; then
  command -v "$AARCH64_CC" > /dev/null || { echo "FAIL no cross compiler $AARCH64_CC (AARCH64_CC)"; exit 1; }
  rec64=$(recorded_cross)
  [ -n "$rec64" ] || { echo "FAIL aarch64-linux: the first line of $ORACLE64 is not the recording header"; exit 1; }
  [ "$rec64" = "$(cross)" ] ||
    { echo "FAIL aarch64-linux: recorded with another cross compiler ($rec64; this is $(cross)): not re-recorded"; exit 1; }
  export AARCH64_CC
  rerecord "$ORACLE64" --target=aarch64-linux --cc="$AARCH64_CC"; exit 0
fi
if [ $mode = update-aarch64 ]; then
  command -v "$AARCH64_CC" > /dev/null || { echo "FAIL no cross compiler $AARCH64_CC (AARCH64_CC)"; exit 1; }
  export AARCH64_CC
  files64 | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one64 "$1"' _ {} | sort > "$work/now64"
  { echo "# recorded by lean-cfront built at $REV, before the split, with --target=aarch64-linux; $(cross); path sha256"
    cat "$work/now64"; } > "$ORACLE64"
  echo "oracle: $(wc -l < "$work/now64") files recorded for aarch64-linux"; exit 0
fi
recn=$(head -1 "$ORACLE" | sed -n -E 's/^# recorded by lean-cfront built at [0-9a-f]+, before the split; (native: .+); path sha256$/\1/p')
if [ -z "$recn" ]; then
  echo "FAIL the first line of $ORACLE is not the recording header"; fail=1
elif [ "$recn" != "$(native)" ]; then
  echo "skip the default target: recorded with another host compiler ($recn; this is $(native))"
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
  echo "skip aarch64-linux: recorded with another cross compiler ($rec64; this is $(cross))"
else
  export AARCH64_CC
  files64 | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one64 "$1"' _ {} | sort > "$work/now64"
  grep -v '^#' "$ORACLE64" > "$work/want64"
  compare "staged elaboration oracle, aarch64-linux" "$work/want64" "$work/now64"
fi
exit $fail
