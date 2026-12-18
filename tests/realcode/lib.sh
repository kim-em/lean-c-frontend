# Shared by the real-code tests (run.sh, musl.sh); sourced, not run.
#
# Sets ROOT, BIN, GCC, NM, CACHE, JOBS, `fail` and `work` (a new temporary
# directory, removed on exit), and defines `fetch`, `unpack`, `unit`,
# `units` and `same`.
#
# `unit` reads two optional variables (exported by the caller):
#   UNIT_GCC_FLAGS  more flags for GCC, both when it compiles the --emit=c
#                   output and when it compiles the original (code generation
#                   options such as -fno-stack-protector);
#   UNIT_KEEP_DIRS  when 1, a file's outputs keep its directories (OUT/a/b.c
#                   for a/b.c), for projects whose file names repeat across
#                   directories; otherwise they are named by the file's
#                   base name;
#   UNIT_REF_ONLY   a file of `FILE SYMBOL REASON...` lines (and # comments):
#                   external symbols that GCC's object of FILE defines and
#                   the --emit=c object does not, for code that the
#                   project compiles only for a GCC version later than the
#                   one the frontend presents itself as (4.2.1). Each must
#                   be defined by the one and not by the other.
#
# With STAGED_HASHES set (tests/staged/run.sh --realcode), `units` only
# appends to that file, for each unit, `LABEL/FILE SHA256` of its
# `--emit=json --diagnostics=json` output (with the built-in preprocessor
# and the project's flags) and exit status, and sets units_ok=0, so that
# the project's own tests are skipped; `staged_hash_excluded` hashes a
# project's excluded files the same way. A runner that has hashed all its
# units calls `staged_finish NAME`, which, when nothing failed, records NAME
# in `$STAGED_HASHES.done` and exits (tests/staged/run.sh requires every
# runner there). The output names this run's temporary directory (the
# sources are unpacked there, and musl's generated headers are made
# there): the directory a source archive is unpacked into is replaced with
# `@SRC@` and the rest of the temporary directory with `@WORK@`, as literal
# paths followed by `/`, and the directory of the frontend's own headers
# with `@HDRCACHE@`, before hashing (tests/staged/run.sh pins that
# directory, XDG_CACHE_HOME, so that its length, which moves the offsets
# after the frontend's own headers, is the same everywhere, and keeps the
# downloads in CFRONTEND_REALCODE_CACHE); each unit has 600 seconds.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
NM="${NM:-nm}"
CACHE="${CFRONTEND_REALCODE_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/cfrontend/realcode}"
JOBS="${CFRONTEND_REALCODE_JOBS:-$(n=$(nproc 2>/dev/null || echo 2); [ "$n" -gt 8 ] && n=8; echo "$n")}"
mkdir -p "$CACHE"
fail=0
export BIN GCC NM

# backoff DESC CMD...: runs CMD until it succeeds, up to
# $CFRONTEND_FETCH_TRIES times (default 6), waiting between attempts
# $CFRONTEND_FETCH_DELAY seconds (default 20), doubled after each: about 10
# minutes in all, so that a server that is unreachable for a few minutes
# (musl.libc.org, nightly run 49966678754: four attempts over 9 minutes
# each timed out connecting) does not fail the run. Both must be integers,
# the count positive.
backoff() {
  local desc=$1 tries=${CFRONTEND_FETCH_TRIES:-6} delay=${CFRONTEND_FETCH_DELAY:-20} i; shift
  if ! [[ $tries =~ ^[1-9][0-9]*$ && $delay =~ ^[0-9]+$ ]]; then
    echo "$desc: CFRONTEND_FETCH_TRIES ($tries) must be a positive integer and CFRONTEND_FETCH_DELAY ($delay) an integer" >&2
    return 1
  fi
  for ((i = 1; ; i++)); do
    "$@" && return 0
    if [ "$i" -ge "$tries" ]; then echo "$desc: attempt $i of $tries failed, giving up" >&2; return 1; fi
    echo "$desc: attempt $i of $tries failed, retrying in $delay s" >&2
    sleep "$delay"; delay=$((delay * 2))
  done
}
export -f backoff

# fetch_once FILE URL SHA256: one download of URL to FILE, which must have
# the SHA-256 (removed otherwise).
fetch_once() {
  curl -sSfL --connect-timeout 30 --max-time 900 -o "$1" "$2" &&
    echo "$3  $1" | sha256sum -c --quiet - 2>/dev/null || { rm -f "$1"; return 1; }
}

# fetch NAME URL SHA256: the cached CACHE/NAME, downloaded from URL when it
# is missing or does not have the pinned SHA-256 (with retries, `backoff`;
# a download with another hash is an attempt that failed). The hash is
# checked in every case.
fetch() { # name url sha256
  local f="$CACHE/$1"
  if [ ! -f "$f" ] || ! echo "$3  $f" | sha256sum -c --quiet - 2>/dev/null; then
    # (Each attempt fails fast when the server does not answer: curl's own
    # retries, a second apart, did not outlast an outage.)
    backoff "fetching $2" fetch_once "$f.tmp" "$2" "$3" || { echo "FAIL fetching $2"; return 1; }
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

# recon_report_ok FILE: FILE is one valid report of `--emit=reconstruct`,
# one line with every count a number (0 nodes too, for an empty unit).
recon_report_ok() {
  [ -f "$1" ] && [ "$(wc -l < "$1")" = 1 ] &&
    grep -qE '^reconstruction ok: [0-9]+ nodes \([0-9]+ of several pieces, [0-9]+ with a macro invocation, [0-9]+ from several files\), [0-9]+ exact, [0-9]+ re-parsed$' "$1"
}
export -f recon_report_ok

# recon_totals OUT CPP FILES...: the nodes checked and re-parsed with --cpp=CPP
# over the reports OUT/NAME.recon-CPP of FILES (named as `unit` names its
# outputs), as `NODES REPARSED`; fails, naming the file, if one is missing
# or not a valid report.
recon_totals() {
  local out=$1 cpp=$2 f b n=0 r=0 x; shift 2
  for f in "$@"; do
    b=$(basename "$f" .c); [ "${UNIT_KEEP_DIRS:-0}" = 1 ] && b=${f%.c}
    recon_report_ok "$out/$b.recon-$cpp" || { echo "no valid report for $f"; return 1; }
    x=$(sed -E 's/^reconstruction ok: ([0-9]+) nodes .*, ([0-9]+) re-parsed$/\1 \2/' "$out/$b.recon-$cpp")
    n=$((n + ${x% *})); r=$((r + ${x#* }))
  done
  echo "$n $r"
}

# Self-test of the reports (lib.sh is sourced by each real-code script): two
# units, one with zero nodes, total 5 and 1; a missing report, a second
# report and a blank count fail.
recon_selftest() {
  local d; d=$(mktemp -d) || return 1
  local good='reconstruction ok: 5 nodes (0 of several pieces, 0 with a macro invocation, 0 from several files), 5 exact, 1 re-parsed'
  local zero='reconstruction ok: 0 nodes (0 of several pieces, 0 with a macro invocation, 0 from several files), 0 exact, 0 re-parsed'
  echo "$good" > "$d/a.recon-internal"; echo "$zero" > "$d/b.recon-internal"
  local res bad=""
  # (Each case in a subshell of its own, so that one cannot stop the others.)
  res=$( (recon_totals "$d" internal a.c b.c) 2>&1) && [ "$res" = "5 1" ] || bad+=" valid($res)"
  recon_report_ok "$d/a.recon-internal" && recon_report_ok "$d/b.recon-internal" || bad+=" valid-report"
  recon_report_ok "$d/c.recon-internal" && bad+=" missing-report"
  (recon_totals "$d" internal a.c b.c c.c) > /dev/null 2>&1 && bad+=" missing"
  printf '%s\n%s\n' "$good" "$good" > "$d/c.recon-internal"
  recon_report_ok "$d/c.recon-internal" && bad+=" two-reports-report"
  (recon_totals "$d" internal a.c c.c) > /dev/null 2>&1 && bad+=" two-reports"
  echo "${good/5 nodes/ nodes}" > "$d/c.recon-internal"
  recon_report_ok "$d/c.recon-internal" && bad+=" blank-count-report"
  (recon_totals "$d" internal a.c c.c) > /dev/null 2>&1 && bad+=" blank-count"
  : > "$d/c.recon-internal"
  recon_report_ok "$d/c.recon-internal" && bad+=" empty-report"
  (recon_totals "$d" internal a.c c.c) > /dev/null 2>&1 && bad+=" empty"
  rm -rf "$d"
  [ -z "$bad" ] || { echo "FAIL the self-test of the reconstruction reports (lib.sh):$bad"; return 1; }
}
recon_selftest || fail=1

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
  # (UNIT_GCC_FLAGS is split into words.)
  local gflags=(${UNIT_GCC_FLAGS:-})
  name="$label/$f"; b=$(basename "$f" .c); e="$out/$b"
  if [ "${UNIT_KEEP_DIRS:-0}" = 1 ]; then
    b=${f%.c}; e="$out/$b"; mkdir -p "$(dirname "$e")" "$(dirname "$out/ref/$b")"
  fi
  bad() { echo "FAIL $name: $1"; [ -n "${2:-}" ] && head -5 "$2" | sed 's/^/  /'; return 1; }
  cd "$dir" || { bad "no directory $dir"; return 1; }
  "$BIN" --cc="$GCC" -std="$std" "$@" -w --emit=c "$f" -o "$e.c" 2> "$e.err" ||
    { bad "--emit=c failed" "$e.err"; return 1; }
  # The JSON encoding decodes to the same program (PLAN.md, Testing 6).
  "$BIN" --cc="$GCC" -std="$std" "$@" -w --emit=json-roundtrip "$f" > /dev/null 2> "$e.err" ||
    { bad "JSON round trip" "$e.err"; return 1; }
  # The reconstruction test (PLAN.md, Source fidelity), with both
  # preprocessors; its statistics (OUT/NAME.recon-CPP) are summed by `units`.
  local cpp
  for cpp in internal external; do
    "$BIN" --cc="$GCC" -std="$std" "$@" -w --cpp=$cpp --emit=reconstruct "$f" > "$e.recon-$cpp" 2> "$e.err" ||
      { bad "the reconstruction test (--cpp=$cpp)" "$e.err"; return 1; }
    recon_report_ok "$e.recon-$cpp" ||
      { bad "the reconstruction test (--cpp=$cpp) exits 0 without a valid report" "$e.recon-$cpp"; return 1; }
  done
  # The output elaborates again without diagnostics, to the same text, in
  # the original's dialect (for c99, the output marks C11 forms with
  # __extension__, and its header names the dialect; docs/DIALECTS.md).
  "$BIN" --cc="$GCC" -std="$std" --emit=c "$e.c" -o "$e.2.c" 2> "$e.err" ||
    { bad "the --emit=c output does not elaborate" "$e.err"; return 1; }
  [ -s "$e.err" ] && { bad "the --emit=c output elaborates with diagnostics" "$e.err"; return 1; }
  cmp -s "$e.c" "$e.2.c" || { bad "printing the --emit=c output again changes it"; return 1; }
  rm -f "$e.2.c"
  # The output is the same program as the original, normalised.
  "$BIN" --cc="$GCC" -std="$std" "$@" -w --emit=decls "$f" > "$e.d0" 2> "$e.err" &&
    "$BIN" --cc="$GCC" -std="$std" --emit=decls "$e.c" > "$e.d1" 2>> "$e.err" ||
    { bad "--emit=decls failed" "$e.err"; return 1; }
  diff -u "$e.d0" "$e.d1" > "$e.err" ||
    { bad "the --emit=c output elaborates to another program (--emit=decls)" "$e.err"; return 1; }
  rm -f "$e.d0" "$e.d1"
  "$GCC" -O0 -std=gnu17 "${gflags[@]}" -Werror=implicit-function-declaration -c "$e.c" -o "$e.o" 2> "$e.err" ||
    { bad "GCC rejects the --emit=c output" "$e.err"; return 1; }
  if grep -q 'in inline function .* which is not static' "$e.err"; then
    bad "the --emit=c output refers to internal linkage from an inline definition" "$e.err"; return 1
  fi
  "$GCC" -O0 -std="$std" "${gflags[@]}" "$@" -w -c "$f" -o "$out/ref/$b.o" 2> "$e.err" ||
    { bad "GCC rejects the original" "$e.err"; return 1; }
  local s1 s2
  "$NM" -g --defined-only "$out/ref/$b.o" > "$e.nm0" 2> "$e.err" &&
    "$NM" -g --defined-only "$e.o" > "$e.nm1" 2>> "$e.err" ||
    { bad "the symbol inventory failed ($NM)" "$e.err"; return 1; }
  s1=$(awk 'NF { print $(NF-1), $NF }' "$e.nm0"); s2=$(awk 'NF { print $(NF-1), $NF }' "$e.nm1")
  if [ -n "${UNIT_REF_ONLY:-}" ]; then
    local only x
    only=$(awk -v f="$f" '!/^#/ && $1 == f { print $2 }' "$UNIT_REF_ONLY")
    for x in $only; do
      awk -v x="$x" '$2 == x { y = 1 } END { exit !y }' <<< "$s1" && ! awk -v x="$x" '$2 == x { y = 1 } END { exit !y }' <<< "$s2" ||
        { bad "$x is listed as defined by GCC's object only, and is not"; return 1; }
      s1=$(awk -v x="$x" '$2 != x' <<< "$s1")
    done
  fi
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
# staged_wanted LABEL: whether the staged collection hashes the project
# LABEL: every project, unless STAGED_PROJECTS (space-separated labels,
# tests/staged/run.sh --realcode PROJECT...) names some.
staged_wanted() {
  [ -z "${STAGED_PROJECTS:-}" ] || [[ " $STAGED_PROJECTS " == *" $1 "* ]]
}

# staged_skipped LABEL: the staged collection does not hash the project
# LABEL, which is then not fetched either.
staged_skipped() {
  [ -n "${STAGED_HASHES:-}" ] && ! staged_wanted "$1"
}

# staged_hash LABEL DIR STD FILE FLAG...: the staged elaboration oracle's
# line for a unit (STAGED_HASHES). A run of the frontend that does not end
# as the frontend ends (0, or 1 with its diagnostics: not a failure to
# launch it, a timeout, a crash, an uncaught exception or a panic, as
# tests/staged/run.sh's `frontend_ok`) gives no line, says so, and fails.
staged_hash() {
  local label=$1 dir=$2 std=$3 f=$4; shift 4
  local h o st
  local w
  # The temporary directory as a literal in a sed regular expression.
  w=$(printf '%s' "$STAGED_WORK" | sed 's/[][\\.*^$#+?(){}|]/\\&/g')
  # The directory of the frontend's own headers (as tests/staged/run.sh).
  local hc
  hc=$(printf '%s' "${XDG_CACHE_HOME:-${HOME:-}/.cache}" | sed 's/[][\\.*^$#+?(){}|]/\\&/g')
  [ -d "$dir" ] || { echo "FAIL $label/$f: no directory $dir" >&2; return 1; }
  o=$(mktemp) || return 1
  (cd "$dir" && exec timeout 600 "$BIN" --cc="$GCC" -std="$std" "$@" --cpp=internal --emit=json --diagnostics=json "$f") \
    > "$o" 2>&1
  st=$?
  if ! { case $st in 0|1) true ;; *) false ;; esac && ! grep -q -E '^(uncaught exception: |PANIC at |INTERNAL PANIC)' "$o"; }; then
    echo "FAIL $label/$f: the run of the frontend failed (exit $st): $(head -c 200 "$o")" >&2; rm -f "$o"; return 1
  fi
  h=$({ cat "$o"; echo "exit $st"; } |
      sed -E -e "s#$w/src\.[A-Za-z0-9]{6}/#@SRC@/#g" -e "s#$w/#@WORK@/#g" -e "s#$hc/cfrontend/include-[^/\"]*#@HDRCACHE@#g" |
      sha256sum | cut -c1-64) || { rm -f "$o"; return 1; }
  rm -f "$o"
  echo "$label/$f $h"
}
export -f staged_hash

# staged_hash_excluded LABEL DIR STD FLAGS... -- FILES...: the staged
# oracle's lines for a project's excluded files (STAGED_HASHES), which
# `units` does not elaborate.
staged_hash_excluded() {
  local label=$1 dir=$2 std=$3; shift 3
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  staged_wanted "$label" || return 0
  [ $# -gt 0 ] || { echo "FAIL $label: no excluded files"; fail=1; return; }
  export STAGED_WORK="$work"
  printf '%s\0' "$@" | xargs -0 -I{} -P "$JOBS" bash -c 'staged_hash "$@"' _ "$label" "$dir" "$std" {} "${flags[@]}" \
    >> "$STAGED_HASHES" || { echo "FAIL $label: hashing the excluded files"; fail=1; }
}

# staged_finish NAME: the end of a runner's staged collection.
staged_finish() {
  if [ "$fail" = 0 ]; then echo "$1" >> "$STAGED_HASHES.done"; fi
  exit "$fail"
}

units() {
  local label=$1 dir=$2 out=$3 std=$4 kind=$5; shift 5
  local flags=()
  while [ "$1" != "--" ]; do flags+=("$1"); shift; done; shift
  units_ok=0
  if [ -n "${STAGED_HASHES:-}" ]; then
    staged_wanted "$label" || return 0
    if [ ! -d "$dir" ] || [ $# -eq 0 ]; then
      echo "FAIL $label: no translation units found in $dir"; fail=1; return
    fi
    export STAGED_WORK="$work"
    printf '%s\0' "$@" | xargs -0 -I{} -P "$JOBS" bash -c 'staged_hash "$@"' _ "$label" "$dir" "$std" {} "${flags[@]}" \
      >> "$STAGED_HASHES" || { echo "FAIL $label: hashing the units"; fail=1; }
    return
  fi
  if [ ! -d "$dir" ] || [ $# -eq 0 ]; then
    echo "FAIL $label: no translation units found in $dir"; fail=1; return
  fi
  mkdir -p "$out/ref"
  local t0=$SECONDS log="$out/units.log" xs=0
  printf '%s\0' "$@" | xargs -0 -I{} -P "$JOBS" bash -c 'unit "$@"' _ "$label" "$dir" "$out" "$std" "$kind" {} "${flags[@]}" > "$log" 2>&1 || xs=1
  local nf
  nf=$(grep -c '^FAIL' "$log")
  cat "$log"
  # The nodes that the reconstruction test checked and re-parsed, by
  # preprocessor, from one valid report per unit: each must check some, and
  # re-parse some.
  local cpp recon="" lowrecon=0
  if [ "$nf" = 0 ] && [ $xs = 0 ]; then
    for cpp in internal external; do
      local tot
      if ! tot=$(recon_totals "$out" $cpp "$@"); then
        echo "FAIL $label: the reconstruction test (--cpp=$cpp): $tot"; lowrecon=1; continue
      fi
      recon+="${recon:+; }--cpp=$cpp: ${tot% *} nodes, ${tot#* } re-parsed"
      case $tot in 0\ * | *\ 0)
        echo "FAIL $label: the reconstruction test checked or re-parsed no nodes with --cpp=$cpp ($recon)"; lowrecon=1 ;; esac
    done
  fi
  if [ "$nf" = 0 ] && [ $xs = 0 ] && [ $lowrecon = 0 ]; then
    units_ok=1
    echo "ok $label: $# translation units reconstructed ($recon), elaborated, checked, round-tripped through --emit=c and compiled ($((SECONDS - t0)) s)"
  else
    [ $lowrecon = 1 ] || echo "FAIL $label: $nf of $# translation units failed"
    fail=1
  fi
}

# same NAME FILE1 FILE2: the two results agree.
same() {
  if ! cmp -s "$2" "$3"; then
    echo "FAIL $1: the --emit=c build and the reference differ:"; diff "$2" "$3" | head -20 | sed 's/^/  /'; fail=1; return 1
  fi
}

# (CFRONTEND_REALCODE_KEEP=1 keeps it, for debugging.)
work=$(mktemp -d)
if [ "${CFRONTEND_REALCODE_KEEP:-0}" = 1 ]; then echo "work directory: $work"; else trap 'rm -rf "$work"' EXIT; fi
