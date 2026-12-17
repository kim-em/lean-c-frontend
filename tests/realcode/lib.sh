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
  # The nodes that the reconstruction test checked and re-parsed, by
  # preprocessor: each must check some, and re-parse some.
  local cpp recon="" lowrecon=0
  if [ "$nf" = 0 ] && [ $xs = 0 ]; then
    for cpp in internal external; do
      local tot b f
      tot=$(for f in "$@"; do
          b=$(basename "$f" .c); [ "${UNIT_KEEP_DIRS:-0}" = 1 ] && b=${f%.c}
          cat "$out/$b.recon-$cpp"
        done | awk '/^reconstruction ok: / { n += $3; r += $(NF-1) } END { print n + 0, r + 0 }')
      recon+="${recon:+; }--cpp=$cpp: ${tot% *} nodes, ${tot#* } re-parsed"
      case $tot in 0\ * | *\ 0) lowrecon=1 ;; esac
    done
    [ $lowrecon = 1 ] && echo "FAIL $label: the reconstruction test checked or re-parsed no nodes with a preprocessor ($recon)"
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
