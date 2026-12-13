#!/usr/bin/env bash
# The --emit=c round trip for Target.aarch64_linux (PLAN.md, Testing 13),
# on the whole runnable corpus: every program of tests/interp/progs and
# tests/emitc/progs, and the multi-file programs of tests/emitc/multi and
# tests/integration. For each:
#  (a) the original, compiled by the cross compiler ($GCC) at -O0, runs
#      under $CFRONTEND_RUN (qemu-aarch64), through runguest.py: its stdout
#      (unbuffered, so what it prints before an abort is kept) and how it
#      ended. A program the emulator does not start, or that runs past the
#      deadline, is a failure, never an observation. Where the program has
#      an expect file (NAME.expect, see tests/interp/compare.py), the result
#      must be one it lists;
#  (b) `lean-cfront --target=aarch64-linux --emit=c` of it (of each file),
#      compiled by the cross compiler (with
#      -Werror=implicit-function-declaration) and linked, gives the same
#      stdout and the same ending;
#  (c) for single-file programs, the original and the --emit=c output
#      elaborate, for the target, to the same declarations, composite and
#      enum tables and static data under the normalisation of docs/AST.md
#      (`--emit=decls`);
#  (d) for single-file programs, the layout cross-check
#      (tests/layout/crosscheck.py: sizes, offsets and bit-field probes, run
#      under the emulator) and the static data cross-check
#      (tests/staticdata/crosscheck.py: per symbol, extent, defined bytes and
#      relocations) pass against the cross compiler, on the original and on
#      the --emit=c output. Programs whose names begin with headers_ have
#      none; the multi-file programs' files are not checked one by one.
# The x86-64 round trip (tests/emitc/run.sh) also checks diagnostics,
# symbols and idempotence.
#
# A program's dialect is on its first line (`lean-cfront: -std=STD`), as
# for tests/emitc/run.sh; `needs-gcc: N` on one of its first two lines
# skips it with an older cross compiler, and `--no-check` there runs the
# frontend without the checker. Programs whose meaning is x86-64's alone are
# listed in EXCLUDED with the reason. JOBS (default 8) programs run at once.
# READELF and OBJCOPY default to the cross compiler's (TRIPLE-readelf).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-aarch64-linux-gnu-gcc}"
export CFRONTEND_RUN="${CFRONTEND_RUN:-qemu-aarch64 -L ${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}}"
export CFRONTEND_TARGET=aarch64-linux
TRIPLE="$("$GCC" -dumpmachine)"
export READELF="${READELF:-$TRIPLE-readelf}" OBJCOPY="${OBJCOPY:-$TRIPLE-objcopy}"
JOBS="${JOBS:-8}"
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT
# The preloaded library of runguest.py, built for the target.
if ! "$GCC" -shared -fPIC -O1 -o "$W/preload.so" "$ROOT/tests/aarch64/guest_preload.c" 2> "$W/err"; then
  echo "FAIL the guest preload library does not build:"; head -5 "$W/err"; exit 1
fi
# x86-64 assembly: the asm statements of AArch64 are tested by
# tests/asm/aarch64-linux (tests/asm/run.sh).
# atomic_libatomic.c: GCC inlines its atomic accesses to misaligned members
# of packed structures as instructions that fault on AArch64 (the
# original dies of SIGBUS); the frontend calls libatomic for them, since
# they are not lock-free (PLAN.md, Expressions), and the output runs.
declare -A EXCLUDED=([emitc/progs/asm_x86.c]="x86-64 asm statements"
  [interp/progs/atomic_libatomic.c]="misaligned atomic accesses, which GCC's code does not survive on AArch64")
declare -p EXCLUDED > "$W/excluded.sh"
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
gccstd() { case $1 in c23|gnu23) echo gnu2x ;; *) echo gnu17 ;; esac; }
origstd() { case $1 in c23) echo c2x ;; gnu23) echo gnu2x ;; *) echo "$1" ;; esac; }
# runp <program> <stdout file>: how it ended (`exit N`, `signal N`); a
# non-zero status when the emulator did not run it to an end (the reason
# printed instead).
runp() { python3 -I "$ROOT/tests/aarch64/runguest.py" "$W/preload.so" "$1" "$2"; }
# The frontend for the cross-checks, which give it their own options.
printf '#!/usr/bin/env bash\nexec "%s" -w "$@"\n' "$BIN" > "$W/fe"
printf '#!/usr/bin/env bash\nexec "%s" -w --no-check "$@"\n' "$BIN" > "$W/fe-nc"
chmod +x "$W/fe" "$W/fe-nc"

# one <file>: prints `ok`, `skip REASON` or `FAIL ...` lines; status 1 on a
# failure.
one() {
  local f=$1 rel name std gstd ostd needs w nc=() st est xfe="$W/fe"
  rel=${f#"$ROOT"/tests/}; name=${rel//\//_}; w="$W/$name"; mkdir -p "$w"
  if [ -n "${EXCLUDED[$rel]:-}" ]; then echo "skip $rel: ${EXCLUDED[$rel]}"; return 0; fi
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  gstd=$(gccstd "$std"); ostd=$(origstd "$std")
  needs=$(head -2 "$f" | sed -n 's|.*needs-gcc: \([0-9]*\).*|\1|p')
  if [ -n "$needs" ] && [ "$gccmajor" -lt "$needs" ]; then echo "skip $rel: needs GCC $needs"; return 0; fi
  if head -2 "$f" | grep -q -- '--no-check'; then nc=(--no-check); xfe="$W/fe-nc"; fi
  local fe=("$BIN" --target=aarch64-linux --cc="$GCC" -w "${nc[@]}" -std="$std")
  if ! "$GCC" -O0 -std="$ostd" -w -o "$w/orig" "$f" -lm -latomic 2> "$w/err"; then
    echo "FAIL $rel: the cross compiler rejects the original: $(head -1 "$w/err")"; return 1
  fi
  if ! st=$(runp "$w/orig" "$w/out.orig"); then echo "FAIL $rel: the original did not run: $st"; return 1; fi
  if [ -e "${f%.c}.expect" ] &&
     ! python3 -I "$ROOT/tests/interp/compare.py" expect "${f%.c}.expect" "$w/out.orig" "$st"; then
    echo "FAIL $rel: the original's result is not in its expect file"; return 1
  fi
  if ! "${fe[@]}" --emit=c "$f" > "$w/e.c" 2> "$w/err"; then
    echo "FAIL $rel: --emit=c failed: $(head -1 "$w/err")"; return 1
  fi
  if ! "$GCC" -O0 -std="$gstd" -Werror=implicit-function-declaration -w -o "$w/emit" "$w/e.c" -lm -latomic 2> "$w/err"; then
    echo "FAIL $rel: the cross compiler rejects the --emit=c output: $(grep -m1 error "$w/err")"; return 1
  fi
  if ! est=$(runp "$w/emit" "$w/out.emit"); then echo "FAIL $rel: the --emit=c output did not run: $est"; return 1; fi
  if [ "$est" != "$st" ] || ! cmp -s "$w/out.orig" "$w/out.emit"; then
    echo "FAIL $rel: the --emit=c round trip gives $est, the original $st$(cmp -s "$w/out.orig" "$w/out.emit" || echo ', and stdout differs')"
    diff "$w/out.orig" "$w/out.emit" | head -6 | sed 's/^/  /'; return 1
  fi
  if ! "${fe[@]}" --emit=decls "$f" > "$w/d.orig" 2> "$w/err" ||
     ! "${fe[@]}" --emit=decls "$w/e.c" > "$w/d.emit" 2>> "$w/err"; then
    echo "FAIL $rel: --emit=decls failed: $(head -1 "$w/err")"; return 1
  fi
  if ! diff "$w/d.orig" "$w/d.emit" > "$w/diff"; then
    echo "FAIL $rel: the --emit=c output elaborates to different declarations or data"
    head -8 "$w/diff" | sed 's/^/  /'; return 1
  fi
  local g
  for g in "$f" "$w/e.c"; do
    if ! GCC="$GCC" python3 "$ROOT/tests/layout/crosscheck.py" "$xfe" "$GCC" "$std" "$g" > "$w/err" 2>&1; then
      echo "FAIL $rel: the layout cross-check fails on $(basename "$g")"; grep -m3 -E 'FAIL|MISMATCH' "$w/err" | sed 's/^/  /'; return 1
    fi
    if ! GCC="$GCC" CFRONTEND_CORPUS=1 python3 "$ROOT/tests/staticdata/crosscheck.py" "$xfe" "$std" "$g" > "$w/err" 2>&1; then
      echo "FAIL $rel: the static data cross-check fails on $(basename "$g")"; grep -m3 FAIL "$w/err" | sed 's/^/  /'; return 1
    fi
  done
  echo "ok $rel ($st)"
}

# multi <dir>: the files of a multi-file program, linked.
multi() {
  local d=${1%/} rel name w st est objs=() f b
  rel=${d#"$ROOT"/tests/}; name=${rel//\//_}; w="$W/$name"; mkdir -p "$w"
  if [ -f "$d/targets" ] && ! grep -qx aarch64-linux "$d/targets"; then
    echo "skip $rel: for $(tr '\n' ' ' < "$d/targets")only"; return 0
  fi
  if ! "$GCC" -O0 -std=gnu17 -w "$d"/*.c -o "$w/orig" -latomic 2> "$w/err"; then
    echo "FAIL $rel: the cross compiler rejects the original: $(head -1 "$w/err")"; return 1
  fi
  if ! st=$(runp "$w/orig" "$w/out.orig"); then echo "FAIL $rel: the original did not run: $st"; return 1; fi
  for f in "$d"/*.c; do
    b=$(basename "$f" .c)
    if ! "$BIN" --target=aarch64-linux --cc="$GCC" -w --emit=c "$f" > "$w/$b.e.c" 2> "$w/err"; then
      echo "FAIL $rel: --emit=c of $b.c failed: $(head -1 "$w/err")"; return 1
    fi
    objs+=("$w/$b.e.c")
  done
  if ! "$GCC" -O0 -std=gnu17 -Werror=implicit-function-declaration -w "${objs[@]}" -o "$w/emit" -latomic 2> "$w/err"; then
    echo "FAIL $rel: the --emit=c outputs do not compile and link: $(grep -m1 error "$w/err")"; return 1
  fi
  if ! est=$(runp "$w/emit" "$w/out.emit"); then echo "FAIL $rel: the --emit=c output did not run: $est"; return 1; fi
  if [ "$est" != "$st" ] || ! cmp -s "$w/out.orig" "$w/out.emit"; then
    echo "FAIL $rel: the linked --emit=c outputs give $est, the original $st (or stdout differs)"; return 1
  fi
  echo "ok $rel ($st)"
}

export -f one multi runp gccstd origstd
export ROOT BIN GCC W gccmajor
# The job list: a kind and a path per job, NUL-delimited, given to the
# workers as positional arguments.
n=0
{
  for f in "$ROOT"/tests/interp/progs/*.c "$ROOT"/tests/emitc/progs/*.c; do
    [ -e "$f" ] && printf 'one\0%s\0' "$f"
  done
  for d in "$ROOT"/tests/emitc/multi/*/ "$ROOT"/tests/integration/*/; do
    compgen -G "$d*.c" > /dev/null && printf 'multi\0%s\0' "$d"
  done
} > "$W/jobs"
n=$(tr -cd '\0' < "$W/jobs" | wc -c); n=$((n / 2))
# Each worker appends its lines to its own file, so that the lines of
# concurrent jobs do not interleave.
mkdir "$W/out"
xargs -0 -n 2 -P "$JOBS" bash -c 'source "$W/excluded.sh"; o=$(mktemp "$W/out/r.XXXXXX"); "$1" "$2" > "$o" 2>&1' _ < "$W/jobs"
xs=$?
cat "$W"/out/r.* > "$W/results" 2> /dev/null
grep -v '^ok ' "$W/results" || true
oks=$(grep -c '^ok ' "$W/results"); skips=$(grep -c '^skip ' "$W/results"); fails=$(grep -c '^FAIL ' "$W/results")
echo "aarch64-linux --emit=c round trip: $oks programs agree, $skips skipped, $fails fail, of $n"
# xargs exits 123 when a worker failed, and otherwise non-zero when it could
# not run them all; every job must report.
if [ $xs -ne 0 ] && [ "$fails" = 0 ]; then echo "FAIL the job dispatch failed (xargs status $xs)"; exit 1; fi
[ "$fails" = 0 ] && [ "$xs" = 0 ] && [ $((oks + skips)) = "$n" ] && [ "$oks" -gt 0 ]
