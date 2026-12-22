#!/usr/bin/env bash
# The interpreter's programs (tests/interp/progs) on Target.aarch64_linux
# (PLAN.md, Testing 13): tests/emitc/run.sh round-trips them as objects
# (re-elaboration, declarations, data and bodies, the layout and static
# data cross-checks, idempotence), and this runs them. For each:
#  (a) the original, compiled by the cross compiler ($GCC) at -O0, runs
#      under $CFRONTEND_RUN (qemu-aarch64), through runguest.py: its stdout
#      (unbuffered, so what it prints before an abort is kept) and how it
#      ended. A program the emulator does not start, or that runs past the
#      deadline, is a failure, never an observation. Where the program has
#      an expect file (NAME.expect, see tests/interp/compare.py), the result
#      must be one it lists;
#  (b) `lean-cfront --target=aarch64-linux --emit=c` of it, compiled by the
#      cross compiler (with -Werror=implicit-function-declaration), gives
#      the same stdout and the same ending.
# The programs of tests/emitc/progs and the multi-file programs run in
# tests/emitc/run.sh, and the integration fixtures in
# tests/integration/run.sh, each once.
#
# A program's dialect is on its first line (`lean-cfront: -std=STD`), as
# for tests/emitc/run.sh; `needs-gcc: N` on one of its first two lines
# skips it with an older cross compiler, `--no-check` there runs the
# frontend without the checker, and `--minimal-math` with the minimal
# <math.h>. Programs whose meaning is x86-64's alone are
# listed in EXCLUDED with the reason. JOBS (default 8) programs run at once.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-aarch64-linux-gnu-gcc}"
export CFRONTEND_RUN="${CFRONTEND_RUN:-qemu-aarch64 -L ${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}}"
JOBS="${JOBS:-8}"
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT
# The preloaded library of runguest.py, built for the target.
if ! "$GCC" -shared -fPIC -O1 -o "$W/preload.so" "$ROOT/tests/aarch64/guest_preload.c" 2> "$W/err"; then
  echo "FAIL the guest preload library does not build:"; head -5 "$W/err"; exit 1
fi
# atomic_libatomic.c: GCC inlines its atomic accesses to misaligned members
# of packed structures as instructions that fault on AArch64 (the
# original dies of SIGBUS); the frontend calls libatomic for them, since
# they are not lock-free (PLAN.md, Expressions), and the output runs.
# x87_*.c: the x87 extended format of long double on x86-64 (their bytes
# and limits; binary128 has its own tests, tests/ldbl128/run.sh).
# builtin_expect_hint_locals.c: __builtin_expect of the value of an
# automatic object with a hint that writes the object or takes its address,
# which the frontend refuses on AArch64 (#538: GCC reads the object before
# or after the hint as the function takes its address or not).
declare -A EXCLUDED=([interp/progs/atomic_libatomic.c]="misaligned atomic accesses, which GCC's code does not survive on AArch64"
  [interp/progs/builtin_expect_hint_locals.c]="__builtin_expect of an automatic object's value with a hint that writes the object, refused on AArch64 (#538)")
for x in "$ROOT"/tests/interp/progs/x87_*.c; do
  EXCLUDED[interp/progs/${x##*/}]="x87 extended long double (x86-64 only)"
done
declare -p EXCLUDED > "$W/excluded.sh"
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
gccstd() { case $1 in c23|gnu23) echo gnu2x ;; *) echo gnu17 ;; esac; }
origstd() { case $1 in c23) echo c2x ;; gnu23) echo gnu2x ;; *) echo "$1" ;; esac; }
# runp <program> <stdout file>: how it ended (`exit N`, `signal N`); a
# non-zero status when the emulator did not run it to an end (the reason
# printed instead).
runp() { python3 -I "$ROOT/tests/aarch64/runguest.py" "$W/preload.so" "$1" "$2"; }

# one <file>: prints `ok`, `skip REASON` or `FAIL ...` lines; status 1 on a
# failure.
one() {
  local f=$1 rel name std gstd ostd needs w nc=() st est
  rel=${f#"$ROOT"/tests/}; name=${rel//\//_}; w="$W/$name"; mkdir -p "$w"
  if [ -n "${EXCLUDED[$rel]:-}" ]; then echo "skip $rel: ${EXCLUDED[$rel]}"; return 0; fi
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  gstd=$(gccstd "$std"); ostd=$(origstd "$std")
  needs=$(head -2 "$f" | sed -n 's|.*needs-gcc: \([0-9]*\).*|\1|p')
  if [ -n "$needs" ] && [ "$gccmajor" -lt "$needs" ]; then echo "skip $rel: needs GCC $needs"; return 0; fi
  if head -2 "$f" | grep -q -- '--no-check'; then nc=(--no-check); fi
  if head -2 "$f" | grep -q -- '--minimal-math'; then nc+=(--minimal-math); fi
  local fe=("$BIN" --target=aarch64-linux --cc="$GCC" -w "${nc[@]}" -std="$std")
  # `gcc-flags: FLAGS` on the first two lines (tests/interp/run.sh).
  local gflags; gflags=$(head -2 "$f" | sed -n 's|.*gcc-flags: \([^*]*[^* ]\) *\*/.*|\1|p')
  # shellcheck disable=SC2086
  if ! "$GCC" -O0 -std="$ostd" $gflags -w -o "$w/orig" "$f" -lm -latomic 2> "$w/err"; then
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
  echo "ok $rel ($st)"
}

export -f one runp gccstd origstd
export ROOT BIN GCC W gccmajor
# The job list: a kind and a path per job, NUL-delimited, given to the
# workers as positional arguments.
n=0
{
  for f in "$ROOT"/tests/interp/progs/*.c; do
    [ -e "$f" ] && printf 'one\0%s\0' "$f"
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
echo "aarch64-linux, the interpreter's programs: $oks agree with their --emit=c round trip, $skips skipped, $fails fail, of $n"
# xargs exits 123 when a worker failed, and otherwise non-zero when it could
# not run them all; every job must report.
if [ $xs -ne 0 ] && [ "$fails" = 0 ]; then echo "FAIL the job dispatch failed (xargs status $xs)"; exit 1; fi
[ "$fails" = 0 ] && [ "$xs" = 0 ] && [ $((oks + skips)) = "$n" ] && [ "$oks" -gt 0 ]
