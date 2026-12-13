#!/usr/bin/env bash
# The --emit=c round trip for Target.aarch64_linux (PLAN.md, Testing 13),
# on the whole runnable corpus: every program of tests/interp/progs and
# tests/emitc/progs, and the multi-file programs of tests/emitc/multi and
# tests/integration. For each:
#  (a) the original, compiled by the cross compiler ($GCC) at -O0, runs
#      under $CFRONTEND_RUN (qemu-aarch64): its stdout and exit status;
#  (b) `lean-cfront --target=aarch64-linux --emit=c` of it (of each file),
#      compiled by the cross compiler (with
#      -Werror=implicit-function-declaration) and linked, gives the same
#      stdout and exit status;
#  (c) for single-file programs, the original and the --emit=c output
#      elaborate, for the target, to the same declarations, composite and
#      enum tables and static data under the normalisation of docs/AST.md
#      (`--emit=decls`), so the output's layouts and data are the
#      original's.
# The x86-64 round trip (tests/emitc/run.sh) also checks diagnostics,
# symbols, the layout and static data cross-checks and idempotence; on
# AArch64 the layout and static data cross-checks run on their own fixtures
# (tests/layout/run.sh, tests/staticdata/run.sh).
#
# A program's dialect is on its first line (`lean-cfront: -std=STD`), as
# for tests/emitc/run.sh; `needs-gcc: N` on one of its first two lines
# skips it with an older cross compiler, and `--no-check` there runs the
# frontend without the checker. Programs whose meaning is x86-64's alone are
# listed in EXCLUDED with the reason. JOBS (default 8) programs run at once.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-aarch64-linux-gnu-gcc}"
read -r -a RUN <<< "${CFRONTEND_RUN:-qemu-aarch64 -L ${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}}"
JOBS="${JOBS:-8}"
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT
# x86-64 assembly: the asm statements of AArch64 are tested by
# tests/asm/aarch64-linux (tests/asm/run.sh).
# atomic_libatomic.c: GCC inlines its atomic accesses to misaligned members
# of packed structures as instructions that fault on AArch64 (the
# original dies of SIGBUS); the frontend calls libatomic for them, since
# they are not lock-free (PLAN.md, Expressions), and the output runs.
declare -A EXCLUDED=([emitc/progs/asm_x86.c]="x86-64 asm statements"
  [interp/progs/atomic_libatomic.c]="misaligned atomic accesses, which GCC's code does not survive on AArch64")
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
gccstd() { case $1 in c23|gnu23) echo gnu2x ;; *) echo gnu17 ;; esac; }
origstd() { case $1 in c23) echo c2x ;; gnu23) echo gnu2x ;; *) echo "$1" ;; esac; }
# Runs a program, with a time limit: stdout to $2, `exit N` on stdout.
# Without core files (qemu writes them to the working directory).
runp() { ulimit -c 0; timeout 120 "${RUN[@]}" "$1" > "$2" 2> "$2.err"; echo "exit $?"; }

# one <file>: prints `ok`, `skip REASON` or `FAIL ...` lines.
one() {
  local f=$1 rel name std gstd ostd needs w nc=() st est
  rel=${f#"$ROOT"/tests/}; name=${rel//\//_}; w="$W/$name"; mkdir -p "$w"
  if [ -n "${EXCLUDED[$rel]:-}" ]; then echo "skip $rel: ${EXCLUDED[$rel]}"; return; fi
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  gstd=$(gccstd "$std"); ostd=$(origstd "$std")
  needs=$(head -2 "$f" | sed -n 's|.*needs-gcc: \([0-9]*\).*|\1|p')
  if [ -n "$needs" ] && [ "$gccmajor" -lt "$needs" ]; then echo "skip $rel: needs GCC $needs"; return; fi
  if head -2 "$f" | grep -q -- '--no-check'; then nc=(--no-check); fi
  local fe=("$BIN" --target=aarch64-linux --cc="$GCC" -w "${nc[@]}" -std="$std")
  if ! "$GCC" -O0 -std="$ostd" -w -o "$w/orig" "$f" -lm -latomic 2> "$w/err"; then
    echo "FAIL $rel: the cross compiler rejects the original: $(head -1 "$w/err")"; return
  fi
  st=$(runp "$w/orig" "$w/out.orig")
  if ! "${fe[@]}" --emit=c "$f" > "$w/e.c" 2> "$w/err"; then
    echo "FAIL $rel: --emit=c failed: $(head -1 "$w/err")"; return
  fi
  if ! "$GCC" -O0 -std="$gstd" -Werror=implicit-function-declaration -w -o "$w/emit" "$w/e.c" -lm -latomic 2> "$w/err"; then
    echo "FAIL $rel: the cross compiler rejects the --emit=c output: $(grep -m1 error "$w/err")"; return
  fi
  est=$(runp "$w/emit" "$w/out.emit")
  if [ "$est" != "$st" ] || ! cmp -s "$w/out.orig" "$w/out.emit"; then
    echo "FAIL $rel: the --emit=c round trip gives $est, the original $st$(cmp -s "$w/out.orig" "$w/out.emit" || echo ', and stdout differs')"
    diff "$w/out.orig" "$w/out.emit" | head -6 | sed 's/^/  /'; return
  fi
  if ! "${fe[@]}" --emit=decls "$f" > "$w/d.orig" 2> "$w/err" ||
     ! "${fe[@]}" --emit=decls "$w/e.c" > "$w/d.emit" 2>> "$w/err"; then
    echo "FAIL $rel: --emit=decls failed: $(head -1 "$w/err")"; return
  fi
  if ! diff "$w/d.orig" "$w/d.emit" > "$w/diff"; then
    echo "FAIL $rel: the --emit=c output elaborates to different declarations or data"
    head -8 "$w/diff" | sed 's/^/  /'; return
  fi
  echo "ok $rel ($st)"
}

# multi <dir>: the files of a multi-file program, linked.
multi() {
  local d=${1%/} rel name w st est ok=1 objs=() f b
  rel=${d#"$ROOT"/tests/}; name=${rel//\//_}; w="$W/$name"; mkdir -p "$w"
  if ! "$GCC" -O0 -std=gnu17 -w "$d"/*.c -o "$w/orig" 2> "$w/err"; then
    echo "FAIL $rel: the cross compiler rejects the original: $(head -1 "$w/err")"; return
  fi
  st=$(runp "$w/orig" "$w/out.orig")
  for f in "$d"/*.c; do
    b=$(basename "$f" .c)
    if ! "$BIN" --target=aarch64-linux --cc="$GCC" -w --emit=c "$f" > "$w/$b.e.c" 2> "$w/err"; then
      echo "FAIL $rel: --emit=c of $b.c failed: $(head -1 "$w/err")"; return
    fi
    objs+=("$w/$b.e.c")
  done
  if ! "$GCC" -O0 -std=gnu17 -Werror=implicit-function-declaration -w "${objs[@]}" -o "$w/emit" 2> "$w/err"; then
    echo "FAIL $rel: the --emit=c outputs do not compile and link: $(grep -m1 error "$w/err")"; return
  fi
  est=$(runp "$w/emit" "$w/out.emit")
  if [ "$est" != "$st" ] || ! cmp -s "$w/out.orig" "$w/out.emit"; then
    echo "FAIL $rel: the linked --emit=c outputs give $est, the original $st (or stdout differs)"; return
  fi
  echo "ok $rel ($st)"
}

export -f one multi runp gccstd origstd
export ROOT BIN GCC W gccmajor
items=()
for f in "$ROOT"/tests/interp/progs/*.c "$ROOT"/tests/emitc/progs/*.c; do items+=("one $f"); done
for d in "$ROOT"/tests/emitc/multi/*/ "$ROOT"/tests/integration/*/; do
  ls "$d"*.c > /dev/null 2>&1 && items+=("multi $d")
done
# The exclusions and the run command are not exported by `export -f`.
printf '%s\n' "${items[@]}" |
  xargs -P "$JOBS" -I{} bash -c "$(declare -p EXCLUDED RUN); {}" > "$W/results"
grep -v '^ok ' "$W/results" || true
oks=$(grep -c '^ok ' "$W/results"); skips=$(grep -c '^skip ' "$W/results"); fails=$(grep -c '^FAIL ' "$W/results")
echo "aarch64-linux --emit=c round trip: $oks programs agree, $skips skipped, $fails fail"
[ "$fails" = 0 ] && [ "$oks" -gt 0 ]
