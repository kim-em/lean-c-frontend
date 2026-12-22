#!/usr/bin/env bash
# Interpreter tests (PLAN.md, Semantics).
#  progs/*.c        defined programs: GCC -O0's stdout and exit status must be
#                   among the interpreter's permitted observations, and no
#                   observation may be ub or unsupported. Out-of-fuel runs are
#                   skipped, never passed or failed. Where valid C allows
#                   several results, progs/NAME.expect lists them (see
#                   compare.py), and a complete exploration must find exactly
#                   those. The program's --emit=c output, compiled by GCC,
#                   must behave as the original. Every program also passes
#                   the constant-folding property check (--emit=constfold-check).
#  ub/*.c           first line `/* expect-ub: REASON */`: every observation is
#                   `ub REASON`; with a second line `/* also-exit: N... */`,
#                   for a program undefined in some orders only, each is
#                   that or `exit N`, and a complete exploration finds each
#                   `exit N` (compare.py).
#  unsupported/*.c  first line `/* expect-unsupported: WHAT */`: every
#                   observation is `unsupported WHAT`.
#  floating/*.c     first line `/* expect-floating: forced */` or
#                   `/* expect-floating: free LINE:COL */`: the run's
#                   `floating:` line (docs/INTERP.md, Free floating results)
#                   is `floating: forced`, or `floating: free FILE:LINE:COL`
#                   for the program's file; and it runs to an exit (with
#                   `expect-exit: N` on one of its first two lines, to
#                   `exit N`).
#  constfold/*.c    --emit=constfold-check checks at least the number of
#                   expressions its `constfold-min:` line gives, with no
#                   mismatch.
#  fenvemit/*.c     programs in the scope of `#pragma STDC FENV_ACCESS ON`
#                   whose results GCC computes at translation time, rounding
#                   to nearest, even with -frounding-math (a conversion of a
#                   constant): the interpreter must find one complete
#                   observation, and the --emit=c output, compiled by GCC
#                   (without flags), must give it.
#  listorder/*.c   programs whose result depends on initialisation in
#                   initialiser-list order (C17 6.7.9p19), which GCC does
#                   not follow (it initialises in layout order): first line
#                   `/* expect-exit: N */`; the interpreter must find one
#                   complete observation, `exit N`, and the --emit=c output,
#                   compiled by GCC, must give it.
#  multi/NAME/      one program of several translation units, its files
#                   (`*.c`, in the order of their names) linked
#                   (`lean-cfront --run FILES`). With a file `expect-ub`,
#                   whose first line is a REASON: every observation is
#                   `ub REASON`. Otherwise defined: GCC -O0's stdout and
#                   exit status, of the units linked, must be among the
#                   interpreter's observations, as for progs, also with
#                   `--erase-enums` (which checks the linked program,
#                   Check.WellTyped); and each unit's --emit=c output, the
#                   outputs linked by GCC, must behave as the originals and
#                   be permitted by the interpreter, unless the directory
#                   has a file `emit-c-skip`, which says why not.
#  tests/emitc/progs/*.c, when that directory exists, are run like progs.
# Programs of the emit-c corpus that have undefined behaviour are listed in
# KNOWN_UB below with the reason; for them every observation must be that ub.
# Those the interpreter cannot run are listed in KNOWN_UNSUPPORTED, with what
# every observation must report.
# Programs are linked with libatomic, for atomic objects that are not
# lock-free, and libm (the <fenv.h> functions, before glibc 2.34).
# A program whose first two lines say `needs-gcc: N` is skipped with GCC
# older than N. `time-limit: S` on one of its first two lines: the
# interpreter must give its report within S seconds (default 120), a timing
# check. `gcc-flags: FLAGS` on one of its first two lines: GCC
# compiles the original with FLAGS (-frounding-math, for the programs in the
# scope of `#pragma STDC FENV_ACCESS ON`, which GCC ignores; their --emit=c
# output needs none).
# `--no-check` on one of the first two lines of a test: the frontend runs
# without the checker; `--minimal-math` there: with the minimal <math.h>.
# The dialect of a program is given on its first line: `lean-cfront: -std=STD`
# (default gnu17); C23 programs are skipped when the host GCC lacks the gnu2x
# features they need (GCC < 13), as in tests/emitc/run.sh.
set -uo pipefail
# GCC's programs run under runprog.py, which disables their core dumps (also
# those piped to a handler such as systemd-coredump, which would otherwise
# keep an aborting program alive past its timeout) and kills on timeout.
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
DIR="$ROOT/tests/interp"
CMP=(python3 -I "$DIR/compare.py")
RUNPROG=(python3 -I "$DIR/runprog.py")
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
fail=0
# runprog.py itself: the core-size limit, an abort, and the timeout.
bash "$DIR/runprog_test.sh" || fail=1
ppass=0; ptotal=0; skipped=0; c23skipped=0; oldskipped=0; upass=0; utotal=0; npass=0; ntotal=0; folded=0; epass=0; etotal=0; cpass=0; ctotal=0; fpass=0; ftotal=0; gpass=0; gtotal=0
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
# None at present; an entry reads [emitc/progs/NAME.c]=UB-KIND.
declare -A KNOWN_UB=()
# Programs of the emit-c corpus that the interpreter cannot run, with what it
# reports: for them every observation must be that unsupported outcome.
# Programs with asm statements execute assembly (PLAN.md, Statements).
# Programs that create threads call functions the libc model does not have
# (PLAN.md, Semantics: the interpreter runs a single thread); their expect
# files give the results a correct build gives, which GCC's must be.
# sys_socket_gnu.c calls the socket functions, which the libc model does not
# have either.
declare -A KNOWN_UNSUPPORTED=([emitc/progs/asm_x86.c]=asm [emitc/progs/vla_param_fenv_asm.c]=asm [emitc/progs/asm_file_order.c]=asm [emitc/progs/asm_file_order_float.c]=asm [emitc/progs/asm_x86_forms.c]=asm [emitc/progs/asm_keyword_names.c]=asm [emitc/progs/asm_regvars_x86.c]=asm [emitc/progs/stmt_expr_lvalue_asm.c]=asm
  [emitc/progs/threads_tls.c]=external-call [emitc/progs/threads_pthread.c]=external-call
  [emitc/progs/sys_socket_gnu.c]=external-call [emitc/progs/sys_socket_transparent.c]=external-call)
dialect() { local s; s=$(head -1 "$1" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); echo "${s:-gnu17}"; }
# The frontend's options a program asks for on its first two lines.
feflags() {
  if head -2 "$1" | grep -q -- '--no-check'; then echo --no-check; fi
  if head -2 "$1" | grep -q -- '--minimal-math'; then echo --minimal-math; fi
}
gccstd() { case $1 in c23|gnu23) echo gnu2x ;; *) echo gnu17 ;; esac; }
# The dialect GCC compiles the original in: its own (a strict C program may
# use identifiers the GNU dialects make keywords, such as `asm`).
origstd() { case $1 in c23) echo c2x ;; gnu23) echo gnu2x ;; *) echo "$1" ;; esac; }
# Why `lean-cfront --run` printed no report, from its stderr ($1): the
# checker rejecting the elaborated program is named as such.
noreport() {
  if grep -q '\[internal\.check\]' "$1"; then
    echo "the checker rejects the elaborated program (internal.check):"
  else
    echo "interpreter produced no report (exit $2):"
  fi
  head -5 "$1"
}

progs=("$DIR"/progs/*.c)
if [ -d "$ROOT/tests/emitc/progs" ]; then progs+=("$ROOT"/tests/emitc/progs/*.c); fi
for f in "${progs[@]}"; do
  [ -e "$f" ] || continue
  name=${f#"$ROOT"/tests/}
  std=$(dialect "$f"); gstd=$(gccstd "$std")
  if [ "$gstd" = gnu2x ] && [ "$gccmajor" -lt 13 ]; then c23skipped=$((c23skipped+1)); continue; fi
  # `needs-gcc: N` on the first two lines: GCC N or later computes what the
  # interpreter models (complex division, docs/INTERP.md).
  needs=$(head -2 "$f" | sed -n 's|.*needs-gcc: \([0-9]*\).*|\1|p')
  if [ -n "$needs" ] && [ "$gccmajor" -lt "$needs" ]; then oldskipped=$((oldskipped+1)); continue; fi
  ptotal=$((ptotal+1))
  gflags=$(head -2 "$f" | sed -n 's|.*gcc-flags: \([^*]*[^* ]\) *\*/.*|\1|p')
  # shellcheck disable=SC2086
  if ! "$GCC" -O0 -std="$(origstd "$std")" $gflags -w -o "$TMP/prog" "$f" -lm -latomic 2> "$TMP/gccerr"; then
    echo "FAIL $name: gcc rejects it:"; head -5 "$TMP/gccerr"; fail=1; continue
  fi
  status=$("${RUNPROG[@]}" "$TMP/prog" "$TMP/gcc.out")
  tl=$(head -2 "$f" | sed -n 's|.*time-limit: \([0-9]*\).*|\1|p')
  timeout "${tl:-120}" "$BIN" $(feflags "$f") -std="$std" -w --run "$f" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
  if ! head -c 5 "$TMP/run.out" | grep -q '^run: '; then
    # No report: an elaboration error, a checker failure, a crash or the timeout.
    echo "FAIL $name: $(noreport "$TMP/run.err" $rc)"; fail=1; continue
  fi
  expect=(); [ -e "${f%.c}.expect" ] && expect=("${f%.c}.expect")
  if [ -n "${KNOWN_UB[$name]:-}" ]; then
    detail=$("${CMP[@]}" ub "$TMP/run.out" "${KNOWN_UB[$name]}"); r=$?
  elif [ -n "${KNOWN_UNSUPPORTED[$name]:-}" ]; then
    detail=$("${CMP[@]}" unsupported "$TMP/run.out" "${KNOWN_UNSUPPORTED[$name]}"); r=$?
    # The results a correct build gives, for the programs the interpreter
    # cannot run (the thread programs, for the core's tests): GCC's must be
    # one of them.
    if [ $r = 0 ] && [ ${#expect[@]} = 1 ]; then
      detail=$("${CMP[@]}" expect "${expect[0]}" "$TMP/gcc.out" "$status"); r=$?
    fi
  else
    detail=$("${CMP[@]}" prog "$TMP/run.out" "$TMP/gcc.out" "$status" "${expect[@]}"); r=$?
  fi
  case $r in
    0) ppass=$((ppass+1)) ;;
    2) skipped=$((skipped+1)); echo "SKIP $name: $detail" ;;
    *) echo "FAIL $name: $detail"; fail=1 ;;
  esac
  # The round trip: --emit=c compiled by gcc must agree with the original
  # and be permitted by the interpreter (programs of tests/emitc/progs are
  # round-tripped by tests/emitc/run.sh).
  if [ "${name#emitc/}" = "$name" ] && [ -z "${KNOWN_UB[$name]:-}" ]; then
    etotal=$((etotal+1))
    if ! "$BIN" $(feflags "$f") -std="$std" -w --emit=c "$f" > "$TMP/e.c" 2> "$TMP/e.err"; then
      echo "FAIL $name: --emit=c failed:"; head -5 "$TMP/e.err"; fail=1
    elif ! "$GCC" -O0 -std="$gstd" -w -o "$TMP/eprog" "$TMP/e.c" -lm -latomic 2> "$TMP/gccerr"; then
      echo "FAIL $name: gcc rejects the --emit=c output:"; head -5 "$TMP/gccerr"; fail=1
    else
      estatus=$("${RUNPROG[@]}" "$TMP/eprog" "$TMP/e.out")
      if [ "$estatus" != "$status" ] || ! cmp -s "$TMP/gcc.out" "$TMP/e.out"; then
        echo "FAIL $name: the --emit=c round trip gives $estatus, the original $status (or stdout differs)"; fail=1
      elif [ $r -ne 2 ] && ! detail=$("${CMP[@]}" prog "$TMP/run.out" "$TMP/e.out" "$estatus" "${expect[@]}"); then
        echo "FAIL $name: round trip: $detail"; fail=1
      else
        epass=$((epass+1))
      fi
    fi
  fi
  cf=$(timeout 120 "$BIN" $(feflags "$f") -std="$std" -w --emit=constfold-check "$f" 2>&1); r=$?
  n=$(echo "$cf" | sed -n 's/^constfold: \([0-9]*\) checked, \([0-9]*\) mismatches$/\1/p' | head -1)
  if [ $r -ne 0 ] || [ -z "$n" ]; then
    echo "FAIL $name: constant folding check:"; echo "$cf" | head -5; fail=1
  else
    folded=$((folded+n))
  fi
done

for f in "$DIR"/ub/*.c; do
  [ -e "$f" ] || continue
  utotal=$((utotal+1))
  reason=$(head -1 "$f" | sed -n 's|.*expect-ub: \([a-z0-9-]*\).*|\1|p')
  also=$(sed -n '2s|.*also-exit: \([0-9 ]*\).*|\1|p' "$f")
  timeout 120 "$BIN" $(feflags "$f") -std="$(dialect "$f")" -w --run "$f" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
  if ! head -c 5 "$TMP/run.out" | grep -q '^run: '; then
    echo "FAIL ub/$(basename "$f"): $(noreport "$TMP/run.err" $rc)"; fail=1; continue
  fi
  # shellcheck disable=SC2086 # $also is a list of statuses
  if detail=$("${CMP[@]}" ub "$TMP/run.out" "$reason" $also); then upass=$((upass+1))
  else echo "FAIL ub/$(basename "$f"): $detail"; head -3 "$TMP/run.err"; fail=1; fi
done

mpass=0; mtotal=0
for d in "$DIR"/multi/*/; do
  [ -d "$d" ] || continue
  n=multi/$(basename "$d")
  mtotal=$((mtotal+1))
  files=("$d"*.c)
  if [ -e "$d/expect-ub" ]; then
    reason=$(head -1 "$d/expect-ub")
    timeout 120 "$BIN" -w --run "${files[@]}" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
    if ! head -c 5 "$TMP/run.out" | grep -q '^run: '; then
      echo "FAIL $n: $(noreport "$TMP/run.err" $rc)"; fail=1; continue
    fi
    if detail=$("${CMP[@]}" ub "$TMP/run.out" "$reason"); then mpass=$((mpass+1))
    else echo "FAIL $n: $detail"; head -3 "$TMP/run.err"; fail=1; fi
    continue
  fi
  if ! "$GCC" -O0 -std=gnu17 -w -o "$TMP/prog" "${files[@]}" -lm -latomic 2> "$TMP/gccerr"; then
    echo "FAIL $n: gcc rejects it:"; head -5 "$TMP/gccerr"; fail=1; continue
  fi
  status=$("${RUNPROG[@]}" "$TMP/prog" "$TMP/gcc.out")
  ok=1
  for mode in plain erase; do
    flags=(); [ $mode = erase ] && flags=(--erase-enums)
    timeout 120 "$BIN" -w --run "${flags[@]}" "${files[@]}" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
    if ! head -c 5 "$TMP/run.out" | grep -q '^run: '; then
      echo "FAIL $n ($mode): $(noreport "$TMP/run.err" $rc)"; ok=0; break
    fi
    if ! detail=$("${CMP[@]}" prog "$TMP/run.out" "$TMP/gcc.out" "$status"); then
      echo "FAIL $n ($mode): $detail"; ok=0; break
    fi
  done
  [ $ok = 1 ] || { fail=1; continue; }
  if [ -e "$d/emit-c-skip" ]; then mpass=$((mpass+1)); continue; fi
  # The --emit=c outputs of the units, linked.
  outs=()
  for f in "${files[@]}"; do
    b=$(basename "$f" .c)
    if ! "$BIN" -w --emit=c "$f" > "$TMP/$b.e.c" 2> "$TMP/e.err"; then
      echo "FAIL $n: --emit=c of $b.c failed:"; head -5 "$TMP/e.err"; ok=0; break
    fi
    outs+=("$TMP/$b.e.c")
  done
  [ $ok = 1 ] || { fail=1; continue; }
  if ! "$GCC" -O0 -std=gnu17 -w -o "$TMP/eprog" "${outs[@]}" -lm -latomic 2> "$TMP/gccerr"; then
    echo "FAIL $n: gcc rejects the --emit=c outputs:"; head -5 "$TMP/gccerr"; fail=1; continue
  fi
  estatus=$("${RUNPROG[@]}" "$TMP/eprog" "$TMP/e.out")
  if [ "$estatus" != "$status" ] || ! cmp -s "$TMP/gcc.out" "$TMP/e.out"; then
    echo "FAIL $n: the linked --emit=c outputs give $estatus, the originals $status (or stdout differs)"; fail=1; continue
  fi
  timeout 120 "$BIN" -w --run "${outs[@]}" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
  if ! head -c 5 "$TMP/run.out" | grep -q '^run: '; then
    echo "FAIL $n (outputs): $(noreport "$TMP/run.err" $rc)"; fail=1; continue
  fi
  if detail=$("${CMP[@]}" prog "$TMP/run.out" "$TMP/e.out" "$estatus"); then mpass=$((mpass+1))
  else echo "FAIL $n (outputs): $detail"; fail=1; fi
done

for f in "$DIR"/unsupported/*.c; do
  [ -e "$f" ] || continue
  ntotal=$((ntotal+1))
  what=$(head -1 "$f" | sed -n 's|.*expect-unsupported: \([a-z0-9-]*\).*|\1|p')
  timeout 120 "$BIN" $(feflags "$f") -std="$(dialect "$f")" -w --run "$f" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
  if ! head -c 5 "$TMP/run.out" | grep -q '^run: '; then
    echo "FAIL unsupported/$(basename "$f"): $(noreport "$TMP/run.err" $rc)"; fail=1; continue
  fi
  if detail=$("${CMP[@]}" unsupported "$TMP/run.out" "$what"); then npass=$((npass+1))
  else echo "FAIL unsupported/$(basename "$f"): $detail"; head -3 "$TMP/run.err"; fail=1; fi
done

for f in "$DIR"/fenvemit/*.c "$DIR"/listorder/*.c; do
  [ -e "$f" ] || continue
  gtotal=$((gtotal+1))
  n=$(basename "$(dirname "$f")")/$(basename "$f")
  timeout 120 "$BIN" -std="$(dialect "$f")" -w --run "$f" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
  if ! sed -n 1p "$TMP/run.out" | grep -q '^run: 1 observation from 1 run (complete)$'; then
    echo "FAIL $n: not one complete observation: $(noreport "$TMP/run.err" $rc)"; head -3 "$TMP/run.out"; fail=1; continue
  fi
  want=$(head -1 "$f" | sed -n 's|.*expect-exit: \([0-9]*\) .*|\1|p')
  if [ -n "$want" ] && ! grep -q "^observation 1: exit $want\$" "$TMP/run.out"; then
    echo "FAIL $n: expected exit $want:"; head -4 "$TMP/run.out"; fail=1; continue
  fi
  if ! "$BIN" -std="$(dialect "$f")" -w --emit=c "$f" > "$TMP/e.c" 2> "$TMP/e.err"; then
    echo "FAIL $n: --emit=c failed:"; head -5 "$TMP/e.err"; fail=1; continue
  fi
  if ! "$GCC" -O0 -std="$(gccstd "$(dialect "$f")")" -w -o "$TMP/eprog" "$TMP/e.c" -lm 2> "$TMP/gccerr"; then
    echo "FAIL $n: gcc rejects the --emit=c output:"; head -5 "$TMP/gccerr"; fail=1; continue
  fi
  estatus=$("${RUNPROG[@]}" "$TMP/eprog" "$TMP/e.out")
  if detail=$("${CMP[@]}" prog "$TMP/run.out" "$TMP/e.out" "$estatus"); then gpass=$((gpass+1))
  else echo "FAIL $n: the --emit=c output, compiled by gcc, is not the interpreter's: $detail"; fail=1; fi
done

# Constant-folding fixtures: first or second line `constfold-min: N S`, at
# least N expressions checked of which S are folding sites, no mismatch.
for f in "$DIR"/floating/*.c; do
  [ -e "$f" ] || continue
  ftotal=$((ftotal+1))
  want=$(head -1 "$f" | sed -n 's|.*expect-floating: \([a-z]*\( [0-9]*:[0-9]*\)\{0,1\}\) .*|\1|p')
  case $want in free\ *) want="free $f:${want#free }";; esac
  timeout 120 "$BIN" -std="$(dialect "$f")" -w --run "$f" > "$TMP/run.out" 2> "$TMP/run.err"; rc=$?
  wexit=$(head -2 "$f" | sed -n 's|.*expect-exit: \([0-9]*\).*|\1|p')
  got=$(sed -n '2s/^floating: //p' "$TMP/run.out")
  if [ -n "$want" ] && [ "$got" = "$want" ] && sed -n 3p "$TMP/run.out" | grep -q "^observation 1: exit " &&
      { [ -z "$wexit" ] || sed -n 3p "$TMP/run.out" | grep -qx "observation 1: exit $wexit"; }; then
    fpass=$((fpass+1))
  else
    echo "FAIL floating/$(basename "$f"): want 'floating: $want'${wexit:+ and exit $wexit}, got 'floating: $got' ($(sed -n 3p "$TMP/run.out"))"
    head -3 "$TMP/run.err"; fail=1
  fi
done

for f in "$DIR"/constfold/*.c; do
  [ -e "$f" ] || continue
  ctotal=$((ctotal+1))
  read -r want wsites < <(head -2 "$f" | sed -n 's|.*constfold-min: \([0-9]*\) \([0-9]*\).*|\1 \2|p')
  cf=$(timeout 120 "$BIN" -std="$(dialect "$f")" -w --emit=constfold-check "$f" 2>&1); r=$?
  n=$(echo "$cf" | sed -n 's/^constfold: \([0-9]*\) checked, 0 mismatches$/\1/p')
  ns=$(echo "$cf" | sed -n 's/^constfold: \([0-9]*\) of them where.*/\1/p')
  if [ $r -eq 0 ] && [ -n "$n" ] && [ -n "$ns" ] && [ "$n" -ge "$want" ] && [ "$ns" -ge "$wsites" ]; then
    cpass=$((cpass+1)); folded=$((folded+n))
  else
    echo "FAIL constfold/$(basename "$f"): expected at least $want checked ($wsites at folding sites) and no mismatch:"; echo "$cf" | head -5; fail=1
  fi
done

if [ "$folded" -eq 0 ]; then
  echo "FAIL constant folding: no integer constant expressions were checked"; fail=1
fi
c23note=""; [ "$c23skipped" -gt 0 ] && c23note=", $c23skipped C23 programs skipped (gcc $gccmajor < 13)"
[ "$oldskipped" -gt 0 ] && c23note="$c23note, $oldskipped programs skipped (gcc $gccmajor too old: needs-gcc)"
echo "interpreter: $ppass/$ptotal programs agree with gcc ($skipped skipped, out of fuel$c23note), $epass/$etotal --emit=c round trips agree, $upass/$utotal ub tests, $mpass/$mtotal multi-unit programs, $npass/$ntotal unsupported tests, $fpass/$ftotal floating tests, $gpass/$gtotal FENV_ACCESS and list-order --emit=c tests, $cpass/$ctotal constant-folding fixtures, constfold: $folded checked"
exit $fail
