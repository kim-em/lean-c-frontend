#!/usr/bin/env bash
# The --emit=c round trip (PLAN.md, Testing 2, 3, 4 and 6).
#
# For every program in progs/*.c (complete programs that print to stdout
# and return an exit code):
#  (a) the original, compiled with gcc -O0, is run: stdout and exit code;
#  (b) `lean-cfront --emit=c` of it must compile with gcc (no errors, and
#      -Werror=implicit-function-declaration, and without GCC's warning that
#      an inline definition refers to internal linkage, C11 6.7.4p3), and
#      the result must print
#      the same and exit with the same code; the external symbols the
#      original and the output define (nm -g) must agree;
#  (c) the --emit=c output must elaborate again without any diagnostic;
#  (d) the original and the elaborated output must have the same
#      declarations, composite and enum tables and static data, under the
#      normalisation of docs/AST.md (`--emit=decls`, which does not use the
#      --emit=c printer);
#  (e) the layout cross-check (tests/layout/crosscheck.py: sizes, offsets
#      and bit-field bit probes) passes on the original and on the output,
#      against GCC, and the static data cross-check
#      (tests/staticdata/crosscheck.py: per symbol, extent, defined bytes and
#      relocations) on both. With (d), GCC lays out the output's composites
#      and data as the frontend does the original's;
#  (d) also compares the function bodies, normalised (locals, initialisation
#      steps and casts; docs/AST.md, *Idempotence*);
#  (f) printing is idempotent: --emit=c of the output is the output (a
#      fixed point after one iteration);
#  (g) the output is the same with the external preprocessor
#      (--cpp=external) as with the built-in one, for the original and for
#      the output (re-elaborated), so (c) to (f) hold for both.
# The elaborator's ok tests (tests/elab/ok/*.c) and the interpreter's
# programs (tests/interp/progs/*.c) go through (b) (compiled with -c), (c),
# (d), (e), (f) and (g).
#
# Every frontend invocation preprocesses with $GCC (--cc), the compiler the
# programs are compiled with, for the target CFRONTEND_TARGET (default
# x86_64-linux; $GCC must be a compiler for it), and CFRONTEND_RUN is the
# command that runs its programs (empty on the host; qemu-aarch64 for
# aarch64-linux, tests/aarch64/run.sh). A program that only builds for one
# target says so on its first line: `emitc-target: TARGET`. The dialect of a test is given on its first
# line: `lean-cfront: -std=STD` (default gnu17); C23 tests are skipped when
# $GCC lacks gnu2x features they need (GCC < 13), and a test that says
# `emitc-needs-gcc: N` on one of its first two lines is skipped with GCC
# older than N. A program that says `emitc-cflags: FLAGS` on one of its
# first two lines is compiled with FLAGS too, the original and the output
# (`-fsanitize=bounds -fsanitize-trap=bounds`, which needs no run-time
# library, so that an access the output's bounds do not allow traps).
#
# With file arguments, only those files are checked (programs under
# progs/, objects otherwise), and the self-tests are not run. With
# `--multi`, only the cross-translation-unit programs are checked.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
NM="${NM:-nm}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
RUN="${CFRONTEND_RUN:-}"
DIR="$ROOT/tests/emitc"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0; skipped=0
# The dialect GCC compiles the output in (PLAN.md: gnu17, or gnu2x for C23
# input), and the one it compiles the original in (its own).
gccstd() { case $1 in c23|gnu23) echo gnu2x ;; *) echo gnu17 ;; esac; }
origstd() { case $1 in c23) echo c2x ;; gnu23) echo gnu2x ;; *) echo "$1" ;; esac; }
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
report() { echo "FAIL $1: $2"; [ -n "${3:-}" ] && head -20 "$3" | sed 's/^/  /'; fail=1; }
# The frontend, preprocessing with $GCC (also for the cross-checks), with
# the current test's options (`fx`).
fx=()
fe() { "$BIN" --target="$TARGET" --cc="$GCC" "${fx[@]}" "$@"; }
# The cross-checks require a frontend run without diagnostics; the warnings
# a program provokes on purpose are checked above.
printf '#!/usr/bin/env bash\nexec "%s" --target="%s" --cc="%s" -w "$@"\n' "$BIN" "$TARGET" "$GCC" > "$WORK/fe"
printf '#!/usr/bin/env bash\nexec "%s" --target="%s" --cc="%s" -w --no-check "$@"\n' "$BIN" "$TARGET" "$GCC" > "$WORK/fe-nc"
chmod +x "$WORK/fe" "$WORK/fe-nc"

# runx <program> <stdout file>: runs a program and prints its exit code
# (128 + N when signal N ended it). It has a deadline, after which it is
# killed with what it started (a thread program that loses an atomic update
# waits forever). Under the emulator ($RUN), it runs through
# tests/aarch64/runguest.py: the guest's stdout is unbuffered, so what it
# prints before an abort is kept, and a fatal signal is reported without a
# core dump. The status is 1, and the reason printed, when the program did
# not run to an end: it ran past the deadline, or the emulator did not
# start it. That is a failure of the test, never an observation.
if [ -n "$RUN" ]; then
  PRELOAD="$WORK/guest_preload.so"
  if ! "$GCC" -shared -fPIC -O1 -o "$PRELOAD" "$ROOT/tests/aarch64/guest_preload.c" 2> "$WORK/err"; then
    echo "FAIL the guest preload library does not build:"; head -5 "$WORK/err"; exit 1
  fi
fi
runx() {
  if [ -n "$RUN" ]; then
    local r
    r=$(CFRONTEND_RUN="$RUN" python3 -I "$ROOT/tests/aarch64/runguest.py" "$PRELOAD" "$1" "$2") || { echo "$r"; return 1; }
    case $r in
      "exit "*) echo "${r#exit }" ;;
      "signal "*) echo $((128 + ${r#signal })) ;;
      *) echo "$r"; return 1 ;;
    esac
  else
    timeout -k 10 120 "$1" > "$2"; local c=$?
    if [ $c = 124 ] || [ $c = 137 ]; then echo "timeout"; return 1; fi
    echo "$c"
  fi
}

# The external symbols an object defines, and their kinds.
symbols() {  # symbols <object> <out>
  local raw
  raw=$("$NM" -g --defined-only "$1") || return 1
  printf '%s\n' "$raw" | awk 'NF { print $(NF-1), $NF }' > "$2"
}

# The fixtures that the external preprocessor's text makes the frontend
# reject by design, as GCC 14 rejects its own preprocessed output, where
# the built-in preprocessor's tokens tell more (tests/cpp/agree.sh,
# ELAB_BY_DESIGN, gives the reasons): (g) checks that --cpp=external still
# rejects the original, with exit status 1 and exactly the diagnostics
# given (FILE|DIAGNOSTIC|..., each a line of its standard error, after
# the fixture's directory), and compares only the output's (#654).
EXTERNAL_BY_DESIGN=(
  "tests/elab/ok/escape-to-system-header.c|escape-to-system-header.h:6:15: error: the escape sequence '\\e' requires a GNU dialect or '__extension__' [lex.bad-escape]"
)
# external_by_design <file>: the file (by identity, however it is spelt)
# is in EXTERNAL_BY_DESIGN; sets ebd_diags, its diagnostics, one a line.
external_by_design() {
  local e ebd_file
  for e in "${EXTERNAL_BY_DESIGN[@]}"; do
    ebd_file=${e%%|*}
    if [ "$1" -ef "$ROOT/$ebd_file" ]; then ebd_diags=$(printf '%s\n' "${e#*|}" | tr '|' '\n'); return 0; fi
  done
  return 1
}

check() {  # check <file> <program|object>
  local f=$1 kind=$2 name std gstd ostd
  name=$(basename "$f" .c)
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  gstd=$(gccstd "$std"); ostd=$(origstd "$std")
  # `--no-check` on the first line: the frontend runs without the checker;
  # `--minimal-math` there: with the minimal <math.h> (its --emit=c output,
  # which has no #include, needs nothing).
  local xfe="$WORK/fe"; fx=()
  if head -1 "$f" | grep -q -- '--no-check'; then fx=(--no-check); xfe="$WORK/fe-nc"; fi
  if head -1 "$f" | grep -q -- '--minimal-math'; then fx+=(--minimal-math); fi
  if [ "$gstd" = gnu2x ] && [ "$gccmajor" -lt 13 ]; then skipped=$((skipped+1)); return; fi
  # `emitc-needs-gcc: N` on the first two lines: an older GCC lacks a
  # builtin it uses (`__builtin_dynamic_object_size` is GCC 12's).
  local needs
  needs=$(head -2 "$f" | sed -n 's|.*emitc-needs-gcc: \([0-9]*\).*|\1|p')
  if [ -n "$needs" ] && [ "$gccmajor" -lt "$needs" ]; then skipped=$((skipped+1)); return; fi
  local only
  only=$(head -1 "$f" | sed -n 's/.*emitc-target: *\([a-z0-9_-]*\).*/\1/p')
  if [ -n "$only" ] && [ "$only" != "$TARGET" ]; then skipped=$((skipped+1)); return; fi
  local w="$WORK/$name"
  mkdir -p "$w"
  # (b) emit and compile; the interpreter's programs provoke warnings on
  # purpose (kind `interp`: an object otherwise)
  local wflag=()
  if [ "$kind" = interp ]; then wflag=(-w); kind=object; fi
  if ! fe "${wflag[@]}" -std="$std" --emit=c "$f" > "$w/e1.c" 2> "$w/err"; then
    report "$name" "--emit=c failed" "$w/err"; return
  fi
  # A program may allow warnings it provokes on purpose, by id, in a
  # comment `emitc-allow: ID ...` on its first line.
  local allow
  allow=$(head -1 "$f" | sed -n 's/.*emitc-allow: *\([^*]*\).*/\1/p')
  for id in $allow; do
    grep -v "warning: .*\[$id\]\$" "$w/err" > "$w/err.f" || true
    mv "$w/err.f" "$w/err"
  done
  if [ -s "$w/err" ]; then report "$name" "--emit=c of the original printed diagnostics" "$w/err"; return; fi
  # Every object generated for an initialiser is used: each name declared
  # (`__lcf_init_N[`) also appears otherwise.
  local unused
  unused=$(comm -23 <(grep -o '\b__lcf_init[_0-9]*\[' "$w/e1.c" | tr -d '[' | sort -u) \
                    <(grep -o '\b__lcf_init[_0-9]*[^_0-9[]' "$w/e1.c" | sed 's/.$//' | sort -u))
  if [ -n "$unused" ]; then report "$name" "generated objects are not used: $unused"; return; fi
  local cflags=()
  read -r -a cflags <<< "$(head -2 "$f" | sed -n 's|.*emitc-cflags: *\([^*]*\).*|\1|p')"
  if [ "$kind" = program ]; then
    # (a) the original
    if ! "$GCC" -O0 -std="$ostd" -w "${cflags[@]}" "$f" -o "$w/orig" 2> "$w/err"; then
      report "$name" "GCC rejects the original" "$w/err"; return
    fi
    local code_orig code_emit
    if ! code_orig=$(runx "$w/orig" "$w/out.orig"); then
      report "$name" "the original did not run to an end: $code_orig"; return
    fi
    # An expect file (NAME.expect, tests/interp/compare.py) lists the results
    # a correct build gives: the original's is one of them.
    if [ -e "${f%.c}.expect" ]; then
      local how="exit $code_orig"; [ "$code_orig" -gt 128 ] && how="signal $((code_orig - 128))"
      if ! python3 -I "$ROOT/tests/interp/compare.py" expect "${f%.c}.expect" "$w/out.orig" "$how" > "$w/err"; then
        report "$name" "the original's result is not in its expect file" "$w/err"; return
      fi
    fi
    if ! "$GCC" -O0 -std="$gstd" -Werror=implicit-function-declaration "${cflags[@]}" "$w/e1.c" -o "$w/emitted" 2> "$w/err"; then
      report "$name" "GCC rejects the --emit=c output" "$w/err"; return
    fi
    if grep -q 'in inline function .* which is not static' "$w/err"; then
      report "$name" "the --emit=c output refers to internal linkage from an inline definition" "$w/err"; return
    fi
    if ! code_emit=$(runx "$w/emitted" "$w/out.emit"); then
      report "$name" "the --emit=c output did not run to an end: $code_emit"; return
    fi
    if [ $code_orig -ne $code_emit ]; then
      report "$name" "exit code $code_emit, expected $code_orig"; return
    fi
    if ! diff -u "$w/out.orig" "$w/out.emit" > "$w/diff"; then
      report "$name" "output differs" "$w/diff"; return
    fi
  else
    if ! "$GCC" -std="$gstd" -Werror=implicit-function-declaration -c "$w/e1.c" -o "$w/e1.o" 2> "$w/err"; then
      report "$name" "GCC rejects the --emit=c output" "$w/err"; return
    fi
    if grep -q 'in inline function .* which is not static' "$w/err"; then
      report "$name" "the --emit=c output refers to internal linkage from an inline definition" "$w/err"; return
    fi
  fi
  # The external symbols defined, and their kinds, must agree.
  if ! "$GCC" -O0 -std="$ostd" -w -c "$f" -o "$w/orig.o" 2> "$w/err"; then
    report "$name" "GCC cannot compile the original to an object" "$w/err"; return
  fi
  if ! "$GCC" -O0 -std="$gstd" -w -c "$w/e1.c" -o "$w/e1.o" 2> "$w/err"; then
    report "$name" "GCC cannot compile the --emit=c output to an object" "$w/err"; return
  fi
  if ! symbols "$w/orig.o" "$w/sym.orig" 2> "$w/err" || ! symbols "$w/e1.o" "$w/sym.emit" 2>> "$w/err"; then
    report "$name" "the symbol inventory failed ($NM)" "$w/err"; return
  fi
  if ! diff -u "$w/sym.orig" "$w/sym.emit" > "$w/diff"; then
    report "$name" "the defined external symbols differ" "$w/diff"; return
  fi
  # (c) the output elaborates again without diagnostics
  if ! fe -std="$std" --emit=c "$w/e1.c" > "$w/e2.c" 2> "$w/err" || [ -s "$w/err" ]; then
    report "$name" "the --emit=c output does not elaborate cleanly" "$w/err"; return
  fi
  # (d) the same declarations, tables and data, normalised
  if ! fe -std="$std" --emit=decls "$f" > "$w/decls.orig" 2> "$w/err" ||
     ! fe -std="$std" --emit=decls "$w/e1.c" > "$w/decls.emit" 2>> "$w/err"; then
    report "$name" "--emit=decls failed" "$w/err"; return
  fi
  if ! diff -u "$w/decls.orig" "$w/decls.emit" > "$w/diff"; then
    report "$name" "the --emit=c output elaborates to different declarations or data (or bodies)" "$w/diff"; return
  fi
  # (e) the layout and static data cross-checks, on the original and the output
  local g
  for g in "$f" "$w/e1.c"; do
    # The headers' macros that name members of anonymous members (glibc's
    # `#define sa_handler __sigaction_handler.sa_handler`) break the
    # generated check's member paths in the original; the output has no
    # macros, and (d) relates the two.
    if ! { [ "$g" = "$f" ] && [[ $name == headers_* ]]; } &&
       ! GCC="$GCC" python3 "$ROOT/tests/layout/crosscheck.py" "$xfe" "$GCC" "$std" "$g" > "$w/err" 2>&1; then
      report "$name" "the layout cross-check fails on $(basename "$g")" "$w/err"; return
    fi
    if ! GCC="$GCC" CFRONTEND_CORPUS=1 python3 "$ROOT/tests/staticdata/crosscheck.py" "$xfe" "$std" "$g" > "$w/err" 2>&1; then
      report "$name" "the static data cross-check fails on $(basename "$g")" "$w/err"; return
    fi
  done
  # (f) idempotence: the output is a fixed point
  if ! diff -u "$w/e1.c" "$w/e2.c" > "$w/diff"; then
    report "$name" "--emit=c is not idempotent (the output of the output differs)" "$w/diff"; return
  fi
  # (g) the external preprocessor gives the same output; but for a fixture
  # it rejects by design (`external_by_design`), which it must still
  # reject, its output only.
  if external_by_design "$f"; then
    fe --cpp=external -std="$std" -w --emit=c "$f" > "$w/x1.c" 2> "$w/err"; local xc=$?
    if [ $xc != 1 ] || [ "$(sed "s|^$(dirname "$f")/||" "$w/err")" != "$ebd_diags" ]; then
      report "$name" "--emit=c with --cpp=external does not reject it as EXTERNAL_BY_DESIGN says (exit $xc)" "$w/err"; return
    fi
  elif ! fe --cpp=external -std="$std" -w --emit=c "$f" > "$w/x1.c" 2> "$w/err"; then
    report "$name" "--emit=c with --cpp=external failed" "$w/err"; return
  elif ! diff -u "$w/e1.c" "$w/x1.c" > "$w/diff"; then
    report "$name" "--emit=c differs with --cpp=external" "$w/diff"; return
  fi
  if ! fe --cpp=external -std="$std" --emit=c "$w/e1.c" > "$w/x2.c" 2> "$w/err" || [ -s "$w/err" ]; then
    report "$name" "--emit=c of the output with --cpp=external failed" "$w/err"; return
  fi
  if ! diff -u "$w/e2.c" "$w/x2.c" > "$w/diff"; then
    report "$name" "--emit=c of the output differs with --cpp=external" "$w/diff"; return
  fi
  pass=$((pass+1))
}

summary() { echo "$pass --emit=c round trips passed (each a fixed point, with both preprocessors; $skipped skipped)"; }

only_multi=0
if [ "${1:-}" = --multi ]; then only_multi=1; shift; fi
if [ $# -gt 0 ]; then
  for f in "$@"; do
    case "$f" in "$DIR"/progs/*|tests/emitc/progs/*) check "$f" program ;; */interp/progs/*) check "$f" interp ;; *) check "$f" object ;; esac
  done
  summary; exit $fail
fi

if [ $only_multi = 0 ]; then
for f in "$DIR"/progs/*.c; do check "$f" program; done
for f in "$ROOT"/tests/elab/ok/*.c; do check "$f" object; done
# The interpreter's programs (some undefined on purpose: tests/interp/run.sh
# runs them), as objects.
for f in "$ROOT"/tests/interp/progs/*.c; do check "$f" interp; done
# Every standard header that elaborates (see tests/headers/run.sh), as one
# translation unit, in gnu17 and gnu23.
for std in gnu17 gnu23; do
  f="$WORK/headers_$std.c"
  printf '/* lean-cfront: -std=%s */\n' "$std" > "$f"
  for h in assert.h ctype.h errno.h fenv.h float.h inttypes.h iso646.h limits.h locale.h \
      math.h setjmp.h signal.h stdalign.h stdarg.h stdbool.h stddef.h stdint.h stdio.h \
      stdlib.h stdnoreturn.h string.h threads.h time.h uchar.h wchar.h wctype.h; do
    printf '#include <%s>\n' "$h" | env -u CPATH "$GCC" -std="$(gccstd $std)" -E -x c - -o /dev/null 2>/dev/null &&
      printf '#include <%s>\n' "$h" >> "$f"
  done
  check "$f" object
done
summary
fi

# Cross-translation-unit programs (PLAN.md, Testing 5): each directory of
# multi/ is one program, its files (with the headers beside them) linked
# together. For each file, --emit=c must succeed without diagnostics and be
# a fixed point (with both preprocessors, from the original and from the
# output), the output must elaborate to the same declarations, data and
# normalised bodies (--emit=decls), define the same external symbols, and
# pass the layout and static data cross-checks, as the original must. The originals linked, the --emit=c outputs linked, and the
# interpreter running the linked units (`lean-cfront --run FILES`, of the
# originals and of the outputs) must print the same and exit with the same
# code. A directory whose program the interpreter cannot run has a file
# `interp-unsupported`: its first line is an extended regular expression
# the interpreter's outcome must match after `observation 1: unsupported `
# (the kind, location and message), the rest the reason.
# interp_agrees <report> <stdout> <code>: the interpreter found exactly one
# observation, the exit with <code> and the output <stdout>.
interp_agrees() {
  local n
  n=$(wc -c < "$2")
  [ "$(sed -n 3p "$1")" = "observation 1: exit $3" ] && [ "$(sed -n 4p "$1")" = "stdout $n" ] &&
    head -1 "$1" | grep -q '^run: 1 observation ' && sed -n 2p "$1" | grep -q '^floating: ' &&
    cmp -s <(tail -n +5 "$1" | head -c "$n") "$2"
}
multi_pass=0
for d in "$DIR"/multi/*/; do
  name="multi-$(basename "$d")"; w="$WORK/$name"; mkdir -p "$w"
  if ! "$GCC" -O0 -std=gnu17 -w -pthread "$d"*.c -o "$w/orig" 2> "$w/err"; then
    report "$name" "GCC rejects the original" "$w/err"; continue
  fi
  if ! co=$(runx "$w/orig" "$w/out.orig"); then
    report "$name" "the original did not run to an end: $co"; continue
  fi
  ok=1; objs=()
  for f in "$d"*.c; do
    b=$(basename "$f" .c); fx=()
    if ! fe -w --emit=c "$f" > "$w/$b.e.c" 2> "$w/err" || [ -s "$w/err" ]; then
      report "$name" "--emit=c of $b.c failed or printed diagnostics" "$w/err"; ok=0; break
    fi
    if ! fe --emit=c "$w/$b.e.c" > "$w/$b.e2.c" 2> "$w/err" || [ -s "$w/err" ] ||
       ! diff -u "$w/$b.e.c" "$w/$b.e2.c" > "$w/diff"; then
      report "$name" "--emit=c of $b.c is not a fixed point" "$w/diff"; ok=0; break
    fi
    if ! fe --cpp=external -w --emit=c "$f" > "$w/$b.x1.c" 2> "$w/err" ||
       ! fe --cpp=external --emit=c "$w/$b.e.c" > "$w/$b.x2.c" 2>> "$w/err" || [ -s "$w/err" ] ||
       ! diff -u "$w/$b.e.c" "$w/$b.x1.c" > "$w/diff" || ! diff -u "$w/$b.e.c" "$w/$b.x2.c" >> "$w/diff"; then
      report "$name" "--emit=c of $b.c (or of its output) differs with --cpp=external" "$w/diff"; ok=0; break
    fi
    for g in "$f" "$w/$b.e.c"; do
      if ! GCC="$GCC" python3 "$ROOT/tests/layout/crosscheck.py" "$WORK/fe" "$GCC" gnu17 "$g" > "$w/err" 2>&1; then
        report "$name" "the layout cross-check fails on $(basename "$g")" "$w/err"; ok=0; break
      fi
      if ! GCC="$GCC" CFRONTEND_CORPUS=1 python3 "$ROOT/tests/staticdata/crosscheck.py" "$WORK/fe" gnu17 "$g" > "$w/err" 2>&1; then
        report "$name" "the static data cross-check fails on $(basename "$g")" "$w/err"; ok=0; break
      fi
    done
    [ $ok = 1 ] || break
    if ! fe -w --emit=decls "$f" > "$w/$b.d0" 2> "$w/err" || ! fe --emit=decls "$w/$b.e.c" > "$w/$b.d1" 2>> "$w/err"; then
      report "$name" "--emit=decls of $b.c failed" "$w/err"; ok=0; break
    fi
    if ! diff -u "$w/$b.d0" "$w/$b.d1" > "$w/diff"; then
      report "$name" "the --emit=c output of $b.c elaborates to different declarations, data or bodies" "$w/diff"; ok=0; break
    fi
    if ! "$GCC" -O0 -std=gnu17 -w -c "$f" -o "$w/$b.o" 2> "$w/err" ||
       ! "$GCC" -O0 -std=gnu17 -w -c "$w/$b.e.c" -o "$w/$b.e.o" 2>> "$w/err" ||
       ! symbols "$w/$b.o" "$w/$b.sym0" 2>> "$w/err" || ! symbols "$w/$b.e.o" "$w/$b.sym1" 2>> "$w/err"; then
      report "$name" "the symbol inventory of $b.c failed" "$w/err"; ok=0; break
    fi
    if ! diff -u "$w/$b.sym0" "$w/$b.sym1" > "$w/diff"; then
      report "$name" "the defined external symbols of $b.c differ" "$w/diff"; ok=0; break
    fi
    objs+=("$w/$b.e.c")
  done
  [ $ok = 1 ] || continue
  if ! "$GCC" -O0 -std=gnu17 -pthread "${objs[@]}" -o "$w/emitted" 2> "$w/err"; then
    report "$name" "the --emit=c outputs do not compile and link" "$w/err"; continue
  fi
  if ! ce=$(runx "$w/emitted" "$w/out.emit"); then
    report "$name" "the linked --emit=c outputs did not run to an end: $ce"; continue
  fi
  if [ $co -ne $ce ] || ! diff -u "$w/out.orig" "$w/out.emit" > "$w/diff"; then
    report "$name" "the linked outputs behave differently (exit $ce, expected $co)" "$w/diff"; continue
  fi
  for which in originals outputs; do
    if [ $which = originals ]; then files=("$d"*.c); else files=("${objs[@]}"); fi
    "$BIN" --target="$TARGET" --cc="$GCC" -w --run "${files[@]}" > "$w/run.$which" 2> "$w/err"
    if [ -f "$d/interp-unsupported" ]; then
      if ! sed -n 3p "$w/run.$which" | grep -Eq "^observation 1: unsupported $(head -1 "$d/interp-unsupported")"; then
        report "$name" "the interpreter was expected to report the unsupported outcome '$(head -1 "$d/interp-unsupported")' on the $which" "$w/run.$which"; ok=0
      fi
    elif ! interp_agrees "$w/run.$which" "$w/out.orig" "$co"; then
      cat "$w/err" >> "$w/run.$which"
      report "$name" "the interpreter disagrees with GCC on the linked $which (expected exit $co)" "$w/run.$which"; ok=0
    fi
  done
  [ $ok = 1 ] || continue
  multi_pass=$((multi_pass+1))
  echo "ok $name"
done
echo "$multi_pass cross-translation-unit programs passed"
[ $only_multi = 1 ] && exit $fail

# Self-tests: the harness must reject a printer that changes what running
# the programs cannot observe, and must not pass when a check cannot run.
selftest() {  # selftest <description> <expected failure> <env...> -- <file>
  local desc=$1 expect=$2; shift 2
  local envs=()
  while [ "$1" != -- ]; do envs+=("$1"); shift; done
  shift
  if env "${envs[@]}" bash "$0" "$@" > "$WORK/self.out" 2>&1; then
    echo "FAIL self-test: $desc was not detected"; fail=1
  elif ! grep -q "^FAIL .*: $expect" "$WORK/self.out"; then
    echo "FAIL self-test: $desc failed otherwise than with '$expect':"; head -5 "$WORK/self.out"; fail=1
  else
    echo "ok self-test: $desc detected"
  fi
}
mutant() {  # mutant <name> <sed script>: --emit=c with its output edited
  printf '#!/usr/bin/env bash\nif [[ " $* " == *" --emit=c "* ]]; then "%s" "$@" | sed %q; exit ${PIPESTATUS[0]}; fi\nexec "%s" "$@"\n' \
    "$BIN" "$2" "$BIN" > "$WORK/$1"
  chmod +x "$WORK/$1"
  echo "$WORK/$1"
}
P="$DIR/progs"
selftest "a printer that drops an unused static object" "the --emit=c output elaborates to different declarations or data" \
  LEAN_CFRONT="$(mutant drop '/unused_table/d')" -- "$P/unobserved.c"
selftest "a printer that changes an unobserved initialiser" "the --emit=c output elaborates to different declarations or data" \
  LEAN_CFRONT="$(mutant init 's/^int unobserved = 42;/int unobserved = 43;/')" -- "$P/unobserved.c"
selftest "a printer that moves a bit-field (sizes, alignments and outputs unchanged)" "the --emit=c output elaborates to different declarations or data" \
  LEAN_CFRONT="$(mutant bit 's/^\(  unsigned int b : 1\) __attribute__((aligned(1)));/\1;/')" -- "$P/unobserved.c"
selftest "a printer that changes the bytes of static data" "the --emit=c output elaborates to different declarations or data" \
  LEAN_CFRONT="$(mutant data 's/\[2\] = 3 }/[2] = 4 }/')" -- "$P/unobserved.c"
selftest "a printer that changes the body of a function nothing calls" "the --emit=c output elaborates to different declarations or data" \
  LEAN_CFRONT="$(mutant body 's/^  return y - 1;/  return y - 2;/')" -- "$P/unobserved.c"
selftest "a printer that shortens a string initialiser's copy" "the --emit=c output elaborates to different declarations or data" \
  LEAN_CFRONT="$(mutant mutant-copy 's/__lcf_init), 4UL);/__lcf_init), 2UL);/')" -- "$P/unobserved.c"
selftest "a printer that drops a side effect of a variably modified local's bound" "the --emit=c output elaborates to different declarations or data" \
  LEAN_CFRONT="$(mutant mutant-bound 's/^\(  __vla_bound_[0-9]*\) = ((++hits), n);/\1 = n;/')" -- "$P/unobserved.c"
selftest "a printer that adds __lcf_kw_ to an asm template's text" "the --emit=c output elaborates to different declarations or data" \
  LEAN_CFRONT="$(mutant mutant-asm 's|/\* helper %0 \*/|/* __lcf_kw_helper %0 */|')" -- "$P/unobserved.c"
selftest "a failing nm" "the symbol inventory failed" NM=false -- "$P/unobserved.c"
selftest "a missing nm" "the symbol inventory failed" NM="$WORK/no-such-nm" -- "$P/unobserved.c"
# The frontend preprocesses with $GCC: a $GCC that records its -E runs.
printf '#!/usr/bin/env bash\nfor a in "$@"; do [ "$a" = -E ] && touch "%s/gcc-preprocessed"; done\nexec "%s" "$@"\n' \
  "$WORK" "$(command -v "$GCC")" > "$WORK/gcc-spy"
chmod +x "$WORK/gcc-spy"
rm -f "$WORK/gcc-preprocessed"
GCC="$WORK/gcc-spy" bash "$0" "$P/unobserved.c" > "$WORK/self.out" 2>&1
if [ -e "$WORK/gcc-preprocessed" ] && grep -q '^1 --emit=c round trips passed' "$WORK/self.out"; then
  echo "ok self-test: the frontend preprocesses with \$GCC"
else
  echo "FAIL self-test: the frontend does not preprocess with \$GCC"; cat "$WORK/self.out"; fail=1
fi
exit $fail
