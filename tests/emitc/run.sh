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
#  (f) printing is idempotent from the second iteration on: --emit=c of
#      the second output equals the second output.
# The elaborator's ok tests (tests/elab/ok/*.c) go through (b) (compiled
# with -c, since they are not programs), (c), (d), (e) and (f).
#
# Every frontend invocation preprocesses with $GCC (--cc), the compiler the
# programs are compiled with. The dialect of a test is given on its first
# line: `lean-cfront: -std=STD` (default gnu17); C23 tests are skipped when
# $GCC lacks gnu2x features they need (GCC < 13).
#
# With file arguments, only those files are checked (programs under
# progs/, objects otherwise), and the self-tests are not run.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
NM="${NM:-nm}"
DIR="$ROOT/tests/emitc"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0; same=0; skipped=0
# The dialect GCC compiles the output in (PLAN.md: gnu17, or gnu2x for C23
# input), and the one it compiles the original in (its own).
gccstd() { case $1 in c23|gnu23) echo gnu2x ;; *) echo gnu17 ;; esac; }
origstd() { case $1 in c23) echo c2x ;; gnu23) echo gnu2x ;; *) echo "$1" ;; esac; }
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
report() { echo "FAIL $1: $2"; [ -n "${3:-}" ] && head -20 "$3" | sed 's/^/  /'; fail=1; }
# The frontend, preprocessing with $GCC (also for the cross-checks), with
# the current test's options (`fx`).
fx=()
fe() { "$BIN" --cc="$GCC" "${fx[@]}" "$@"; }
# The cross-checks require a frontend run without diagnostics; the warnings
# a program provokes on purpose are checked above.
printf '#!/usr/bin/env bash\nexec "%s" --cc="%s" -w "$@"\n' "$BIN" "$GCC" > "$WORK/fe"
printf '#!/usr/bin/env bash\nexec "%s" --cc="%s" -w --no-check "$@"\n' "$BIN" "$GCC" > "$WORK/fe-nc"
chmod +x "$WORK/fe" "$WORK/fe-nc"

# The external symbols an object defines, and their kinds.
symbols() {  # symbols <object> <out>
  local raw
  raw=$("$NM" -g --defined-only "$1") || return 1
  printf '%s\n' "$raw" | awk 'NF { print $(NF-1), $NF }' > "$2"
}

check() {  # check <file> <program|object>
  local f=$1 kind=$2 name std gstd ostd
  name=$(basename "$f" .c)
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  gstd=$(gccstd "$std"); ostd=$(origstd "$std")
  # `--no-check` on the first line: the frontend runs without the checker.
  local xfe="$WORK/fe"; fx=()
  if head -1 "$f" | grep -q -- '--no-check'; then fx=(--no-check); xfe="$WORK/fe-nc"; fi
  if [ "$gstd" = gnu2x ] && [ "$gccmajor" -lt 13 ]; then skipped=$((skipped+1)); return; fi
  local w="$WORK/$name"
  mkdir -p "$w"
  # (b) emit and compile
  if ! fe -std="$std" --emit=c "$f" > "$w/e1.c" 2> "$w/err"; then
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
  if [ "$kind" = program ]; then
    # (a) the original
    if ! "$GCC" -O0 -std="$ostd" -w "$f" -o "$w/orig" 2> "$w/err"; then
      report "$name" "GCC rejects the original" "$w/err"; return
    fi
    # A deadline, killing what does not stop (a thread program that loses an
    # atomic update waits forever).
    timeout -k 10 120 "$w/orig" > "$w/out.orig"; local code_orig=$?
    if ! "$GCC" -O0 -std="$gstd" -Werror=implicit-function-declaration "$w/e1.c" -o "$w/emitted" 2> "$w/err"; then
      report "$name" "GCC rejects the --emit=c output" "$w/err"; return
    fi
    if grep -q 'in inline function .* which is not static' "$w/err"; then
      report "$name" "the --emit=c output refers to internal linkage from an inline definition" "$w/err"; return
    fi
    timeout -k 10 120 "$w/emitted" > "$w/out.emit"; local code_emit=$?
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
    report "$name" "the --emit=c output elaborates to different declarations or data" "$w/diff"; return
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
  # (f) idempotence from the second iteration on
  if ! fe -std="$std" --emit=c "$w/e2.c" > "$w/e3.c" 2> "$w/err" || [ -s "$w/err" ]; then
    report "$name" "the second --emit=c output does not elaborate cleanly" "$w/err"; return
  fi
  if ! diff -u "$w/e2.c" "$w/e3.c" > "$w/diff"; then
    report "$name" "--emit=c is not idempotent" "$w/diff"; return
  fi
  if cmp -s "$w/e1.c" "$w/e2.c"; then same=$((same+1)); fi
  pass=$((pass+1))
}

summary() { echo "$pass --emit=c round trips passed ($same already a fixed point after one iteration, $skipped skipped)"; }

if [ $# -gt 0 ]; then
  for f in "$@"; do
    case "$f" in */progs/*) check "$f" program ;; *) check "$f" object ;; esac
  done
  summary; exit $fail
fi

for f in "$DIR"/progs/*.c; do check "$f" program; done
for f in "$ROOT"/tests/elab/ok/*.c; do check "$f" object; done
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

# Cross-translation-unit programs (PLAN.md, Testing 5): each directory of
# multi/ is one program, its files linked together. The originals, linked,
# and the --emit=c outputs of every file, linked, must print the same and
# exit with the same code.
for d in "$DIR"/multi/*/; do
  name="multi-$(basename "$d")"; w="$WORK/$name"; mkdir -p "$w"
  if ! "$GCC" -O0 -std=gnu17 -w "$d"*.c -o "$w/orig" 2> "$w/err"; then
    report "$name" "GCC rejects the original" "$w/err"; continue
  fi
  ok=1; objs=()
  for f in "$d"*.c; do
    b=$(basename "$f" .c)
    if ! "$BIN" --cc="$GCC" --emit=c "$f" > "$w/$b.e.c" 2> "$w/err" || [ -s "$w/err" ]; then
      report "$name" "--emit=c of $b.c failed" "$w/err"; ok=0; break
    fi
    objs+=("$w/$b.e.c")
  done
  [ $ok = 1 ] || continue
  if ! "$GCC" -O0 -std=gnu17 "${objs[@]}" -o "$w/emitted" 2> "$w/err"; then
    report "$name" "the --emit=c outputs do not compile and link" "$w/err"; continue
  fi
  "$w/orig" > "$w/out.orig"; co=$?
  "$w/emitted" > "$w/out.emit"; ce=$?
  if [ $co -ne $ce ] || ! diff -u "$w/out.orig" "$w/out.emit" > "$w/diff"; then
    report "$name" "the linked outputs behave differently (exit $ce, expected $co)" "$w/diff"; continue
  fi
  echo "ok $name"
done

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
