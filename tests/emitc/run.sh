#!/usr/bin/env bash
# The --emit=c round trip (PLAN.md, Testing 2 and 6).
#
# For every program in progs/*.c (complete programs that print to stdout
# and return an exit code):
#  (a) the original, compiled with gcc -O0, is run: stdout and exit code;
#  (b) `lean-cfront --emit=c` of it must compile with gcc (no errors, and
#      -Werror=implicit-function-declaration), and the result must print
#      the same and exit with the same code; the external symbols the
#      original and the output define (nm -g) must agree;
#  (c) the --emit=c output must elaborate again without any diagnostic;
#  (d) printing is idempotent from the second iteration on: --emit=c of
#      the second output equals the second output.
# The elaborator's ok tests (tests/elab/ok/*.c) go through (b) (compiled
# with -c, since they are not programs), (c) and (d).
#
# The dialect of a test is given on its first line: `lean-cfront: -std=STD`
# (default gnu17); C23 tests are skipped when the host GCC lacks gnu2x
# features they need (GCC < 13).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
DIR="$ROOT/tests/emitc"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0; same=0; skipped=0
gccstd() { case $1 in c23|gnu23) echo gnu2x ;; *) echo gnu17 ;; esac; }
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
report() { echo "FAIL $1: $2"; [ -n "${3:-}" ] && head -20 "$3" | sed 's/^/  /'; fail=1; }

check() {  # check <file> <program|object>
  local f=$1 kind=$2 name std gstd
  name=$(basename "$f" .c)
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  gstd=$(gccstd "$std")
  if [ "$gstd" = gnu2x ] && [ "$gccmajor" -lt 13 ]; then skipped=$((skipped+1)); return; fi
  local w="$WORK/$name"
  mkdir -p "$w"
  # (b) emit and compile
  if ! "$BIN" -std="$std" --emit=c "$f" > "$w/e1.c" 2> "$w/err"; then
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
  if [ "$kind" = program ]; then
    # (a) the original
    if ! "$GCC" -O0 -std="$gstd" -w "$f" -o "$w/orig" 2> "$w/err"; then
      report "$name" "GCC rejects the original" "$w/err"; return
    fi
    "$w/orig" > "$w/out.orig"; local code_orig=$?
    if ! "$GCC" -O0 -std="$gstd" -Werror=implicit-function-declaration "$w/e1.c" -o "$w/emitted" 2> "$w/err"; then
      report "$name" "GCC rejects the --emit=c output" "$w/err"; return
    fi
    "$w/emitted" > "$w/out.emit"; local code_emit=$?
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
  fi
  # The external symbols defined, and their kinds, must agree.
  if "$GCC" -O0 -std="$gstd" -w -c "$f" -o "$w/orig.o" 2>/dev/null &&
     "$GCC" -O0 -std="$gstd" -w -c "$w/e1.c" -o "$w/e1.o" 2>/dev/null; then
    nm -g --defined-only "$w/orig.o" | awk '{print $2, $3}' > "$w/sym.orig"
    nm -g --defined-only "$w/e1.o" | awk '{print $2, $3}' > "$w/sym.emit"
    if ! diff -u "$w/sym.orig" "$w/sym.emit" > "$w/diff"; then
      report "$name" "the defined external symbols differ" "$w/diff"; return
    fi
  fi
  # (c) the output elaborates again without diagnostics
  if ! "$BIN" -std="$std" --emit=c "$w/e1.c" > "$w/e2.c" 2> "$w/err" || [ -s "$w/err" ]; then
    report "$name" "the --emit=c output does not elaborate cleanly" "$w/err"; return
  fi
  # (d) idempotence from the second iteration on
  if ! "$BIN" -std="$std" --emit=c "$w/e2.c" > "$w/e3.c" 2> "$w/err" || [ -s "$w/err" ]; then
    report "$name" "the second --emit=c output does not elaborate cleanly" "$w/err"; return
  fi
  if ! diff -u "$w/e2.c" "$w/e3.c" > "$w/diff"; then
    report "$name" "--emit=c is not idempotent" "$w/diff"; return
  fi
  if cmp -s "$w/e1.c" "$w/e2.c"; then same=$((same+1)); fi
  pass=$((pass+1))
}

# With arguments, only the given files (programs under progs/, objects
# otherwise).
if [ $# -gt 0 ]; then
  for f in "$@"; do
    case "$f" in */progs/*) check "$f" program ;; *) check "$f" object ;; esac
  done
  echo "$pass --emit=c round trips passed ($same already a fixed point after one iteration, $skipped skipped)"
  exit $fail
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
echo "$pass --emit=c round trips passed ($same already a fixed point after one iteration, $skipped skipped)"
exit $fail
