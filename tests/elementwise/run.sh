#!/usr/bin/env bash
# Clang's elementwise builtins on float and double (`--elementwise-builtins`,
# docs/AST.md, *Builtins*; issue #195).
#
# For every program in progs/*.c, NAME.out is what it prints by IEEE
# 754-2019 (results, signed zeros, quiet and signalling NaNs, and the
# exceptions raised where FENV_ACCESS is on), and it exits 0; or, when the
# program's result depends on an unspecified order, NAME.expect lists the
# results valid C allows (tests/interp/compare.py), and NAME.out is not
# used. A compiled program "gives the expected result" when it prints
# NAME.out (or one of NAME.expect's results) and exits 0.
#  (a) the Clang of the pinned Lean toolchain (`lean --print-prefix`, the
#      reference for the original source) compiles it at -O0, with the
#      frontend's answers to the feature queries (its
#      __lean_cfront_features.h, with the option's setting), and gives the
#      expected result, or prints NAME.clang where Clang departs from IEEE
#      (docs/INTERP.md, *Clang's elementwise builtins*); a program that
#      elaborates without the option (as lean.h does, with its fallbacks)
#      is also compiled with the answers of the option off, and gives the
#      expected result;
#  (b) the interpreter, with the option and either preprocessor, gives the
#      expected result as its only observation (all of NAME.expect's);
#  (c) without the option, the program does not elaborate (or, for a
#      program that tests __has_builtin as lean.h does, gives the same and
#      its --emit=c output defines no helper);
#  (d) --emit=c is the same with both preprocessors; GCC compiles it at
#      -O0 and at -O2 (-Werror=implicit-function-declaration, without the
#      warning that an inline definition refers to internal linkage), each
#      gives the expected result (the exceptions of operations in the scope
#      of FENV_ACCESS ON included, also for calls whose result is
#      discarded), and neither the object nor the program defines a
#      helper's symbol (nm must list them); the interpreter on the output
#      gives the expected result too, flags included;
#  (e) the output elaborates again without a diagnostic with the option on
#      and off and either preprocessor, prints the same (a fixed point),
#      and has the original's normal form (--emit=decls, docs/AST.md,
#      *Idempotence*, with the fenvAccess flags); the JSON encoding
#      round-trips;
#  (f) the layout and static data cross-checks (tests/layout/crosscheck.py,
#      tests/staticdata/crosscheck.py) pass on the original, against the
#      pinned Clang, and on the output, against GCC.
# Also, __has_builtin of each builtin is 1 with the option and 0 without,
# with both preprocessors, whatever the user's -D and -U of the feature
# header's control macro.
#
# CFRONTEND_TARGET (default x86_64-linux) is the target, $GCC a compiler
# for it, and CFRONTEND_RUN the command that runs its programs (empty on
# the host; tests/aarch64/run.sh runs this for aarch64-linux). The parts
# that use the pinned Clang or the toolchain's lean.h, both the host's, are
# native only: on another target they are skipped, and say so. On the
# native target, a missing Clang or `lean` is a skip (logged), and a
# failure in CI (CI=true).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
NM="${NM:-nm}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
RUN="${CFRONTEND_RUN:-}"
DIR="$ROOT/tests/elementwise"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0; skipped=0
report() { echo "FAIL $1: $2"; [ -n "${3:-}" ] && head -20 "$3" | sed 's/^/  /'; fail=1; }
skip() {
  if [ "${CI:-}" = true ]; then echo "FAIL: $1"; exit 1; fi
  echo "SKIP $1"; skipped=$((skipped+1))
  if [ -n "${CFRONTEND_SKIP_LOG:-}" ]; then echo "$1" >> "$CFRONTEND_SKIP_LOG"; fi
}
fe() { "$BIN" --target="$TARGET" --cc="$GCC" "$@"; }

native=1
[ "$TARGET" = x86_64-linux ] || native=0
LEANP=""; CLANG=""
if [ $native = 1 ]; then
  if command -v lean > /dev/null; then LEANP=$(cd "$ROOT" && lean --print-prefix 2> /dev/null) || LEANP=""; fi
  CLANG="${CLANG:-${LEANP:+$LEANP/bin/clang}}"
  if [ -z "$CLANG" ] || ! [ -x "$CLANG" ]; then
    skip "the Clang of the pinned Lean toolchain is not installed"; CLANG=""
  fi
else
  echo "native only, skipped on $TARGET: the pinned Clang's reference runs and cross-checks, and the lean.h program"
fi

# runx <program> <stdout file>: runs a program and prints its exit code, as
# tests/emitc/run.sh does (under the emulator through runguest.py).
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

# The frontend's features header and system directories (its own headers
# first, then the compiler's and the C library's), which the Clang
# reference uses instead of its own, so that it sees the frontend's
# headers and answers.
FEAT=$(fe --print-cpp-command x.c | tr ' ' '\n' | grep '__lean_cfront_features\.h$' | head -1)
if [ -z "$FEAT" ] || ! [ -f "$FEAT" ]; then echo "FAIL: no features header in --print-cpp-command"; exit 1; fi
mapfile -t ISYS < <(fe --print-cpp-command x.c | tr ' ' '\n' | grep -A1 -x -- -isystem | grep -v -x -- -isystem | grep -v -x -- --)
[ ${#ISYS[@]} -gt 0 ] || { echo "FAIL: no system directories in --print-cpp-command"; exit 1; }
CINC=(-nostdinc); for d in "${ISYS[@]}"; do CINC+=(-isystem "$d"); done

# __has_builtin, with each preprocessor: `#error` when it is 1. The user's
# -D or -U of the header's control macro changes nothing.
for b in minimum maximum minimumnum maximumnum; do
  printf '#if __has_builtin(__builtin_elementwise_%s)\n#error on\n#endif\nint x;\n' "$b" > "$WORK/q.c"
  for cpp in internal external; do
    if ! fe --cpp=$cpp "$WORK/q.c" > /dev/null 2> "$WORK/err" ||
       ! fe --cpp=$cpp -D__lean_cfront_elementwise_builtins "$WORK/q.c" > /dev/null 2> "$WORK/err"; then
      report "has_builtin $b ($cpp)" "__has_builtin is not 0 without the option" "$WORK/err"
    elif fe --cpp=$cpp --elementwise-builtins "$WORK/q.c" > /dev/null 2> "$WORK/err" ||
         ! grep -q '#error on' "$WORK/err" ||
         fe --cpp=$cpp --elementwise-builtins -U__lean_cfront_elementwise_builtins "$WORK/q.c" > /dev/null 2> "$WORK/err" ||
         ! grep -q '#error on' "$WORK/err"; then
      report "has_builtin $b ($cpp)" "__has_builtin is not 1 with the option" "$WORK/err"
    else pass=$((pass+1)); fi
  done
done

# Wrappers for the cross-checks: the frontend (with the option and the
# current program's flags) and the pinned Clang with the frontend's answers.
mkwrap() {  # mkwrap <file> <command...>
  local file=$1; shift
  { echo '#!/usr/bin/env bash'; printf 'exec'; printf ' %q' "$@"; echo ' "$@"'; } > "$file"; chmod +x "$file"
}

check() {
  local f=$1 name w inc=() on=(--elementwise-builtins)
  name=$(basename "$f" .c); w="$WORK/$name"; mkdir -p "$w"
  local out="$DIR/progs/$name.out" expect="$DIR/progs/$name.expect"
  [ -e "$expect" ] || expect=""
  if grep -q '<lean/lean.h>' "$f"; then
    if [ $native = 0 ]; then return; fi
    if [ -z "$LEANP" ]; then skip "$name (lean is not installed)"; return; fi
    inc=(-I "$LEANP/include")
  fi
  local winc=(); [ ${#inc[@]} -gt 0 ] && winc=(-w "${inc[@]}")
  # Clang compiles with the frontend's system directories, but for lean.h,
  # whose atomics Clang does not accept from GCC's <stdatomic.h>: there it
  # uses its own headers (then the C library's), and the cross-checks of
  # the original against Clang, which would see Clang's types, are skipped.
  local cinc=("${CINC[@]}")
  [ ${#inc[@]} -gt 0 ] && cinc=(-isystem "$LEANP/include/clang" -isystem /usr/include)
  # gives <stdout> <code> [<file>]: the result is the expected one (or the
  # file's contents).
  gives() {
    [ "$2" = 0 ] || return 1
    if [ -n "${3:-}" ]; then cmp -s "$3" "$1"
    elif [ -n "$expect" ]; then python3 -I "$ROOT/tests/interp/compare.py" expect "$expect" "$1" "exit 0" > /dev/null
    else cmp -s "$out" "$1"; fi
  }
  # (a) the reference
  if [ -n "$CLANG" ]; then
    local cexp=""; [ -e "$DIR/progs/$name.clang" ] && cexp="$DIR/progs/$name.clang"
    local modes=(on); [ ${#inc[@]} -gt 0 ] && modes=(on off)
    for m in "${modes[@]}"; do
      local d=(); [ $m = on ] && d=(-D__lean_cfront_elementwise_builtins)
      if ! "$CLANG" -O0 -std=gnu17 -w "${cinc[@]}" \
           "${d[@]}" -include "$FEAT" "${inc[@]}" "$f" -o "$w/clang" -lm 2> "$w/err"; then
        report "$name" "Clang rejects the program (option $m)" "$w/err"; return
      fi
      local c; c=$(runx "$w/clang" "$w/out.clang") || { report "$name" "Clang's program did not run to an end: $c"; return; }
      if ! gives "$w/out.clang" "$c" "$cexp"; then
        diff -u "${cexp:-${expect:-$out}}" "$w/out.clang" > "$w/diff"
        report "$name" "Clang's output (option $m) is not the expected one" "$w/diff"; return
      fi
    done
  fi
  # Runs the interpreter (`$@`, the file last) and compares its observations
  # with the expected ones: exactly NAME.out, or all of NAME.expect's (with
  # `--subset` first, some of them: the interpreter does not interleave a
  # call's arguments with the evaluation of its caller's other operands,
  # which the helper's call in the --emit=c output has).
  interp() {
    local what=$1; shift
    local subset=0; [ "$1" = --subset ] && { subset=1; shift; }
    fe --run "$@" > "$w/run" 2> "$w/err"
    if [ -n "$expect" ]; then
      python3 -I - "$expect" > "$w/first" <<'EOF'
import ast, sys
lines = open(sys.argv[1]).read().split("\n")
sys.stdout.write(ast.literal_eval(lines[1]))
EOF
      if [ $subset = 1 ]; then
        python3 -I - "$w/run" "$expect" > "$w/cmp" <<'EOF'
import ast, re, sys
data = open(sys.argv[1], "rb").read()
lines = open(sys.argv[2]).read().split("\n")
allowed = {(lines[i], ast.literal_eval(lines[i + 1]).encode()) for i in range(0, len(lines) - 1, 2)}
obs = []
for m in re.finditer(rb"observation \d+: ([^\n]*)\nstdout (\d+)\n", data):
    n = int(m.group(2))
    obs.append((m.group(1).decode(), data[m.end():m.end() + n]))
bad = [o for o in obs if o not in allowed]
if not obs or bad:
    print("observations not allowed:", bad or "none")
    sys.exit(1)
EOF
      else
        python3 -I "$ROOT/tests/interp/compare.py" prog "$w/run" "$w/first" "exit 0" "$expect" > "$w/cmp"
      fi
    else
      python3 -I "$ROOT/tests/interp/compare.py" prog "$w/run" "$out" "exit 0" > "$w/cmp" &&
        [ "$(grep -c '^observation ' "$w/run")" = 1 ] || { cat "$w/run" >> "$w/cmp"; false; }
    fi || { report "$name" "the interpreter ($what) does not give the expected result" "$w/cmp"; return 1; }
  }
  # (b) the interpreter
  for cpp in internal external; do
    interp "$cpp preprocessor" --cpp=$cpp "${on[@]}" "${winc[@]}" "$f" || return
  done
  # (c) without the option
  if [ ${#inc[@]} -gt 0 ]; then
    interp "without the option" "${winc[@]}" "$f" || return
    if ! fe "${winc[@]}" --emit=c "$f" > "$w/off.c" 2> "$w/err"; then
      report "$name" "without the option, --emit=c failed" "$w/err"; return
    fi
    if grep -q '__lean_cfront_elementwise' "$w/off.c"; then
      report "$name" "without the option, the --emit=c output defines a helper"; return
    fi
  elif fe -w "$f" > /dev/null 2>&1; then
    report "$name" "the program elaborates without the option"; return
  fi
  # (d) --emit=c, compiled by GCC
  if ! fe "${on[@]}" "${winc[@]}" --emit=c "$f" > "$w/e1.c" 2> "$w/err"; then
    report "$name" "--emit=c failed" "$w/err"; return
  fi
  if [ ${#inc[@]} -eq 0 ] && [ -s "$w/err" ]; then report "$name" "--emit=c printed diagnostics" "$w/err"; return; fi
  if ! fe --cpp=external "${on[@]}" "${winc[@]}" --emit=c "$f" > "$w/e1x.c" 2> "$w/err" ||
     ! cmp -s "$w/e1.c" "$w/e1x.c"; then
    report "$name" "--emit=c differs with the external preprocessor"; return
  fi
  if grep -Eq '__builtin_elementwise_[a-z]+ *\(' "$w/e1.c"; then
    report "$name" "the --emit=c output uses Clang's builtins"; return
  fi
  for o in -O0 -O2; do
    if ! "$GCC" $o -std=gnu17 -Werror=implicit-function-declaration "$w/e1.c" -o "$w/emitted" -lm 2> "$w/err"; then
      report "$name" "GCC rejects the --emit=c output ($o)" "$w/err"; return
    fi
    if grep -q 'in inline function .* which is not static' "$w/err"; then
      report "$name" "the --emit=c output refers to internal linkage from an inline definition" "$w/err"; return
    fi
    local c; c=$(runx "$w/emitted" "$w/out.emit") || { report "$name" "the --emit=c output did not run to an end ($o): $c"; return; }
    if ! gives "$w/out.emit" "$c"; then
      diff -u "${expect:-$out}" "$w/out.emit" > "$w/diff"
      report "$name" "the compiled --emit=c output ($o) does not give the expected result" "$w/diff"; return
    fi
    if [ $o = -O0 ]; then cp "$w/emitted" "$w/emitted0"; fi
  done
  if ! "$GCC" -O0 -std=gnu17 -c "$w/e1.c" -o "$w/e1.o" 2> "$w/err"; then
    report "$name" "GCC cannot compile the --emit=c output to an object" "$w/err"; return
  fi
  if ! "$NM" "$w/e1.o" "$w/emitted0" > "$w/syms" 2> "$w/err" || ! grep -q ' main$' "$w/syms"; then
    report "$name" "nm cannot list the symbols of the compiled --emit=c output" "$w/err"; return
  fi
  if grep -q '__lean_cfront_elementwise' "$w/syms"; then
    report "$name" "the compiled --emit=c output has a helper's symbol"; return
  fi
  interp "on the --emit=c output" --subset "$w/e1.c" || return
  # (e) the output, elaborated again
  if ! fe "${on[@]}" "${winc[@]}" --emit=decls "$f" > "$w/d0" 2> "$w/err" || ! [ -s "$w/d0" ]; then
    report "$name" "--emit=decls of the original failed" "$w/err"; return
  fi
  for o in on off; do
    local oo=(); [ $o = on ] && oo=("${on[@]}")
    for cpp in internal external; do
      if ! fe --cpp=$cpp "${oo[@]}" --emit=c "$w/e1.c" > "$w/e2.c" 2> "$w/err" || [ -s "$w/err" ]; then
        report "$name" "the output does not elaborate cleanly (option $o, $cpp preprocessor)" "$w/err"; return
      fi
      if ! diff -u "$w/e1.c" "$w/e2.c" > "$w/diff"; then
        report "$name" "printing is not a fixed point (option $o, $cpp preprocessor)" "$w/diff"; return
      fi
      if ! fe --cpp=$cpp "${oo[@]}" --emit=decls "$w/e1.c" > "$w/d1" 2> "$w/err" || ! [ -s "$w/d1" ]; then
        report "$name" "--emit=decls of the output failed (option $o, $cpp preprocessor)" "$w/err"; return
      fi
      if ! diff -u "$w/d0" "$w/d1" > "$w/diff"; then
        report "$name" "the normal forms differ (option $o, $cpp preprocessor)" "$w/diff"; return
      fi
    done
  done
  if ! fe "${on[@]}" "${winc[@]}" --emit=json-roundtrip "$f" > /dev/null 2> "$w/err"; then
    report "$name" "the JSON encoding does not round-trip" "$w/err"; return
  fi
  # (f) the layout and static data cross-checks: the original against the
  # pinned Clang (native only), the output against GCC.
  mkwrap "$w/fe-on" "$BIN" --target="$TARGET" --cc="$GCC" -w --elementwise-builtins "${inc[@]}"
  mkwrap "$w/fe-off" "$BIN" --target="$TARGET" --cc="$GCC" -w
  if [ -n "$CLANG" ] && [ ${#inc[@]} -gt 0 ]; then
    echo "note $name: the cross-checks of the original against Clang are skipped (lean.h with Clang's headers)"
  elif [ -n "$CLANG" ]; then
    mkwrap "$w/clang-cc" "$CLANG" -gdwarf-4 "${CINC[@]}" \
      -D__lean_cfront_elementwise_builtins -include "$FEAT" "${inc[@]}"
    if ! GCC="$w/clang-cc" python3 "$ROOT/tests/layout/crosscheck.py" "$w/fe-on" "$w/clang-cc" gnu17 "$f" > "$w/err" 2>&1; then
      report "$name" "the layout cross-check against Clang fails on the original" "$w/err"; return
    fi
    if ! GCC="$w/clang-cc" python3 "$ROOT/tests/staticdata/crosscheck.py" "$w/fe-on" gnu17 "$f" > "$w/err" 2>&1; then
      report "$name" "the static data cross-check against Clang fails on the original" "$w/err"; return
    fi
  fi
  if ! GCC="$GCC" python3 "$ROOT/tests/layout/crosscheck.py" "$w/fe-off" "$GCC" gnu17 "$w/e1.c" > "$w/err" 2>&1; then
    report "$name" "the layout cross-check fails on the output" "$w/err"; return
  fi
  if ! GCC="$GCC" CFRONTEND_CORPUS=1 python3 "$ROOT/tests/staticdata/crosscheck.py" "$w/fe-off" gnu17 "$w/e1.c" > "$w/err" 2>&1; then
    report "$name" "the static data cross-check fails on the output" "$w/err"; return
  fi
  pass=$((pass+1))
}

for f in "$DIR"/progs/*.c; do check "$f"; done
echo "elementwise builtins ($TARGET): $pass passed, $skipped skipped"
exit $fail
