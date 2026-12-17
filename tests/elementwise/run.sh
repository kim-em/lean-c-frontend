#!/usr/bin/env bash
# Clang's elementwise builtins on float and double (`--elementwise-builtins`,
# docs/AST.md, *Builtins*; issue #195).
#
# For every program in progs/*.c, NAME.out is what it prints by IEEE
# 754-2019 (results, signed zeros, quiet and signalling NaNs, and the
# exceptions raised where FENV_ACCESS is on), and exits 0:
#  (a) the Clang of the pinned Lean toolchain (`lean --print-prefix`, the
#      reference for the original source) compiles it, at -O0, and its
#      output is NAME.out, or NAME.clang where Clang departs from IEEE
#      (docs/INTERP.md, *Clang's elementwise builtins*); skipped, and
#      logged, when that Clang is not installed (a failure in CI, CI=true);
#  (b) the interpreter, with the option and either preprocessor, gives
#      NAME.out as its only observation (tests/interp/compare.py);
#  (c) without the option, the program does not elaborate (or, for a
#      program that tests __has_builtin as lean.h does, prints the same
#      and its --emit=c output defines no helper);
#  (d) --emit=c is the same with both preprocessors; GCC compiles it at -O0
#      (-Werror=implicit-function-declaration, without the warning that an
#      inline definition refers to internal linkage), the program prints
#      NAME.out, and neither the object nor the program defines a helper's
#      symbol;
#  (e) the output elaborates again without a diagnostic with the option on
#      and off and either preprocessor, prints the same (a fixed point),
#      and has the original's normal form (--emit=decls, docs/AST.md,
#      *Idempotence*); the JSON encoding round-trips.
# Also, __has_builtin of each builtin is 1 with the option and 0 without,
# with both preprocessors.
#
# A program including <lean/lean.h> is given the toolchain's include
# directory; it is skipped (and logged; a failure in CI) without `lean`.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
NM="${NM:-nm}"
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
fe() { "$BIN" --cc="$GCC" "$@"; }

LEANP=""
if command -v lean > /dev/null; then LEANP=$(cd "$ROOT" && lean --print-prefix 2> /dev/null) || LEANP=""; fi
CLANG="${CLANG:-${LEANP:+$LEANP/bin/clang}}"
if [ -z "$CLANG" ] || ! [ -x "$CLANG" ]; then
  skip "the Clang of the pinned Lean toolchain is not installed"; CLANG=""
fi

# __has_builtin, with each preprocessor: `#error` when it is 1.
for b in minimum maximum minimumnum maximumnum; do
  printf '#if __has_builtin(__builtin_elementwise_%s)\n#error on\n#endif\nint x;\n' "$b" > "$WORK/q.c"
  for cpp in internal external; do
    if ! fe --cpp=$cpp "$WORK/q.c" > /dev/null 2> "$WORK/err"; then
      report "has_builtin $b ($cpp)" "__has_builtin is not 0 without the option" "$WORK/err"
    elif fe --cpp=$cpp --elementwise-builtins "$WORK/q.c" > /dev/null 2> "$WORK/err" ||
         ! grep -q '#error on' "$WORK/err"; then
      report "has_builtin $b ($cpp)" "__has_builtin is not 1 with the option" "$WORK/err"
    else pass=$((pass+1)); fi
  done
done

check() {
  local f=$1 name w inc=() on=(--elementwise-builtins)
  name=$(basename "$f" .c); w="$WORK/$name"; mkdir -p "$w"
  local expect="$DIR/progs/$name.out"
  if grep -q '<lean/lean.h>' "$f"; then
    if [ -z "$LEANP" ]; then skip "$name (lean is not installed)"; return; fi
    inc=(-w -I "$LEANP/include")
  fi
  # (a) the reference
  if [ -n "$CLANG" ]; then
    local cexp="$expect"; [ -e "$DIR/progs/$name.clang" ] && cexp="$DIR/progs/$name.clang"
    if ! "$CLANG" -O0 -std=gnu17 -w -isystem "$LEANP/include/clang" -isystem /usr/include \
         ${inc[@]:1} "$f" -o "$w/clang" -lm 2> "$w/err"; then
      report "$name" "Clang rejects the program" "$w/err"; return
    fi
    if ! "$w/clang" > "$w/out.clang" || ! diff -u "$cexp" "$w/out.clang" > "$w/diff"; then
      report "$name" "Clang's output is not $(basename "$cexp")" "$w/diff"; return
    fi
  fi
  # (b) the interpreter
  for cpp in internal external; do
    fe --cpp=$cpp "${on[@]}" "${inc[@]}" --run "$f" > "$w/run" 2> "$w/err"
    if ! python3 -I "$ROOT/tests/interp/compare.py" prog "$w/run" "$expect" "exit 0" > "$w/cmp"; then
      report "$name" "the interpreter ($cpp preprocessor) does not print $name.out" "$w/cmp"; return
    fi
    if [ "$(grep -c '^observation ' "$w/run")" != 1 ]; then
      report "$name" "the interpreter ($cpp preprocessor) has more than one observation" "$w/run"; return
    fi
  done
  # (c) without the option
  if [ ${#inc[@]} -gt 0 ]; then
    fe "${inc[@]}" --run "$f" > "$w/run" 2> "$w/err"
    if ! python3 -I "$ROOT/tests/interp/compare.py" prog "$w/run" "$expect" "exit 0" > "$w/cmp"; then
      report "$name" "without the option, the interpreter does not print $name.out" "$w/cmp"; return
    fi
    fe "${inc[@]}" --emit=c "$f" > "$w/off.c" 2> "$w/err"
    if grep -q '__lean_cfront_elementwise' "$w/off.c"; then
      report "$name" "without the option, the --emit=c output defines a helper"; return
    fi
  elif fe -w "$f" > /dev/null 2>&1; then
    report "$name" "the program elaborates without the option"; return
  fi
  # (d) --emit=c, compiled by GCC
  if ! fe "${on[@]}" "${inc[@]}" --emit=c "$f" > "$w/e1.c" 2> "$w/err"; then
    report "$name" "--emit=c failed" "$w/err"; return
  fi
  if [ ${#inc[@]} -eq 0 ] && [ -s "$w/err" ]; then report "$name" "--emit=c printed diagnostics" "$w/err"; return; fi
  if ! fe --cpp=external "${on[@]}" "${inc[@]}" --emit=c "$f" > "$w/e1x.c" 2> "$w/err" ||
     ! cmp -s "$w/e1.c" "$w/e1x.c"; then
    report "$name" "--emit=c differs with the external preprocessor"; return
  fi
  if grep -Eq '__builtin_elementwise_[a-z]+ *\(' "$w/e1.c"; then
    report "$name" "the --emit=c output uses Clang's builtins"; return
  fi
  if ! "$GCC" -O0 -std=gnu17 -Werror=implicit-function-declaration "$w/e1.c" -o "$w/emitted" -lm 2> "$w/err"; then
    report "$name" "GCC rejects the --emit=c output" "$w/err"; return
  fi
  if grep -q 'in inline function .* which is not static' "$w/err"; then
    report "$name" "the --emit=c output refers to internal linkage from an inline definition" "$w/err"; return
  fi
  if ! "$w/emitted" > "$w/out.emit" || ! diff -u "$expect" "$w/out.emit" > "$w/diff"; then
    report "$name" "the compiled --emit=c output does not print $name.out" "$w/diff"; return
  fi
  if "$GCC" -O0 -std=gnu17 -c "$w/e1.c" -o "$w/e1.o" 2> /dev/null &&
     "$NM" "$w/e1.o" "$w/emitted" | grep -q '__lean_cfront_elementwise'; then
    report "$name" "the compiled --emit=c output has a helper's symbol"; return
  fi
  # (e) the output, elaborated again
  fe "${on[@]}" "${inc[@]}" --emit=decls "$f" > "$w/d0" 2> /dev/null
  for o in on off; do
    local oo=(); [ $o = on ] && oo=("${on[@]}")
    for cpp in internal external; do
      if ! fe --cpp=$cpp "${oo[@]}" --emit=c "$w/e1.c" > "$w/e2.c" 2> "$w/err" || [ -s "$w/err" ]; then
        report "$name" "the output does not elaborate cleanly (option $o, $cpp preprocessor)" "$w/err"; return
      fi
      if ! diff -u "$w/e1.c" "$w/e2.c" > "$w/diff"; then
        report "$name" "printing is not a fixed point (option $o, $cpp preprocessor)" "$w/diff"; return
      fi
      fe --cpp=$cpp "${oo[@]}" --emit=decls "$w/e1.c" > "$w/d1" 2> /dev/null
      if ! diff -u "$w/d0" "$w/d1" > "$w/diff"; then
        report "$name" "the normal forms differ (option $o, $cpp preprocessor)" "$w/diff"; return
      fi
    done
  done
  if ! fe "${on[@]}" "${inc[@]}" --emit=json-roundtrip "$f" > /dev/null 2> "$w/err"; then
    report "$name" "the JSON encoding does not round-trip" "$w/err"; return
  fi
  pass=$((pass+1))
}

for f in "$DIR"/progs/*.c; do check "$f"; done
echo "elementwise builtins: $pass passed, $skipped skipped"
exit $fail
