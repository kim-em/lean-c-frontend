#!/usr/bin/env bash
# long double values on aarch64-linux, where long double is IEEE binary128
# (milestone 15), against the cross compiler aarch64-linux-gnu-gcc, whose
# programs run under qemu-aarch64 (user mode):
#   - the programs progs/*.c (arithmetic, comparisons, conversions, the
#     exact __int128 conversions, literals, static initialisers, calls,
#     va_arg, _Generic, <float.h>, printf): through the interpreter, the
#     cross-compiled program's output must be among the observations
#     (tests/interp/compare.py); their --emit=c output, cross-compiled, must
#     behave as the original; their JSON encoding must round trip, validate
#     against docs/ast.schema.json and decode to the same program; the
#     layout and static data cross-checks (tests/layout/crosscheck.py,
#     tests/staticdata/crosscheck.py) pass on them;
#   - literals: every constant of literals.txt, as the frontend rounds it
#     (the interpreter's output), has the bits strtold gives for its
#     spelling (the cross-compiled program);
#   - the must-fail programs fail/*.c (first line `/* expect: ID */`):
#     long double _Complex values stay rejected;
#   - --reject=long-double still rejects long double values and type-only
#     uses on aarch64-linux (profile.long-double);
#   - the x87 long double of x86_64-linux stays unsupported
#     (unsupported.long-double) until lean-hardware-float has its model.
# AARCH64_CC names the cross compiler (default aarch64-linux-gnu-gcc), and
# QEMU_LD_PREFIX its target libraries (default /usr/aarch64-linux-gnu).
# Without the cross compiler or qemu-aarch64 the checks are skipped, except
# in CI (CI=true), where that is a failure.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
CROSS="${AARCH64_CC:-aarch64-linux-gnu-gcc}"
# A skip is recorded in $CFRONTEND_SKIP_LOG when scripts/test.sh sets it.
missing() {
  if [ "${CI:-}" = true ]; then echo "FAIL: $1 is not installed"; exit 1; fi
  echo "skipped: $1 is not installed (see tests/ldbl128/run.sh)"
  if [ -n "${CFRONTEND_SKIP_LOG:-}" ]; then echo "$1 is not installed" >> "$CFRONTEND_SKIP_LOG"; fi
  exit 0
}
command -v "$CROSS" > /dev/null 2>&1 || missing "$CROSS"
TRIPLE="$("$CROSS" -dumpmachine)"
READELF="${AARCH64_READELF:-$TRIPLE-readelf}"
OBJCOPY="${AARCH64_OBJCOPY:-$TRIPLE-objcopy}"
for tool in "$READELF" "$OBJCOPY" qemu-aarch64; do
  command -v "$tool" > /dev/null 2>&1 || missing "$tool"
done
LIBS="${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}"
RUN="qemu-aarch64 -L $LIBS"
CMP=(python3 -I "$ROOT/tests/interp/compare.py")
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0
ok() { pass=$((pass+1)); }
bad() { echo "FAIL $*"; fail=1; }
"$CROSS" --version | head -1
fe() { "$BIN" --target=aarch64-linux --cc="$CROSS" -w "$@"; }
printf '#!/bin/sh\nexec "%s" --target=aarch64-linux --cc="%s" -w "$@"\n' "$BIN" "$CROSS" > "$WORK/fe"
chmod +x "$WORK/fe"

# Run a cross-compiled program: its stdout to $2, and how it ended.
runguest() { timeout 120 $RUN "$1" > "$2"; echo "exit $?"; }

for p in "$ROOT"/tests/ldbl128/progs/*.c; do
  n=$(basename "$p")
  # `gcc-flags: FLAGS` on the first two lines (tests/interp/run.sh).
  gflags=$(head -2 "$p" | sed -n 's|.*gcc-flags: \([^*]*[^* ]\) *\*/.*|\1|p')
  # shellcheck disable=SC2086
  if ! "$CROSS" -O0 $gflags -w -o "$WORK/p" "$p" -lm 2> "$WORK/err"; then
    bad "$n: the cross compiler rejects it: $(head -1 "$WORK/err")"; continue
  fi
  st=$(runguest "$WORK/p" "$WORK/gcc.out")
  timeout 600 "$BIN" --target=aarch64-linux --cc="$CROSS" -w --run "$p" > "$WORK/run.out" 2> "$WORK/run.err"
  if d=$("${CMP[@]}" prog "$WORK/run.out" "$WORK/gcc.out" "$st"); then ok
  else bad "$n: interpreter: $d"; head -3 "$WORK/run.err"; fi
  if GCC="$CROSS" CFRONTEND_TARGET=aarch64-linux CFRONTEND_RUN="$RUN" \
      python3 "$ROOT/tests/layout/crosscheck.py" "$WORK/fe" "$CROSS" gnu17 "$p" > "$WORK/err" 2>&1
  then ok; else bad "$n: the layout cross-check fails:"; tail -5 "$WORK/err"; fi
  if CFRONTEND_TARGET=aarch64-linux GCC="$CROSS" READELF="$READELF" OBJCOPY="$OBJCOPY" CFRONTEND_CORPUS=1 \
      python3 "$ROOT/tests/staticdata/crosscheck.py" "$BIN" gnu17 "$p" > "$WORK/err" 2>&1
  then ok; else bad "$n: the static data cross-check fails:"; tail -5 "$WORK/err"; fi
  if ! fe --emit=c -o "$WORK/e.c" "$p" 2> "$WORK/err"; then bad "$n: --emit=c: $(head -1 "$WORK/err")"; continue; fi
  if ! "$CROSS" -O0 -w -o "$WORK/e" "$WORK/e.c" -lm 2> "$WORK/err"; then
    bad "$n: the cross compiler rejects the --emit=c output: $(head -1 "$WORK/err")"
  else
    est=$(runguest "$WORK/e" "$WORK/e.out")
    if [ "$est" = "$st" ] && cmp -s "$WORK/gcc.out" "$WORK/e.out"; then ok
    else bad "$n: the --emit=c round trip gives $est, the original $st (or stdout differs)"; fi
  fi
  # The output elaborates again to the same program (idempotence).
  if fe --emit=c -o "$WORK/e2.c" "$WORK/e.c" 2> "$WORK/err" && fe --emit=c -o "$WORK/e3.c" "$WORK/e2.c" 2>> "$WORK/err" \
      && cmp -s "$WORK/e2.c" "$WORK/e3.c"; then ok
  else bad "$n: --emit=c is not idempotent: $(head -1 "$WORK/err")"; fi
  if fe --emit=json-roundtrip "$p" > /dev/null 2> "$WORK/err"; then ok
  else bad "$n: --emit=json-roundtrip: $(head -1 "$WORK/err")"; fi
  rm -f "$WORK/p.json" "$WORK/q.json"
  if ! fe --emit=json -o "$WORK/p.json" "$p" 2> "$WORK/err"; then
    bad "$n: --emit=json: $(head -1 "$WORK/err")"; continue
  fi
  if python3 -I "$ROOT/tests/json/schema.py" "$ROOT/docs/ast.schema.json" "$WORK/p.json" > "$WORK/err" 2>&1; then ok
  else bad "$n: the JSON does not validate: $(head -1 "$WORK/err")"; fi
  if "$BIN" --decode-json "$WORK/p.json" --emit=json -o "$WORK/q.json" 2> "$WORK/err" \
      && cmp -s "$WORK/p.json" "$WORK/q.json"; then ok
  else bad "$n: --decode-json does not reproduce the JSON: $(head -1 "$WORK/err")"; fi
done

# Literals against strtold: the same program prints each literal's bits,
# and, cross-compiled with -DSTRTOLD, strtold's for its spelling.
{
  echo '#include <stdio.h>'
  echo '#include <stdlib.h>'
  echo '#include "bits.h"'
  echo '#ifdef STRTOLD'
  echo '#define L(x) pbits(strtold(#x, 0))'
  echo '#else'
  echo '#define L(x) pbits(x)'
  echo '#endif'
  echo 'int main(void) {'
  while read -r lit; do [ -n "$lit" ] && echo "  L($lit);"; done < "$ROOT/tests/ldbl128/literals.txt"
  echo '  return 0;'
  echo '}'
} > "$WORK/lits.c"
cp "$ROOT/tests/ldbl128/progs/bits.h" "$WORK/bits.h"
# Each probe must compile, exit 0 and print a line per literal, so that
# the comparison cannot silently disappear (and the self-test checks that
# a probe that does not is reported).
nlits=$(grep -c . "$ROOT/tests/ldbl128/literals.txt")
probe() {  # probe SRC DEFINES OUT: cross-compile SRC and run it; on failure, say why
  local st
  if ! "$CROSS" -O0 -w $2 -o "$WORK/l" "$1" 2> "$WORK/perr"; then
    echo "the cross compiler rejects the probe: $(head -1 "$WORK/perr")"; return 1
  fi
  st=$(runguest "$WORK/l" "$3")
  if [ "$st" != "exit 0" ]; then echo "the probe ended with $st"; return 1; fi
  if [ "$(wc -l < "$3")" -lt "$nlits" ]; then echo "the probe printed too little"; return 1; fi
}
for broken in 'int main(void) { return 1; }' 'int main(void) { return 0 }' 'int main(void) { return 0; }'; do
  printf '%s\n' "$broken" > "$WORK/broken.c"
  if probe "$WORK/broken.c" "" "$WORK/broken.out" > /dev/null; then bad "self-test: a broken probe passes: $broken"
  else ok; fi
done
if m=$(probe "$WORK/lits.c" -DSTRTOLD "$WORK/strtold.out"); then
  fe --run "$WORK/lits.c" > "$WORK/lrun.out" 2> "$WORK/err"
  if d=$("${CMP[@]}" prog "$WORK/lrun.out" "$WORK/strtold.out" "exit 0"); then ok
  else bad "literals differ from strtold: $d"; head -3 "$WORK/err"; fi
else bad "literals (strtold): $m"; fi
# The literals as the cross compiler rounds them, too.
if m=$(probe "$WORK/lits.c" "" "$WORK/gcclit.out"); then
  if cmp -s "$WORK/gcclit.out" "$WORK/strtold.out"; then ok
  else bad "the cross compiler's literals differ from strtold"; fi
else bad "literals (the cross compiler's): $m"; fi

# The must-fail programs.
for p in "$ROOT"/tests/ldbl128/fail/*.c; do
  n=$(basename "$p")
  id=$(head -1 "$p" | sed -n 's|^/\* expect: \([a-z0-9.-]*\) \*/$|\1|p')
  if fe "$p" > /dev/null 2> "$WORK/err"; then bad "fail/$n: accepted"
  elif grep -q "\[$id\]" "$WORK/err" && ! grep -q "internal" "$WORK/err"; then ok
  else bad "fail/$n: not $id: $(head -1 "$WORK/err")"; fi
done

# --reject=long-double keeps its contract on aarch64-linux: values and
# type-only uses are rejected.
for src in 'long double x = 1.0L; int main(void) { return x > 0; }' \
    'char a[sizeof(long double)]; int main(void) { return 0; }' \
    'int main(void) { return (int)(1.5L + 1); }'; do
  printf '%s\n' "$src" > "$WORK/r.c"
  if fe --reject=long-double "$WORK/r.c" > /dev/null 2> "$WORK/err"; then bad "--reject=long-double accepted: $src"
  elif grep -q "profile.long-double" "$WORK/err"; then ok
  else bad "--reject=long-double: $src: $(head -1 "$WORK/err")"; fi
  if fe "$WORK/r.c" > /dev/null 2> "$WORK/err"; then ok
  else bad "rejected without the profile: $src: $(head -1 "$WORK/err")"; fi
done

# <math.h> is usable under --reject=long-double (its long double functions
# are then declarations only), while a long double argument is rejected.
printf '#include <math.h>\nint main(void) { return !isfinite(1.0) + signbit(2.0f) + isless(1, 2.0); }\n' > "$WORK/m.c"
printf '#include <math.h>\nint main(void) { return isnan(1.0L); }\n' > "$WORK/ml.c"
for prof in long-double all; do
  if fe --reject=$prof "$WORK/m.c" > /dev/null 2> "$WORK/err" && ! [ -s "$WORK/err" ]; then ok
  else bad "<math.h> under --reject=$prof: $(head -1 "$WORK/err")"; fi
  if fe --reject=$prof "$WORK/ml.c" > /dev/null 2> "$WORK/err"; then bad "--reject=$prof accepted isnan(1.0L)"
  elif grep -q "profile.long-double" "$WORK/err"; then ok
  else bad "isnan(1.0L) under --reject=$prof: $(head -1 "$WORK/err")"; fi
done
# (Not --reject=all: glibc's AArch64 kernel headers use __int128.)
for prof in long-double; do
  if fe --reject=$prof "$ROOT/tests/profile/ok/headers.c" > /dev/null 2> "$WORK/err" && ! [ -s "$WORK/err" ]; then ok
  else bad "profile/ok/headers.c under --reject=$prof: $(head -1 "$WORK/err")"; fi
done

# The checker requires the target's tag on a long double's static data: a
# float80 item for a float128 one (the same 16 bytes) is rejected.
printf 'long double x = 0x1p-16494L;\n' > "$WORK/t.c"
if fe --emit=json -o "$WORK/t.json" "$WORK/t.c" 2> "$WORK/err"; then
  python3 -I - "$WORK/t.json" "$WORK/t80.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
n = 0
def walk(v):
    global n
    if isinstance(v, dict):
        if v.get("kind") == "float128":
            v["kind"] = "float80"; v["bits"] = "0x" + v["bits"][-20:]; n += 1
        for x in v.values(): walk(x)
    elif isinstance(v, list):
        for x in v: walk(x)
walk(d)
assert n == 1, n
json.dump(d, open(sys.argv[2], "w"))
PY
  if "$BIN" --decode-json "$WORK/t.json" > /dev/null 2> "$WORK/err"; then ok
  else bad "the float128 item does not decode: $(head -1 "$WORK/err")"; fi
  if "$BIN" --decode-json "$WORK/t80.json" > /dev/null 2> "$WORK/err"; then
    bad "a float80 item is accepted on aarch64-linux"
  else ok; fi
else bad "t.c: --emit=json: $(head -1 "$WORK/err")"; fi

# x86-64's x87 long double stays unsupported.
printf 'long double x = 1.0L;\n' > "$WORK/x.c"
if "$BIN" --target=x86_64-linux -w "$WORK/x.c" > /dev/null 2> "$WORK/err"; then
  bad "an x87 long double value is accepted"
elif grep -q "unsupported.long-double" "$WORK/err"; then ok
else bad "x87 long double: $(head -1 "$WORK/err")"; fi

if [ $fail = 0 ]; then echo "aarch64-linux long double: $pass checks passed"; else echo "aarch64-linux long double: FAILED"; fi
exit $fail
