#!/usr/bin/env bash
# The layout and enum cross-checks (PLAN.md, Testing 3): every composite and
# enum in every program under tests/layout, and in the parser's valid corpus,
# against GCC, in every dialect the program is written for, and the
# structure behind __builtin_va_list (valist.py).
#
# The oracle (GCC, or $GCC) must be GCC 13 or later: the enum fixtures use
# fixed underlying types and implicit enumerators wider than int, which
# GCC 13 implemented (GCC 11 rejects both). An older oracle is reported as
# such, up front, and the fixtures that need it fail with that reason
# rather than as frontend regressions. It also needs `readelf` (binutils),
# for the inventory GCC's debugging information gives.
#
# For the second target (PLAN.md, Testing 13), CFRONTEND_TARGET names it, GCC is a
# compiler for it and CFRONTEND_RUN runs its programs:
#   CFRONTEND_TARGET=aarch64-linux GCC=aarch64-linux-gnu-gcc \
#     CFRONTEND_RUN="qemu-aarch64 -L /usr/aarch64-linux-gnu" tests/layout/run.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
CHECK="$ROOT/tests/layout/crosscheck.py"
ALL="c11 c17 c23 gnu11 gnu17 gnu23"
fail=0; pass=0

# The dialects a program is checked in: a `/* dialects: ... */` line, or the
# parser corpus's `/* lean-cfront: -std=STD */` line, or every dialect.
dialects_of() {
  local d
  d=$(sed -n 's|^/\* dialects: \(.*\) \*/$|\1|p' "$1" | head -1)
  [ -z "$d" ] && d=$(head -1 "$1" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p')
  case "$1" in */tests/parse/ok/*|*/tests/elab/ok/*) d=${d:-gnu17} ;; esac
  echo "${d:-$ALL}"
}

# Excluded, with the reason for each:
#   tests/parse/ok/c23.c: a parser fixture that is not a valid translation
#     unit (fnd is declared int(void) and defined int(int); GCC rejects it too).
EXCLUDE="tests/parse/ok/c23.c"

# Whether the oracle has the C23 enum features: a fixed underlying type, and
# an implicit enumerator after INT_MAX, which becomes a long.
WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT
printf 'enum e : unsigned char { A };\nenum w { B = 2147483647, C, D = sizeof(C) };\n_Static_assert(D == 8, "");\n' > "$WORK/oracle.c"
if "$GCC" -std=c2x -fsyntax-only "$WORK/oracle.c" 2>/dev/null; then oracle_enums=1; else
  oracle_enums=0
  echo "NOTE: the oracle $GCC ($("$GCC" -dumpversion)) lacks the C23 enum features of GCC 13 and later;"
  echo "      the fixtures that need them (/* needs: gcc13 */) fail. Set GCC to GCC 13 or later."
fi

# The elaborator's valid fixtures are cross-checked too, in their dialect.
for f in "$ROOT"/tests/layout/*.c "$ROOT"/tests/parse/ok/*.c "$ROOT"/tests/elab/ok/*.c; do
  case " $EXCLUDE " in *" ${f#$ROOT/} "*) echo "skip ${f#$ROOT/} (excluded; see run.sh)"; continue ;; esac
  if [ $oracle_enums = 0 ] && grep -q '^/\* needs: gcc13 \*/$' "$f"; then
    echo "FAIL ${f#$ROOT/}: the oracle is older than GCC 13 (see above), not a frontend failure"; fail=1; continue
  fi
  since=$(head -1 "$f" | sed -n 's|.*gcc-since: \([0-9]*\).*|\1|p')
  oracle_ok=1
  if [ -n "$since" ] && [ "$("$GCC" -dumpversion | cut -d. -f1)" -lt "$since" ]; then
    echo "note ${f#$ROOT/}: the oracle is older than GCC $since, which it needs; not compared with GCC"; oracle_ok=0
  fi
  for std in $(dialects_of "$f"); do
    # Programs written in C23 syntax run only in C23 modes.
    case "$(basename "$f")" in c23.c) case $std in c23|gnu23) ;; *) continue ;; esac ;; esac
    if [ $oracle_ok = 1 ]; then
      if python3 "$CHECK" "$BIN" "$GCC" "$std" "$f"; then pass=$((pass+1)); else fail=1; fi
    fi
    # The JSON encoding of every program checked here decodes to the same
    # program (PLAN.md, Testing 6).
    if ! out=$("$BIN" -std="$std" -w --emit=json-roundtrip "$f" 2>&1); then
      echo "FAIL ${f#$ROOT/} [-std=$std]: JSON round trip:"; echo "$out" | head -5; fail=1
    fi
  done
done

# The check must be able to fail: a frontend that reports a wrong offset,
# member size, bit position, signedness, storage unit or enum type, or that
# leaves out a member, composite or enumerator, is caught.
for mutation in 's/^\(member .* offset \)\([0-9]*\)\( size .*\)$/\1999\3/' \
                's/^\(member .* size \)\([0-9]*\)$/\11\2/' \
                's/^\(bitfield .* bit \)\([0-9]*\)/\1\2 + 1/;s/ bit \([0-9]*\) + 1/ bit 1\1/' \
                's/ signed \([01]\) unit/ signed X\1 unit/;s/ signed X0 / signed 1 /;s/ signed X1 / signed 0 /' \
                's/^\(bitfield struct u1 b .* unit \)3 1/\10 4/' \
                's/^\(bitfield .* unit \)\([0-9]*\) \([0-9]*\)/\1\2 99\3/' \
                '/^bitfield struct b1 c /d' \
                '/^member struct u4 s /d' \
                '/^composite struct b1 /d' \
                '/^composite struct b2 /,/^bitfield struct b2 c /d' \
                '/^enumerator E2A /d' \
                '/^composite type __typeof__((0,(\*(T1\*)0))) /,/ u offset /d' \
                's/^\(enumerator .* type \).*$/\1long/' \
                's/^\(composite .* size \)\([0-9]*\)/\11\2/'; do
  cat > "$WORK/fake" <<FAKE
#!/usr/bin/env bash
"$BIN" "\$@" | sed '$mutation'
FAKE
  chmod +x "$WORK/fake"
  caught=0
  for fixture in bitfields.c enums.c bitfield_units.c untagged.c; do
    if ! python3 "$CHECK" "$WORK/fake" "$GCC" gnu17 "$ROOT/tests/layout/$fixture" >> "$WORK/out" 2>&1; then
      caught=1
    fi
  done
  if [ $caught = 0 ]; then
    echo "FAIL: the cross-check accepted a mutated layout ($mutation)"; fail=1
  else
    pass=$((pass+1))
  fi
done

# The structure behind __builtin_va_list, which the dump does not list.
if python3 "$ROOT/tests/layout/valist.py" "$BIN" "$GCC"; then pass=$((pass+1)); else fail=1; fi

if [ $fail = 0 ]; then echo "layout cross-checks (${CFRONTEND_TARGET:-x86_64-linux}): $pass passed"; else echo "layout cross-checks: FAILED"; fi
exit $fail
