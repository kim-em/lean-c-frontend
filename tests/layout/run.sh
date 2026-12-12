#!/usr/bin/env bash
# The layout and enum cross-checks (PLAN.md, Testing 3): every composite and
# enum in every program under tests/layout, and in the parser's valid corpus,
# against GCC, in every dialect the program is written for.
#
# For the second target (PLAN.md, Testing 13), LCF_TARGET names it, GCC is a
# compiler for it and LCF_RUN runs its programs:
#   LCF_TARGET=aarch64-linux GCC=aarch64-linux-gnu-gcc \
#     LCF_RUN="qemu-aarch64 -L /usr/aarch64-linux-gnu" tests/layout/run.sh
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
  case "$1" in */tests/parse/ok/*) d=${d:-gnu17} ;; esac
  echo "${d:-$ALL}"
}

# Excluded, with the reason for each:
#   tests/parse/ok/gnu.c: uses _Thread_local (elaborated from milestone 9) and
#     file-scope asm (milestone 13).
#   tests/parse/ok/declarators.c: uses a variable length array (milestone 10),
#     _Thread_local and _Atomic (milestone 9).
#   tests/parse/ok/c23.c: uses thread_local (milestone 9) and constexpr
#     (milestone 8).
EXCLUDE="tests/parse/ok/gnu.c tests/parse/ok/declarators.c tests/parse/ok/c23.c"

for f in "$ROOT"/tests/layout/*.c "$ROOT"/tests/parse/ok/*.c; do
  case " $EXCLUDE " in *" ${f#$ROOT/} "*) echo "skip ${f#$ROOT/} (excluded; see run.sh)"; continue ;; esac
  for std in $(dialects_of "$f"); do
    # Programs written in C23 syntax run only in C23 modes.
    case "$(basename "$f")" in c23.c) case $std in c23|gnu23) ;; *) continue ;; esac ;; esac
    if python3 "$CHECK" "$BIN" "$GCC" "$std" "$f"; then pass=$((pass+1)); else fail=1; fi
  done
done

# The check must be able to fail: a frontend that reports a wrong offset,
# a wrong bit position or a wrong enum type is caught.
WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT
for mutation in 's/^\(member .* offset \)\([0-9]*\)$/\1999/' \
                's/^\(bitfield .* bit \)\([0-9]*\)/\1\2 + 1/;s/ bit \([0-9]*\) + 1/ bit 1\1/' \
                's/^\(enumerator .* type \).*$/\1long/' \
                's/^\(composite .* size \)\([0-9]*\)/\11\2/'; do
  cat > "$WORK/fake" <<FAKE
#!/usr/bin/env bash
"$BIN" "\$@" | sed '$mutation'
FAKE
  chmod +x "$WORK/fake"
  if python3 "$CHECK" "$WORK/fake" "$GCC" gnu17 "$ROOT/tests/layout/bitfields.c" > "$WORK/out" 2>&1 &&
     python3 "$CHECK" "$WORK/fake" "$GCC" gnu17 "$ROOT/tests/layout/enums.c" >> "$WORK/out" 2>&1; then
    echo "FAIL: the cross-check accepted a mutated layout ($mutation)"; fail=1
  else
    pass=$((pass+1))
  fi
done

if [ $fail = 0 ]; then echo "layout cross-checks (${LCF_TARGET:-x86_64-linux}): $pass passed"; else echo "layout cross-checks: FAILED"; fi
exit $fail
