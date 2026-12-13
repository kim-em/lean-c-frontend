#!/usr/bin/env bash
# The integration fixtures (docs/INTERFACE.md, *Integration fixture*): for
# each directory of tests/integration with a.c, b.c and `expected`,
#  - GCC -O0 builds the two translation units into one program, and running
#    it gives one of the results `expected` lists (stdout and exit status);
#  - the --emit=c output of each unit, compiled by GCC and linked, gives the
#    same result as the original.
# The hand-built ASTs, the checker, the elaborator and the interpreter are
# checked by the unit tests (tests/CFrontendTests/Integration.lean).
#
# CFRONTEND_TARGET selects the target (default x86_64-linux), GCC a compiler
# for it, and CFRONTEND_RUN the command that runs its programs (for
# AArch64, qemu-aarch64 -L ...; empty for the host). A fixture with a
# `targets` file runs only for the targets it lists.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
read -r -a RUN <<< "${CFRONTEND_RUN:-}"
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT
fail=0; n=0
# allowed <expected> <stdout file> <status>: the result is one `expected` lists.
allowed() {
  python3 -I - "$@" <<'EOF'
import ast, sys
lines = [l for l in open(sys.argv[1], encoding="utf-8").read().split("\n") if l.strip()]
results = {(lines[i], ast.literal_eval(lines[i + 1]).encode("latin-1")) for i in range(0, len(lines), 2)}
out = open(sys.argv[2], "rb").read()
sys.exit(0 if (sys.argv[3], out) in results else 1)
EOF
}
for d in "$ROOT"/tests/integration/*/; do
  [ -f "$d/expected" ] || continue
  name=$(basename "$d"); w="$W/$name"; mkdir -p "$w"
  # A `targets` file lists the targets a fixture is for (assembly is one
  # target's).
  if [ -f "$d/targets" ] && ! grep -qx "$TARGET" "$d/targets"; then
    echo "skip $name: for $(tr '\n' ' ' < "$d/targets")only"; continue
  fi
  n=$((n+1))
  if ! "$GCC" -O0 -std=gnu17 -w "$d/a.c" "$d/b.c" -o "$w/orig" 2> "$w/err"; then
    echo "FAIL $name: GCC rejects the fixture"; head -5 "$w/err"; fail=1; continue
  fi
  "${RUN[@]}" "$w/orig" > "$w/out.orig"; st="exit $?"
  if ! allowed "$d/expected" "$w/out.orig" "$st"; then
    echo "FAIL $name: GCC's program gives $st, stdout $(head -c 100 "$w/out.orig" | od -c | head -2), which $name/expected does not list"
    fail=1; continue
  fi
  ok=1
  for u in a b; do
    if ! "$BIN" --target="$TARGET" --cc="$GCC" --emit=c "$d/$u.c" > "$w/$u.e.c" 2> "$w/err" || [ -s "$w/err" ]; then
      echo "FAIL $name: --emit=c of $u.c failed"; head -5 "$w/err"; ok=0; break
    fi
  done
  if [ $ok = 1 ] && ! "$GCC" -O0 -std=gnu17 "$w/a.e.c" "$w/b.e.c" -o "$w/emit" 2> "$w/err"; then
    echo "FAIL $name: the --emit=c outputs do not compile and link"; head -5 "$w/err"; ok=0
  fi
  if [ $ok = 1 ]; then
    "${RUN[@]}" "$w/emit" > "$w/out.emit"; est="exit $?"
    if [ "$est" != "$st" ] || ! cmp -s "$w/out.orig" "$w/out.emit"; then
      echo "FAIL $name: the --emit=c round trip gives $est, the original $st (or stdout differs)"; ok=0
    fi
  fi
  if [ $ok = 1 ]; then echo "ok $name ($st)"; else fail=1; fi
done
if [ $n = 0 ]; then echo "FAIL no fixtures found"; exit 1; fi
echo "integration fixtures on $TARGET: $n checked"
exit $fail
