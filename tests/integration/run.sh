#!/usr/bin/env bash
# The integration fixtures (docs/INTERFACE.md, *Integration fixture*): for
# each directory of tests/integration with a.c, b.c and `expected`,
#  - GCC -O0 builds the two translation units into one program, and running
#    it gives one of the results `expected` lists (stdout and exit status);
#  - the --emit=c output of each unit, compiled by GCC and linked, gives the
#    same result as the original;
#  - `lean-cfront --run a.c b.c` (the units linked by LeanCFrontend.Link.link, in
#    the interpreter) gives only observations `expected` lists.
# The hand-built ASTs, the checker and the elaborator are checked by the unit
# tests (tests/LeanCFrontendTests/Integration.lean), which also run the linked
# hand-built ASTs in the interpreter.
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
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT
# runp <program> <stdout file>: how it ended, `exit N` or `signal N`, with a
# deadline; under the emulator through tests/aarch64/runguest.py (as in
# tests/emitc/run.sh). A non-zero status, with the reason, when it did not
# run to an end.
if [ -n "${CFRONTEND_RUN:-}" ]; then
  if ! "$GCC" -shared -fPIC -O1 -o "$W/preload.so" "$ROOT/tests/aarch64/guest_preload.c" 2> "$W/err"; then
    echo "FAIL the guest preload library does not build:"; head -5 "$W/err"; exit 1
  fi
fi
runp() {
  if [ -n "${CFRONTEND_RUN:-}" ]; then
    python3 -I "$ROOT/tests/aarch64/runguest.py" "$W/preload.so" "$1" "$2"; return
  fi
  python3 -I "$ROOT/tests/interp/runprog.py" "$1" "$2" | grep -v '^timeout$' || { echo timeout; return 1; }
}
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
# interp_ok <expected> <--run report> [<unsupported>]: every observation in
# the report is one `expected` lists, or, given <unsupported>, every
# observation is that unsupported construct (the interpreter cannot run it).
interp_ok() {
  python3 -I - "$@" <<'EOF'
import ast, re, sys
lines = [l for l in open(sys.argv[1], encoding="utf-8").read().split("\n") if l.strip()]
results = {(lines[i], ast.literal_eval(lines[i + 1]).encode("latin-1")) for i in range(0, len(lines), 2)}
rep = open(sys.argv[2], "rb").read()
unsupported = sys.argv[3] if len(sys.argv) > 3 else None
head, _, rest = rep.partition(b"\n")
if not head.endswith(b"(complete)"):
    print(f"the exploration is not complete: {head!r}"); sys.exit(1)
floating, _, rest = rest.partition(b"\n")
if not floating.startswith(b"floating: "):
    print(f"no 'floating:' line: {floating!r}"); sys.exit(1)
obs = []
while rest:
    m = re.match(rb"observation \d+: ([^\n]*)\nstdout (\d+)\n", rest)
    if not m:
        print(f"unparsed report text {rest[:80]!r}"); sys.exit(1)
    n = int(m.group(2)); start = m.end()
    obs.append((m.group(1).decode("latin-1"), rest[start:start + n]))
    rest = rest[start + n:].lstrip(b"\n")
if not obs:
    print("no observations"); sys.exit(1)
for o in obs:
    if unsupported is not None:
        if not o[0].startswith(unsupported + " "):
            print(f"observation {o[0]!r}, expected only {unsupported}"); sys.exit(1)
    elif o not in results:
        print(f"observation {o[0]!r} with stdout {o[1][:60]!r} is not listed"); sys.exit(1)
EOF
}
# The fixtures the interpreter cannot run, with the construct it reports (as
# in tests/LeanCFrontendTests/Integration.lean).
interp_unsupported() { case $1 in fixture-m13) echo "unsupported asm" ;; esac; }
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
  if ! st=$(runp "$w/orig" "$w/out.orig"); then
    echo "FAIL $name: GCC's program did not run to an end: $st"; fail=1; continue
  fi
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
    if ! est=$(runp "$w/emit" "$w/out.emit"); then est="not run to an end ($est)"; fi
    if [ "$est" != "$st" ] || ! cmp -s "$w/out.orig" "$w/out.emit"; then
      echo "FAIL $name: the --emit=c round trip gives $est, the original $st (or stdout differs)"; ok=0
    fi
  fi
  if [ $ok = 1 ]; then
    "$BIN" --target="$TARGET" --cc="$GCC" --run -o "$w/run" "$d/a.c" "$d/b.c" > /dev/null 2> "$w/err"
    rc=$?; uns=$(interp_unsupported "$name")
    if [ -s "$w/err" ] || [ ! -s "$w/run" ]; then
      echo "FAIL $name: --run a.c b.c failed (status $rc)"; head -5 "$w/err"; ok=0
    elif ! why=$(interp_ok "$d/expected" "$w/run" ${uns:+"$uns"}); then
      echo "FAIL $name: --run a.c b.c: $why"; ok=0
    fi
  fi
  if [ $ok = 1 ]; then echo "ok $name ($st)"; else fail=1; fi
done
if [ $n = 0 ]; then echo "FAIL no fixtures found"; exit 1; fi
echo "integration fixtures on $TARGET: $n checked"
exit $fail
