#!/usr/bin/env bash
# The cache of scripts/audit.sh (scripts/audit-cache.py, issue #426), on a
# synthetic import graph, without Lean: a change to any file of a module
# invalidates the entries of that module and of every module importing it,
# transitively, and of no other; so does a change to an import edge, to the
# allowed axioms, to the Lean version or to a key input file (the audit
# tool, its scripts, the toolchain). An entry is reused only under its own
# key and module; an incomplete or inconsistent result is never stored, nor
# is one whose inputs changed while it was being checked; cached problems
# are reported again.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
CACHE_PY="$ROOT/scripts/audit-cache.py"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0
ok() { echo "ok $1"; }
bad() { echo "FAIL $1"; fail=1; }
# Modules: A; B imports A; C imports B; D imports nothing; E imports a
# module whose .olean cannot be read.
mkdir -p "$WORK/lib" "$WORK/cache"
for m in A B C D; do echo "olean $m" > "$WORK/lib/$m.olean"; done
echo "tool" > "$WORK/tool"
axioms='["propext","Quot.sound","Classical.choice"]'
deps() {  # deps <output> [<axioms>] [<lean>] [<imports of C>]
  local ax=${2:-$axioms} lean=${3:-4.0.0 abc} c_imports=${4:-'["B"]'}
  cat > "$1" <<EOF
{"roots": [["A","A"],["B","B"],["C","C"],["D","D"],["E","E"]],
 "modules": {
  "A": {"olean": "$WORK/lib/A.olean", "imports": []},
  "B": {"olean": "$WORK/lib/B.olean", "imports": ["A"]},
  "C": {"olean": "$WORK/lib/C.olean", "imports": $c_imports},
  "D": {"olean": "$WORK/lib/D.olean", "imports": []},
  "E": {"olean": "$WORK/lib/E.olean", "imports": ["X"]},
  "X": {"error": "failed to open file"}},
 "allowedAxioms": $ax, "lean": "$lean"}
EOF
}
keys() {  # keys <output> [deps args...]: the keys, one "module key" per line
  local out=$1; shift
  deps "$WORK/deps.json" "$@"
  python3 -I "$CACHE_PY" keys "$WORK/deps.json" 2 "$WORK/tool" > "$out.json" &&
    python3 -I -c 'import json, sys
for m, k in json.load(open(sys.argv[1])).items(): print(m, k)' "$out.json" > "$out"
}
changed() {  # changed <before> <after>: the modules whose key differs
  join "$1" "$2" | awk '$2 != $3 { printf "%s%s", sep, $1; sep = " " } END { print "" }'
}
expect() {  # expect <name> <wanted> <got>
  if [ "$2" = "$3" ]; then ok "$1"; else bad "$1: changed keys '$3', wanted '$2'"; fi
}
keys "$WORK/k0" || bad "keys"
if grep -q '^E None$' "$WORK/k0" && ! grep -q 'None' <(grep -v '^E ' "$WORK/k0"); then
  ok "a module that imports an unreadable module gets no key"
else bad "unreadable import"; fi
keys "$WORK/k1"; expect "the keys are deterministic" "" "$(changed "$WORK/k0" "$WORK/k1")"
echo "olean A, rebuilt" > "$WORK/lib/A.olean"
keys "$WORK/k2"; expect "a change to A invalidates A, B and C" "A B C" "$(changed "$WORK/k1" "$WORK/k2")"
echo "server part" > "$WORK/lib/B.olean.server"
keys "$WORK/k3"; expect "a new .olean.server of B invalidates B and C" "B C" "$(changed "$WORK/k2" "$WORK/k3")"
echo "ir" > "$WORK/lib/B.ir"
keys "$WORK/k4"; expect "a new .ir of B invalidates B and C" "B C" "$(changed "$WORK/k3" "$WORK/k4")"
echo "olean D, rebuilt" > "$WORK/lib/D.olean"
keys "$WORK/k5"; expect "a change to D invalidates D only" "D" "$(changed "$WORK/k4" "$WORK/k5")"
keys "$WORK/k6" "$axioms" "4.0.0 abc" '["B","D"]'
expect "a new import of C invalidates C only" "C" "$(changed "$WORK/k5" "$WORK/k6")"
keys "$WORK/k7" '["propext"]'
expect "a change to the allowed axioms invalidates all" "A B C D" "$(changed "$WORK/k5" "$WORK/k7")"
keys "$WORK/k8" "$axioms" "4.0.1 def"
expect "a change to the Lean version invalidates all" "A B C D" "$(changed "$WORK/k5" "$WORK/k8")"
echo "tool, rebuilt" > "$WORK/tool"
keys "$WORK/k9"; expect "a change to the audit tool invalidates all" "A B C D" "$(changed "$WORK/k5" "$WORK/k9")"

# Storing and reusing results.
out="$WORK/out"; mkdir -p "$out"
result() {  # result <module> <rc> <output>
  printf '%s\n' "$3" > "$out/$1.out"; echo "$2" > "$out/$1.rc"
}
result A 0 "audit: checked 3 constants in 1 modules, 0 problems"
result B 1 "audit: B: B.x: depends on axiom sorryAx
audit: checked 2 constants in 1 modules, 1 problems"
result C 0 "uncaught exception: out of memory"                  # no summary line
result D 0 "audit: D: D.y: is an axiom
audit: checked 1 constants in 1 modules, 1 problems"           # rc disagrees
cp "$WORK/k9.json" "$WORK/before.json"
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/before.json" "$WORK/k9.json" "$out" > /dev/null
stored=$(cd "$WORK/cache" && ls | sort | paste -sd ' ' -)
expect "only completed, consistent results are stored" "A.json B.json" "$stored"
fresh="$WORK/fresh"; mkdir -p "$fresh"
todo=$(python3 -I "$CACHE_PY" lookup "$WORK/cache" "$WORK/k9.json" "$fresh" | tr '\0' ' ')
expect "lookup reuses A and B and checks the rest" "C D E " "$todo"
if cmp -s "$out/B.out" "$fresh/B.out" && [ "$(cat "$fresh/B.rc")" = 1 ]; then
  ok "a cached problem is reported again, with its exit status"
else bad "cached problem"; fi
echo "olean A, rebuilt again" > "$WORK/lib/A.olean"
keys "$WORK/k10"
todo=$(python3 -I "$CACHE_PY" lookup "$WORK/cache" "$WORK/k10.json" "$WORK/fresh" | tr '\0' ' ')
expect "after a change to A, A and B (its dependent) are checked again (C, D and E were never stored)" "A B C D E " "$todo"
# A run whose inputs changed while it ran stores nothing.
rm -r "$WORK/cache"; mkdir "$WORK/cache"
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/k9.json" "$WORK/k10.json" "$out" > /dev/null
expect "results whose inputs changed during the run are not stored" "" "$(ls "$WORK/cache")"
# An entry is used only under its own module and key.
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/k10.json" "$WORK/k10.json" "$out" > /dev/null
cp "$WORK/cache/B.json" "$WORK/cache/A.json"
todo=$(python3 -I "$CACHE_PY" lookup "$WORK/cache" "$WORK/k10.json" "$WORK/fresh" | tr '\0' ' ')
expect "an entry copied from another module is not used" "A C D E " "$todo"
echo "{not json" > "$WORK/cache/B.json"
todo=$(python3 -I "$CACHE_PY" lookup "$WORK/cache" "$WORK/k10.json" "$WORK/fresh" | tr '\0' ' ')
expect "a corrupt entry is not used" "A B C D E " "$todo"
# Pruning keeps the given modules' entries only.
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/k10.json" "$WORK/k10.json" "$out" > /dev/null
python3 -I "$CACHE_PY" prune "$WORK/cache" B C
expect "prune keeps the listed modules' entries" "B.json" "$(ls "$WORK/cache")"
exit $fail
