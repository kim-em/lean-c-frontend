#!/usr/bin/env bash
# The cache of scripts/audit.sh (scripts/audit-cache.py, issue #426), on a
# synthetic import graph, without Lean: a change to any file of a module
# invalidates the entries of that module and of every module importing it,
# transitively, and of no other; so does a change to an import edge, to the
# allowed axioms, to the Lean version or to a key input file (the audit
# tool, its scripts, the toolchain). Only modules whose whole graph lies in
# the snapshot get a key; names are compared as component lists. An entry
# is reused only under its own key and module; an incomplete or
# inconsistent result is never stored, nor one whose graph files were
# written during its check; cached problems are reported again,
# byte for byte.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
CACHE_PY="$ROOT/scripts/audit-cache.py"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0
ok() { echo "ok $1"; }
bad() { echo "FAIL $1"; fail=1; }
expect() {  # expect <name> <wanted> <got>
  if [ "$2" = "$3" ]; then ok "$1"; else bad "$1: got '$3', wanted '$2'"; fi
}
# The snapshot SNAP: P.A; P.B imports P.A; P.C imports P.B; P.D imports
# nothing; P.E imports P.X, which cannot be read; P.F is outside the
# snapshot; P.«G.H» (name ["P","G.H"]) and P.G.H (["P","G","H"]) print alike
# but are distinct modules, and P.I imports the latter.
SNAP="$WORK/snap"
mkdir -p "$SNAP/P/G" "$WORK/elsewhere/P" "$WORK/cache"
for m in A B C D; do echo "olean $m" > "$SNAP/P/$m.olean"; done
echo "olean G.H" > "$SNAP/P/G.H.olean"
echo "olean G/H" > "$SNAP/P/G/H.olean"
echo "olean I" > "$SNAP/P/I.olean"
echo "olean F" > "$WORK/elsewhere/P/F.olean"
echo "tool" > "$WORK/tool"
axioms='["propext","Quot.sound","Classical.choice"]'
deps() {  # deps <output> [<axioms>] [<lean>] [<imports of C>]
  local ax=${2:-$axioms} lean=${3:-4.0.0 abc} c_imports=${4:-'[["P","B"]]'}
  cat > "$1" <<EOF
{"roots": [["P.A",["P","A"]],["P.B",["P","B"]],["P.C",["P","C"]],["P.D",["P","D"]],
           ["P.E",["P","E"]],["P.F",["P","F"]],["P.I",["P","I"]]],
 "modules": [
  {"name": ["P","A"], "olean": "$SNAP/P/A.olean", "imports": []},
  {"name": ["P","B"], "olean": "$SNAP/P/B.olean", "imports": [["P","A"]]},
  {"name": ["P","C"], "olean": "$SNAP/P/C.olean", "imports": $c_imports},
  {"name": ["P","D"], "olean": "$SNAP/P/D.olean", "imports": []},
  {"name": ["P","E"], "olean": "$SNAP/P/E.olean", "imports": [["P","X"]]},
  {"name": ["P","X"], "error": "failed to open file"},
  {"name": ["P","F"], "olean": "$WORK/elsewhere/P/F.olean", "imports": []},
  {"name": ["P","G.H"], "olean": "$SNAP/P/G.H.olean", "imports": []},
  {"name": ["P","G","H"], "olean": "$SNAP/P/G/H.olean", "imports": []},
  {"name": ["P","I"], "olean": "$SNAP/P/I.olean", "imports": [["P","G","H"]]}],
 "allowedAxioms": $ax, "lean": "$lean"}
EOF
}
keys() {  # keys <output> [deps args...]: the keys, one "module key" per line
  local out=$1; shift
  deps "$WORK/deps.json" "$@"
  python3 -I "$CACHE_PY" keys "$WORK/deps.json" "$SNAP" 2 "$WORK/tool" > "$out.json" &&
    python3 -I -c 'import json, sys
for m, k in json.load(open(sys.argv[1]))["keys"].items(): print(m, k)' "$out.json" > "$out"
}
changed() {  # changed <before> <after>: the modules whose key differs
  join "$1" "$2" | awk '$2 != $3 { printf "%s%s", sep, $1; sep = " " } END { print "" }'
}
keys "$WORK/k0" || bad "keys"
expect "no key for an unreadable import, or one outside the snapshot" "P.E P.F" \
  "$(awk '$2 == "None" { printf "%s%s", sep, $1; sep = " " } END { print "" }' "$WORK/k0")"
keys "$WORK/k1"; expect "the keys are deterministic" "" "$(changed "$WORK/k0" "$WORK/k1")"
echo "olean A, rebuilt" > "$SNAP/P/A.olean"
keys "$WORK/k2"; expect "a change to A invalidates A, B and C" "P.A P.B P.C" "$(changed "$WORK/k1" "$WORK/k2")"
echo "server part" > "$SNAP/P/B.olean.server"
keys "$WORK/k3"; expect "a new .olean.server of B invalidates B and C" "P.B P.C" "$(changed "$WORK/k2" "$WORK/k3")"
echo "ir" > "$SNAP/P/B.ir"
keys "$WORK/k4"; expect "a new .ir of B invalidates B and C" "P.B P.C" "$(changed "$WORK/k3" "$WORK/k4")"
echo "olean D, rebuilt" > "$SNAP/P/D.olean"
keys "$WORK/k5"; expect "a change to D invalidates D only" "P.D" "$(changed "$WORK/k4" "$WORK/k5")"
echo "olean G.H, rebuilt" > "$SNAP/P/G.H.olean"
keys "$WORK/k5b"; expect "a change to P.«G.H» leaves P.I (importing P.G.H) valid" "" "$(changed "$WORK/k5" "$WORK/k5b")"
echo "olean G/H, rebuilt" > "$SNAP/P/G/H.olean"
keys "$WORK/k5c"; expect "a change to P.G.H invalidates P.I" "P.I" "$(changed "$WORK/k5b" "$WORK/k5c")"
keys "$WORK/k6" "$axioms" "4.0.0 abc" '[["P","B"],["P","D"]]'
expect "a new import of C invalidates C only" "P.C" "$(changed "$WORK/k5c" "$WORK/k6")"
keys "$WORK/k7" '["propext"]'
expect "a change to the allowed axioms invalidates all" "P.A P.B P.C P.D P.I" "$(changed "$WORK/k5c" "$WORK/k7")"
keys "$WORK/k8" "$axioms" "4.0.1 def"
expect "a change to the Lean version invalidates all" "P.A P.B P.C P.D P.I" "$(changed "$WORK/k5c" "$WORK/k8")"
echo "tool, rebuilt" > "$WORK/tool"
keys "$WORK/k9"; expect "a change to the audit tool invalidates all" "P.A P.B P.C P.D P.I" "$(changed "$WORK/k5c" "$WORK/k9")"

# The snapshot links every part a module of the graph has, and only
# those (P.«G.H» is not in the graph of any root).
deps "$WORK/deps.json"
python3 -I "$CACHE_PY" snapshot "$WORK/deps.json" "$WORK/snap2" || bad "snapshot"
expect "the snapshot links the parts of the graph's modules" \
  "P/A.olean P/B.ir P/B.olean P/B.olean.server P/C.olean P/D.olean P/F.olean P/G/H.olean P/I.olean" \
  "$(cd "$WORK/snap2" && find . -type f | sed 's|^\./||' | LC_ALL=C sort | paste -sd ' ' -)"
if [ "$SNAP/P/B.ir" -ef "$WORK/snap2/P/B.ir" ]; then ok "snapshot files are links"; else bad "snapshot link"; fi

# Storing and reusing results.
out="$WORK/out"; mkdir -p "$out"
result() {  # result <module> <rc> <output>
  printf '%s\n' "$3" > "$out/$1.out"; echo "$2" > "$out/$1.rc"
}
result P.A 0 "audit: checked 3 constants in 1 modules, 0 problems"
result P.B 1 "audit: P.B: P.B.x: depends on axiom sorryAx
audit: checked 2 constants in 1 modules, 1 problems"
printf 'audit: P.B: P.B.\r: is an axiom\n' >> "$out/P.B.out"   # a raw carriage return
result P.C 0 "uncaught exception: out of memory"                  # no summary line
result P.D 0 "audit: P.D: P.D.y: is an axiom
audit: checked 1 constants in 1 modules, 1 problems"             # rc disagrees
lookup() {  # lookup <keys>: prints "snap-todo | mirror-todo"
  python3 -I "$CACHE_PY" lookup "$WORK/cache" "$1" "$WORK/fresh" "$WORK/st" "$WORK/mt" &&
    echo "$(tr '\0' ' ' < "$WORK/st")| $(tr '\0' ' ' < "$WORK/mt")"
}
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/k9.json" "$out" P.A P.B P.C P.D P.E
expect "only completed, consistent results are stored" "P.A.json P.B.json" \
  "$(cd "$WORK/cache" && ls | sort | paste -sd ' ' -)"
mkdir -p "$WORK/fresh"
expect "lookup reuses A and B, checks the rest with a key on the snapshot" \
  "P.C P.D P.I | P.E P.F " "$(lookup "$WORK/k9.json")"
if cmp -s "$out/P.B.out" "$WORK/fresh/P.B.out" && [ "$(cat "$WORK/fresh/P.B.rc")" = 1 ]; then
  ok "a cached problem is reported again, byte for byte, with its exit status"
else bad "cached problem"; fi
echo "olean A, rebuilt again" > "$SNAP/P/A.olean"
keys "$WORK/k10"
expect "after a change to A, A and B (its dependent) are checked again" \
  "P.A P.B P.C P.D P.I | P.E P.F " "$(lookup "$WORK/k10.json")"
# An entry is used only under its own module and key.
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/k10.json" "$out" P.A P.B
cp "$WORK/cache/P.B.json" "$WORK/cache/P.A.json"
expect "an entry copied from another module is not used" \
  "P.A P.C P.D P.I | P.E P.F " "$(lookup "$WORK/k10.json")"
echo "{not json" > "$WORK/cache/P.B.json"
expect "a corrupt entry is not used" "P.A P.B P.C P.D P.I | P.E P.F " "$(lookup "$WORK/k10.json")"
# A result whose graph changed during its check is not stored; a new link
# to a file of its graph (only its change time changes) does not matter.
rm "$WORK/cache/"*.json
ln "$SNAP/P/A.olean" "$WORK/another-link"
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/k10.json" "$out" P.A P.B 2> /dev/null
expect "a new link to a graph file leaves the results storable" "P.A.json P.B.json" \
  "$(cd "$WORK/cache" && ls | sort | paste -sd ' ' -)"
rm "$WORK/cache/"*.json
echo "olean A, written during the check" > "$SNAP/P/A.olean"
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/k10.json" "$out" P.A P.B P.D 2> /dev/null
expect "a write to A during the check stores neither A nor B" "" "$(ls "$WORK/cache")"
keys "$WORK/k11"
# Pruning keeps the given modules' entries only.
python3 -I "$CACHE_PY" store "$WORK/cache" "$WORK/k11.json" "$out" P.A P.B
python3 -I "$CACHE_PY" prune "$WORK/cache" P.B P.C
expect "prune keeps the listed modules' entries" "P.B.json" "$(ls "$WORK/cache")"
exit $fail
