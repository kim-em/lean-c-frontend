#!/usr/bin/env bash
# The cache of scripts/audit.sh on real artifacts (issue #426): the import
# graph that `audit --deps` lists for a module is complete, which the
# snapshot makes checkable. The audit of the module on the snapshot alone,
# which holds only the files of that graph, gives exactly the output and
# exit status of the audit on the build; had `--deps` missed an import, the
# import would fail instead. The keys then cover the module, and a change
# to one file of a transitive import (in the toolchain) changes its key.
# One module: the audit's own (it imports Lean, about 2000 modules).
set -uo pipefail
cd "$(dirname "$0")/../.."
WORK="$(mktemp -d "$(pwd -P)/.lake/audit-cache-test.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT
fail=0
ok() { echo "ok $1"; }
bad() { echo "FAIL $1"; fail=1; }
lake build audit > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; exit 1; }
mod=Audit.Main
# The search path of scripts/audit.sh: the build's library directories
# mirrored (scripts/cached-oleans.py), then the rest.
here=$(pwd -P)
libs=(); rest=()
IFS=: read -r -a entries <<< "$(lake env printenv LEAN_PATH)"
for e in "${entries[@]}"; do
  case $e in "$here"/.lake/*) libs+=("$e");; *) rest+=("$e");; esac
done
sp=$(python3 -I scripts/cached-oleans.py "$WORK/oleans" "$(lake env printenv LAKE_CACHE_DIR || true)" "${libs[@]}" | paste -sd: -)
for e in "${rest[@]}"; do sp="$sp:$e"; done
run() {  # run <search path> <args...>
  local p=$1; shift
  P=$p lake env sh -c 'LEAN_PATH=$P exec .lake/build/bin/audit "$@"' audit "$@"
}
run "$sp" --deps "$mod" > "$WORK/deps-mirror.json" || bad "audit --deps"
python3 -I scripts/audit-cache.py snapshot "$WORK/deps-mirror.json" "$WORK/snap" || bad "snapshot"
run "$WORK/snap" --deps "$mod" > "$WORK/deps.json" || bad "audit --deps on the snapshot"
python3 -I scripts/audit-cache.py keys "$WORK/deps.json" "$WORK/snap" 4 lean-toolchain > "$WORK/k1.json" || bad "keys"
if python3 -I -c 'import json, sys; sys.exit(json.load(open(sys.argv[1]))["keys"][sys.argv[2]] is None)' "$WORK/k1.json" "$mod"; then
  ok "the module's whole graph is in the snapshot ($(find "$WORK/snap" -name '*.olean' | wc -l) modules)"
else bad "the module has no key"; fi
run "$sp" "$mod" > "$WORK/mirror.out" 2>&1; rc1=$?
run "$WORK/snap" "$mod" > "$WORK/snap.out" 2>&1; rc2=$?
if [ $rc1 = $rc2 ] && cmp -s "$WORK/mirror.out" "$WORK/snap.out" && grep -q '^audit: checked ' "$WORK/snap.out"; then
  ok "the audit on the snapshot alone matches the audit on the build: $(cat "$WORK/snap.out")"
else
  bad "the audit on the snapshot differs (exit $rc1 and $rc2):"; cat "$WORK/mirror.out" "$WORK/snap.out"
fi
# A change to a transitive import in the snapshot (Init.Prelude, which every
# module imports) changes the key.
# (The snapshot's file is a hard link: replace it by a changed copy.)
cp "$WORK/snap/Init/Prelude.olean" "$WORK/prelude"
printf 'x' >> "$WORK/prelude"
mv -f "$WORK/prelude" "$WORK/snap/Init/Prelude.olean"
python3 -I scripts/audit-cache.py keys "$WORK/deps.json" "$WORK/snap" 4 lean-toolchain > "$WORK/k2.json"
key() { python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1]))["keys"][sys.argv[2]])' "$1" "$mod"; }
if [ "$(key "$WORK/k1.json")" != "$(key "$WORK/k2.json")" ]; then
  ok "a change to Init.Prelude's .olean changes the key"
else bad "the key ignores Init.Prelude"; fi
exit $fail
