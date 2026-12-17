#!/usr/bin/env bash
# Audit for forbidden constructs (PLAN.md, Ground rules: Proofs).
# 1. Textual: no `sorry`, `admit`, `axiom`, `@[extern]` or `@[implemented_by]`
#    in any Lean source of this repository.
# 2. Semantic: `lake exe audit` checks the axioms and attributes of every
#    compiled constant of every Lean module in the repository (the library,
#    the CLI, the tests and the audit itself).
set -euo pipefail
cd "$(dirname "$0")/.."
pattern='\bsorry\b|\badmit\b|^\s*(private |protected |noncomputable |unsafe )*axiom\b|@\[\s*extern|implemented_by'
# A failing git (not a repository, or one that git refuses to read, such
# as a checkout owned by another user) stops the audit: it must not audit
# an empty file list.
if ! tracked=$(git ls-files '*.lean'); then
  echo "audit: git ls-files failed (see above); the audit needs the git repository"; exit 1
fi
if [ -z "$tracked" ]; then
  echo "audit: git ls-files lists no Lean files; the audit needs the git repository"; exit 1
fi
files=$(printf '%s\n' "$tracked" | grep -v '^scripts/Audit/' || true)
if [ -n "$files" ] && grep -nE "$pattern" $files; then
  echo "audit: forbidden construct found (see above)"; exit 1
fi
echo "audit: textual check passed ($(echo "$files" | wc -l) files)"
# Every suite scripts/test.sh runs as a command must be executable in the
# repository (git mode 100755): the nightly runs a fresh checkout, where a
# script committed as 100644 fails with "Permission denied".
for f in $(awk '/^(run|full) "/ { sub(/^(run|full) "[^"]*" /, ""); print $1 }' scripts/test.sh); do
  case $f in tests/*|scripts/*) ;; *) continue;; esac
  mode=$(git ls-files -s -- "$f" | awk '{ print $1 }')
  if [ "$mode" != 100755 ]; then
    echo "audit: $f is run by scripts/test.sh but is not executable in git (mode ${mode:-untracked})"; exit 1
  fi
done
# Every tracked Lean file is a module of some Lake target. Its module name is
# its path relative to the target's srcDir (`tests` for the test library and
# runner, `scripts` for the audit, the root otherwise).
modules=()
for f in $tracked; do
  case $f in
    tests/*) m=${f#tests/};;
    scripts/*) m=${f#scripts/};;
    *) m=$f;;
  esac
  m=${m%.lean}
  modules+=("${m//\//.}")
done
# Every target root in lakefile.toml (a lean_lib's name, a lean_exe's root)
# must be among them, or (for a library with globs) prefix one of them, so a
# new target cannot escape the audit.
roots=$(awk '/^\[\[/ { lib = ($0 == "[[lean_lib]]"); next }
             lib && /^name = / { gsub(/"/, "", $3); print $3 }
             /^root = / { gsub(/"/, "", $3); print $3 }' lakefile.toml)
for r in $roots; do
  case " ${modules[*]} " in *" $r "*|*" $r."*) ;; *)
    echo "audit: target root $r is not a tracked Lean module"; exit 1;;
  esac
done
# The parallelism of the module checks below (checked before building).
jobs=${AUDIT_JOBS:-$(nproc 2> /dev/null || echo 1)}
case $jobs in ""|*[!0-9]*|0*) echo "audit: AUDIT_JOBS must be a positive integer, not '$jobs'"; exit 2;; esac
[ "$jobs" -le 8 ] || jobs=8
lake build LeanCFrontend LeanCFrontendEmbed LeanCFrontendTests lean-cfront lean-cfront-embed tests audit
# One process per module: each import of a module's environment stays mapped
# until its process exits, so auditing every module in one process needs the
# sum of their environments (over 50 GB), more than a CI runner has. The
# processes run in parallel, AUDIT_JOBS at a time (by default the number of
# processors, at most 8), and their reports are printed in module order.
out_dir=$(mktemp -d "${TMPDIR:-/tmp}/audit.XXXXXX")
trap 'rm -rf "$out_dir"' EXIT
export AUDIT_OUT="$out_dir"
# With the Lake artifact cache on, some .olean files exist only in the cache;
# scripts/cached-oleans.py mirrors the build's library directories (Lake's
# physical paths under .lake) with them, and the mirrors replace those
# directories in the search path. Without the cache the mirrors are just
# links to the build's own files.
lean_path=$(lake env printenv LEAN_PATH)
cache_dir=$(lake env printenv LAKE_CACHE_DIR || true)
here=$(pwd -P)
libs=(); rest=()
IFS=: read -r -a entries <<< "$lean_path"
for e in "${entries[@]}"; do
  case $e in "$here"/.lake/*) libs+=("$e");; *) rest+=("$e");; esac
done
mirrors=$(python3 -I scripts/cached-oleans.py "$out_dir/oleans" "$cache_dir" "${libs[@]}" | paste -sd: -)
lean_path=$mirrors
for e in "${rest[@]}"; do lean_path="$lean_path:$e"; done
export AUDIT_LEAN_PATH="$lean_path"
printf '%s\0' "${modules[@]}" | lake env xargs -0 -P "$jobs" -n 1 sh -c '
  LEAN_PATH=$AUDIT_LEAN_PATH .lake/build/bin/audit "$1" > "$AUDIT_OUT/$1.out" 2>&1; echo $? > "$AUDIT_OUT/$1.rc"' audit
total=0; problems=0; status=0
for m in "${modules[@]}"; do
  out=$(cat "$out_dir/$m.out" 2> /dev/null || true)
  [ "$(cat "$out_dir/$m.rc" 2> /dev/null)" = 0 ] || status=1
  printf '%s\n' "$out" | grep -v '^audit: checked ' || true
  line=$(printf '%s\n' "$out" | grep '^audit: checked ' | tail -1)
  n=$(printf '%s\n' "$line" | sed -E 's/^audit: checked ([0-9]+) constants.*/\1/')
  k=$(printf '%s\n' "$line" | sed -E 's/.* ([0-9]+) problems$/\1/')
  case $n$k in ""|*[!0-9]*) echo "audit: $m: no summary line"; status=1; continue;; esac
  total=$((total + n)); problems=$((problems + k))
done
echo "audit: checked $total constants in ${#modules[@]} modules, $problems problems"
[ $status -eq 0 ] && [ $problems -eq 0 ]
