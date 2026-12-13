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
lake build LeanCFrontend LeanCFrontendTests lean-cfront tests audit
lake exe audit "${modules[@]}"
