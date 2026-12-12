#!/usr/bin/env bash
# Audit for forbidden constructs (PLAN.md, Ground rules: Proofs).
# 1. Textual: no `sorry`, `admit`, `axiom`, `@[extern]` or `@[implemented_by]`
#    in any Lean source of this repository.
# 2. Semantic: `lake exe audit` checks the axioms and attributes of every
#    compiled constant.
set -euo pipefail
cd "$(dirname "$0")/.."
pattern='\bsorry\b|\badmit\b|^\s*(private |protected |noncomputable |unsafe )*axiom\b|@\[\s*extern|implemented_by'
files=$(git ls-files '*.lean' | grep -v '^scripts/Audit/' || true)
if [ -n "$files" ] && grep -nE "$pattern" $files; then
  echo "audit: forbidden construct found (see above)"; exit 1
fi
echo "audit: textual check passed ($(echo "$files" | wc -l) files)"
lake exe audit
