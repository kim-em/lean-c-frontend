#!/usr/bin/env bash
# scripts/audit.sh fails loudly when git cannot list the tracked Lean files
# (not a repository, or a repository that git refuses to read, as a checkout
# owned by another user is in a CI container), and when it lists none,
# instead of auditing an empty file list. Only the file listing is
# exercised: the audit stops before building anything.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
git init -q "$WORK/empty"
fail=0
check() {  # check <name> <expected message> <env assignment...>
  local name=$1 want=$2; shift 2
  if env "$@" "$ROOT/scripts/audit.sh" > "$WORK/out.txt" 2>&1; then
    echo "FAIL $name: the audit passed"; fail=1
  elif ! grep -qF -- "$want" "$WORK/out.txt" || grep -qF "check passed" "$WORK/out.txt"; then
    echo "FAIL $name:"; sed 's/^/  /' "$WORK/out.txt"; fail=1
  else
    echo "ok $name"
  fi
}
check not-a-repository "audit: git ls-files failed" GIT_DIR="$WORK/none"
check no-lean-files "audit: git ls-files lists no Lean files" GIT_DIR="$WORK/empty/.git"
exit $fail
