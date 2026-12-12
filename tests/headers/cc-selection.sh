#!/usr/bin/env bash
# tests/headers/run.sh compares the frontend with the reference compiler CC,
# so the frontend must use CC as well (--cc="$CC"). Run it with CC naming
# the real compiler and with a `cc` on PATH that always fails: it passes
# only if no frontend invocation falls back to `cc`.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
real=$(command -v "${CC:-cc}") || { echo "FAIL: no compiler '${CC:-cc}'"; exit 1; }
STUB="$(mktemp -d)"
trap 'rm -rf "$STUB"' EXIT
printf '#!/bin/sh\necho "stub cc: not the compiler under test" >&2\nexit 1\n' > "$STUB/cc"
chmod +x "$STUB/cc"
PATH="$STUB:$PATH" CC="$real" "$ROOT/tests/headers/run.sh"
