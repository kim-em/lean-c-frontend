#!/usr/bin/env bash
# Checks of runprog.py, which tests/interp/run.sh runs GCC's programs with:
# the program runs with a zero core-size limit (so no core is written, and a
# piped handler such as systemd-coredump drops the dump), an abort is
# reported as signal 6, and the timeout holds, killing the program's whole
# process group with SIGKILL (a program ignoring SIGTERM, with a child).
set -uo pipefail
DIR="$(cd "$(dirname "$0")" && pwd)"
RUNPROG=(python3 -I "$DIR/runprog.py")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail=0
printf '#!/bin/sh\nulimit -c\n' > "$work/limit"; chmod +x "$work/limit"
s=$("${RUNPROG[@]}" "$work/limit" "$work/out")
if [ "$s" != "exit 0" ] || [ "$(cat "$work/out")" != 0 ]; then
  echo "FAIL runprog: the core-size limit is '$(cat "$work/out")' ($s), not 0"; fail=1
fi
printf '#!/bin/sh\necho before\nkill -ABRT $$\n' > "$work/abrt"; chmod +x "$work/abrt"
s=$("${RUNPROG[@]}" "$work/abrt" "$work/out")
if [ "$s" != "signal 6" ] || [ "$(cat "$work/out")" != before ]; then
  echo "FAIL runprog: an abort gives '$s' and stdout '$(cat "$work/out")'"; fail=1
fi
printf '#!/bin/sh\ntrap "" TERM\nsleep 300 &\nsleep 300\n' > "$work/hang"; chmod +x "$work/hang"
start=$SECONDS
s=$(RUNPROG_TIMEOUT=2 timeout 60 "${RUNPROG[@]}" "$work/hang" "$work/out")
if [ "$s" != timeout ] || [ $((SECONDS - start)) -ge 60 ]; then
  echo "FAIL runprog: a hanging program gives '$s' after $((SECONDS - start))s"; fail=1
fi
[ $fail = 0 ] && echo "runprog: core limit, abort and timeout checks pass"
exit $fail
