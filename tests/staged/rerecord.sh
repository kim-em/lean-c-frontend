#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
#
# Self-test of tests/staged/run.sh --rerecord and --rerecord-aarch64, in a
# scratch tree, with a fake frontend and a fake cross compiler (#219
# review): an entry is re-recorded with the hash a check then expects, the
# others are kept; nothing is replaced (and the run fails) for a frontend
# that cannot be launched, times out or crashes, for a file that does not
# exist or is not recorded, for another cross compiler than the header's,
# or none, for a file that no target can re-record, or without a note; a
# diagnostic exit (1) is recorded; --rerecord re-records a file on both
# targets, --rerecord-aarch64 on the second only; the merge is bytewise
# whatever the locale; and a file named twice (by absolute and by relative
# path) is recorded once. (tests/staged/selftest.sh checks the rest of
# run.sh.)
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
mkdir -p "$t/tests/staged" "$t/tests/x" "$t/bin"
cp "$HERE/run.sh" "$HERE/configs.py" "$t/tests/staged/"
# The fake frontend: its output depends on $FAKE_TAG and the file; a file
# saying CRASH dies of a signal, TIMEOUT exits as `timeout` does, DIAG
# exits 1 with a diagnostic.
cat > "$t/bin/fakecf" <<'EOS'
#!/usr/bin/env bash
f=${!#}
echo "{\"file\":\"$f\",\"tag\":\"${FAKE_TAG:-1}\",\"args\":\"$*\"}"
grep -q CRASH "$f" && kill -SEGV $$
grep -q TIMEOUT "$f" && exit 124
grep -q DIAG "$f" && { echo "error: diag" >&2; exit 1; }
exit 0
EOS
cat > "$t/bin/aarch64-linux-gnu-gcc" <<'EOS'
#!/usr/bin/env bash
[ "$1" = -dumpfullversion ] && echo "${FAKE_CC_VERSION:-15.2.0}"
EOS
chmod +x "$t/bin/fakecf" "$t/bin/aarch64-linux-gnu-gcc"
for n in B a _z crash timeout diag; do echo "int $n;" > "$t/tests/x/$n.c"; done
# (crash.c and timeout.c crash and time out only once recorded: a recording
# refuses a failed run, as a check does.)
echo DIAG >> "$t/tests/x/diag.c"
export LC_ALL=C LEAN_CFRONT="$t/bin/fakecf" AARCH64_CC="$t/bin/aarch64-linux-gnu-gcc" CFRONTEND_JOBS=2
R="$t/tests/staged/run.sh"
O="$t/tests/staged/oracle.txt" O64="$t/tests/staged/oracle-aarch64.txt"
bash "$R" --update "$t/bin/fakecf" 0000000 > /dev/null
bash "$R" --update-aarch64 "$t/bin/fakecf" 0000000 > /dev/null
bad=0
ok() { echo "ok rerecord: $1"; }
no() { echo "FAIL rerecord: $1"; bad=1; }
hash_of() { awk -v f="$2" '$1 == f { print $2 }' "$1"; }
# A re-recorded entry is what a check then expects; the others are kept.
cp "$O" "$t/before"; cp "$O64" "$t/o64.first"
FAKE_TAG=2 bash "$R" --rerecord "the note" tests/x/a.c > "$t/out" 2>&1; st=$?
FAKE_TAG=2 AARCH64_CC=none bash "$R" > "$t/check" 2>&1
if [ $st = 0 ] && [ "$(hash_of "$O" tests/x/a.c)" != "$(hash_of "$t/before" tests/x/a.c)" ] &&
   [ "$(hash_of "$O" tests/x/B.c)" = "$(hash_of "$t/before" tests/x/B.c)" ] &&
   grep -qx '# the note' "$O" && head -1 "$O" | grep -q '^# recorded by' &&
   grep -q '6 entries compared (6 files, 0 other configurations), 5 different' "$t/check" && ! grep -qx 'tests/x/a.c' "$t/check"; then
  ok "the entry named is re-recorded as a check expects it, the others are kept"
else no "the entry named is not re-recorded as expected"; cat "$t/out" "$t/check"; fi
# --rerecord re-records the file on both targets, --rerecord-aarch64 on the
# second only.
if [ "$(hash_of "$O64" tests/x/a.c)" != "$(hash_of "$t/o64.first" tests/x/a.c)" ] && grep -qx '# the note' "$O64"; then
  ok "--rerecord re-records on both targets"
else no "--rerecord does not re-record on both targets"; cat "$t/out"; fi
cp "$O" "$t/o.before"
if FAKE_TAG=8 bash "$R" --rerecord-aarch64 n tests/x/B.c > "$t/out" 2>&1 && cmp -s "$O" "$t/o.before" &&
   [ "$(hash_of "$O64" tests/x/B.c)" != "$(hash_of "$t/o64.first" tests/x/B.c)" ]; then
  ok "--rerecord-aarch64 re-records on the second target only"
else no "--rerecord-aarch64 does not re-record on the second target only"; cat "$t/out"; fi
echo CRASH >> "$t/tests/x/crash.c"; echo TIMEOUT >> "$t/tests/x/timeout.c"
# Failures replace nothing.
refused() {  # refused WHAT ENV... -- ARGS...: the run fails and the oracles are unchanged
  local what=$1; shift
  local envs=(); while [ "$1" != -- ]; do envs+=("$1"); shift; done; shift
  cp "$O" "$t/o.before"; cp "$O64" "$t/o64.before"
  if ! env "${envs[@]}" bash "$R" "$@" > "$t/out" 2>&1 && grep -q FAIL "$t/out" &&
     cmp -s "$O" "$t/o.before" && cmp -s "$O64" "$t/o64.before"; then ok "$what"
  else no "$what"; cat "$t/out"; fi
}
refused "a frontend that cannot be launched replaces nothing" LEAN_CFRONT="$t/bin/missing" -- --rerecord n tests/x/a.c
refused "a crash replaces nothing" FAKE_TAG=3 -- --rerecord n tests/x/a.c tests/x/crash.c
refused "a timeout replaces nothing" FAKE_TAG=3 -- --rerecord n tests/x/a.c tests/x/timeout.c
mv "$t/tests/x/B.c" "$t/B.c.away"
refused "a recorded file that is missing replaces nothing" FAKE_TAG=3 -- --rerecord n tests/x/a.c tests/x/B.c
mv "$t/B.c.away" "$t/tests/x/B.c"
echo "int new;" > "$t/tests/x/new.c"
refused "a file that is not recorded replaces nothing" FAKE_TAG=3 -- --rerecord n tests/x/a.c tests/x/new.c
refused "another cross compiler replaces nothing" FAKE_TAG=3 FAKE_CC_VERSION=14.1.0 -- --rerecord-aarch64 n tests/x/a.c
refused "no cross compiler replaces nothing (--rerecord-aarch64)" FAKE_TAG=3 AARCH64_CC=none -- --rerecord-aarch64 n tests/x/a.c
# (A file recorded for the second target only.)
echo "int new64;" > "$t/tests/x/new64.c"
{ grep '^#' "$O64"; { grep -v '^#' "$O64"; echo "tests/x/new64.c $(printf '0%.0s' $(seq 64))"; } | LC_ALL=C sort; } > "$t/o64.new" &&
  cat "$t/o64.new" > "$O64"
refused "a file re-recorded on no target replaces nothing" FAKE_TAG=3 FAKE_CC_VERSION=14.1.0 -- --rerecord n tests/x/new64.c
refused "no note replaces nothing" FAKE_TAG=3 -- --rerecord "" tests/x/a.c
# A diagnostic exit is a result.
if FAKE_TAG=4 bash "$R" --rerecord n tests/x/diag.c > "$t/out" 2>&1; then ok "a diagnostic exit is recorded"
else no "a diagnostic exit is not recorded"; cat "$t/out"; fi
# The cross compiler's own entries, with the header's compiler.
cp "$O64" "$t/o64.before"
if FAKE_TAG=5 bash "$R" --rerecord-aarch64 n tests/x/a.c > "$t/out" 2>&1 &&
   [ "$(hash_of "$O64" tests/x/a.c)" != "$(hash_of "$t/o64.before" tests/x/a.c)" ]; then
  ok "the second target's entry is re-recorded with the header's cross compiler"
else no "the second target's entry is not re-recorded"; cat "$t/out"; fi
# Bytewise merge in another locale (one that orders B, a and _z otherwise).
loc=$(for l in en_US en_US.utf8 en_US.UTF-8 C.utf8; do
  if locale -a 2> /dev/null | grep -qx "$l" && [ "$(printf 'B\na\n_z\n' | LC_ALL=$l sort | head -1)" != B ]; then echo "$l"; break; fi
done)
if [ -z "$loc" ]; then echo "skip rerecord: no locale that orders otherwise than C"
else
  cp "$O" "$t/o.before"
  if FAKE_TAG=6 LC_ALL=$loc bash "$R" --rerecord n tests/x/_z.c tests/x/a.c > "$t/out" 2>&1 &&
     [ "$(hash_of "$O" tests/x/_z.c)" != "$(hash_of "$t/o.before" tests/x/_z.c)" ] &&
     [ "$(hash_of "$O" tests/x/a.c)" != "$(hash_of "$t/o.before" tests/x/a.c)" ] &&
     grep -v '^#' "$O" | LC_ALL=C sort -c && [ "$(grep -vc '^#' "$O")" = "$(grep -vc '^#' "$t/o.before")" ]; then
    ok "the merge is bytewise in $loc"
  else no "the merge is not bytewise in $loc"; cat "$t/out"; fi
fi
# A file named twice is recorded once.
cp "$O" "$t/o.before"
if FAKE_TAG=7 bash "$R" --rerecord n "$t/tests/x/a.c" tests/x/a.c ./tests/x/a.c > "$t/out" 2>&1 &&
   [ "$(grep -c '^tests/x/a.c ' "$O")" = 1 ] && [ "$(grep -vc '^#' "$O")" = "$(grep -vc '^#' "$t/o.before")" ] &&
   grep -q '1 entries' "$t/out"; then
  ok "a file named twice is recorded once"
else no "a file named twice is not recorded once"; cat "$t/out"; fi
exit $bad
