#!/usr/bin/env bash
# The bijection check of issue #405 over the staged elaboration oracle's
# inputs: the outputs of two binaries (`--emit=json --diagnostics=json`,
# as tests/staged/run.sh hashes them, normalised the same way) are the same
# but for a renaming of the generated keys that preserves binding
# (tests/staged/bijection.py says exactly what is compared).
#
# Usage: bijection.sh OLD NEW DIR [ARG...]
#   runs `tests/staged/run.sh ARG...` (the check, with no ARG: the corpus
#   on both targets, the second when the cross compiler is there;
#   --realcode [PROJECT...]: the real code) once with LEAN_CFRONT=OLD and
#   once with LEAN_CFRONT=NEW, keeping every output it hashes in DIR/old
#   and DIR/new (STAGED_DUMP), and then compares each pair
#   (bijection.py --dirs). The checks' verdicts against the recorded
#   hashes are printed, not used: the comparison is between the two
#   binaries. But each run must have hashed every entry it checks: a
#   failure other than an output that differs from the recorded one (a
#   run of the frontend that failed, a recorded file missing, a project
#   that did not hash all its units, no oracle) fails, as does a run that
#   compared no file (skipped). DIR must not exist, or be empty; OLD and
#   NEW may be relative to the current directory.
# Exits 0 if every pair is the same up to such a renaming, both runs
# hashed every entry and kept the same entries, and there is one.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
[ $# -ge 3 ] || { sed -n '2,/^set /p' "$0" | sed '$d'; exit 2; }
OLD=$1 NEW=$2 DIR=$3; shift 3
for b in "$OLD" "$NEW"; do [ -f "$b" ] && [ -x "$b" ] || { echo "FAIL: $b is not an executable"; exit 1; }; done
# (run.sh runs the frontend from each file's directory.)
OLD=$(realpath -- "$OLD") && NEW=$(realpath -- "$NEW") || { echo "FAIL: cannot resolve the binaries"; exit 1; }
mkdir -p "$DIR/old" "$DIR/new" || exit 1
for d in "$DIR/old" "$DIR/new"; do [ -z "$(ls -A "$d")" ] || { echo "FAIL: $d is not empty"; exit 1; }; done
st=0
for side in old new; do
  bin=$OLD; [ $side = new ] && bin=$NEW
  echo "== $side: $bin"
  STAGED_DUMP="$DIR/$side" LEAN_CFRONT="$bin" bash "$ROOT/tests/staged/run.sh" "$@" > "$DIR/$side.log" 2>&1
  grep -v -E '^tests/' "$DIR/$side.log" | tail -6
  # Every failure but a differing output is one of the capture.
  bad=$(grep '^FAIL' "$DIR/$side.log" | grep -v ': the output differs from the pre-split elaborator.s on:$')
  if [ -n "$bad" ]; then
    echo "FAIL: the $side run did not hash every entry (see $DIR/$side.log):"; echo "$bad" | head -5; st=1
  fi
  grep -q ' entries compared (' "$DIR/$side.log" || { echo "FAIL: the $side run compared no file"; st=1; }
done
echo "== the outputs: $(ls "$DIR/old" | wc -l) of the old binary, $(ls "$DIR/new" | wc -l) of the new"
python3 -I "$ROOT/tests/staged/bijection.py" --dirs "$DIR/old" "$DIR/new" || st=1
exit $st
