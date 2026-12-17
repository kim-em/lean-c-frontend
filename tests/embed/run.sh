#!/usr/bin/env bash
# Embedding C in Lean (PLAN.md, milestone 16; docs/INTERFACE.md, *Embedding
# C in Lean*): include_c, the pinned environment and its record, the
# freeze, and the lakefile pattern for rebuilds, on the consumer package of
# tests/embed/fixture (instantiated twice, in two checkouts at different
# paths, each requiring this checkout through Lake):
#  1. without an expected record, the build fails (pinned.record-missing),
#     and the build writes none; `lean-cfront-embed update` writes it, and
#     gives the same record in both checkouts; `check` of a manifest with
#     a toolchain root needs --sysroot;
#  2. the file, which includes headers from two roots and uses __FILE__,
#     freezes to byte-identical literals in two runs at two explicit thread
#     counts (1 and 8) and in the two checkouts, and the decoded literal
#     equals elaborateBytes on the same input, and keeps the provenance
#     of the declarations (the record's hash of each file); so it does with a plain
#     `lean` outside Lake, with no `lean` on the PATH and no LEAN_SYSROOT
#     (include_c binds the toolchain roots under the running Lean's
#     sysroot); and the consumer builds as a dependency of another package
#     (the lakefile's check runs in the consumer's directory); a file of
#     shared types (chains of typedefs 2^40 nodes deep as trees) freezes
#     to a literal of linear size, each distinct type once;
#  3. a changed byte of a header, changed line endings, and a file added
#     earlier in the search list are each reported with that file's name,
#     on the build after the change and on a second incremental build;
#  4. with the Lake artifact cache on, from a tree with no local module
#     output: the module is restored from the cache when nothing has
#     drifted, and the restore is refused after each drift (changed line
#     endings; a file added earlier in the search list). Without
#     LAKE_ARTIFACT_CACHE=true in the environment, the suite provisions a
#     cache of its own, in its temporary directory, for these builds.
# Every check runs: the suite fails unless all $EXPECTED pass.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
FIX="$ROOT/tests/embed/fixture"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0; EXPECTED=26
ok() { pass=$((pass+1)); }
bad() { echo "FAIL $*"; fail=1; }

(cd "$ROOT" && lake build lean-cfront-embed LeanCFrontendEmbed > "$WORK/build.log" 2>&1) ||
  { tail -20 "$WORK/build.log"; echo "FAIL building lean-cfront-embed"; exit 1; }
EXE="$ROOT/.lake/build/bin/lean-cfront-embed"
SYSROOT="$(cd "$ROOT" && lake env printenv LEAN_SYSROOT)"
[ -d "$SYSROOT/include/lean" ] || { echo "FAIL no Lean sysroot ('$SYSROOT')"; exit 1; }

# A checkout of the consumer at $1.
instantiate() {
  mkdir -p "$1"
  cp -r "$FIX/c" "$1/c"
  mkdir -p "$1/c/inc2" "$1/Consumer"
  cp "$FIX/Consumer/T.lean.in" "$1/Consumer/T.lean"
  cp "$FIX/Consumer/Chains.lean.in" "$1/Consumer/Chains.lean"
  sed "s|@ROOT@|$ROOT|" "$FIX/lakefile.lean.in" > "$1/lakefile.lean"
  cp "$ROOT/lean-toolchain" "$1/"
}
A="$WORK/a/consumer"
B="$WORK/b/elsewhere/deeper/consumer"
instantiate "$A"; instantiate "$B"
REC=c/embed.records/main.c.json
REC2=c/embed.records/chains.c.json

build() {  # build <dir> <log>: lake build of the consumer module
  (cd "$1" && lake build Consumer.T -v > "$2" 2>&1)
}

# 1.
if build "$A" "$WORK/a0.log"; then bad "a build without an expected record succeeds"
elif grep -q "pinned.record-missing" "$WORK/a0.log"; then ok
else bad "a build without an expected record: no pinned.record-missing"; tail -5 "$WORK/a0.log"; fi
[ -e "$A/$REC" ] && bad "the build wrote an expected record" || ok
for d in "$A" "$B"; do
  (cd "$d" && "$EXE" update --sysroot "$SYSROOT" c/embed.json main.c chains.c > /dev/null) || bad "update in $d"
done
cmp -s "$A/$REC" "$B/$REC" && cmp -s "$A/$REC2" "$B/$REC2" && ok || bad "the two checkouts' records differ"
if (cd "$A" && "$EXE" check c/embed.json > "$WORK/check.log" 2>&1); then
  bad "check without --sysroot accepts a toolchain root"
elif grep -q "toolchain root 'lean'" "$WORK/check.log"; then ok
else bad "check without --sysroot: $(cat "$WORK/check.log")"; fi

# 2.
digest() { sed -n 's/.*literal-digest \([0-9a-f]*\).*/\1/p' "$1" | head -1; }
build "$A" "$WORK/a1.log" || { bad "the build of checkout a"; tail -20 "$WORK/a1.log"; }
build "$B" "$WORK/b1.log" || { bad "the build of checkout b"; tail -20 "$WORK/b1.log"; }
# Two runs in a, at 1 and 8 threads, and one in b: lean on the module
# itself (a build may restore the module from the cache, as b's inputs are
# a's). `lake lean` leaks a file into TMPDIR on each call, so each gets
# its own.
run_lean() {  # run_lean <dir> <log> [lean args]
  local t; t=$(mktemp -d)
  (cd "$1" && TMPDIR="$t" lake lean Consumer/T.lean -- "${@:3}" > "$2" 2>&1) || bad "lean on $1/Consumer/T.lean"
  rm -rf "$t"
}
run_lean "$A" "$WORK/a2.log" --threads=1; run_lean "$A" "$WORK/a3.log" --threads=8
run_lean "$B" "$WORK/b2.log"
da=$(digest "$WORK/a2.log")
[ -n "$da" ] && [ "$(digest "$WORK/a3.log")" = "$da" ] && ok || bad "the literals of two runs at 1 and 8 threads differ"
grep -q "decoded-equals true" "$WORK/a2.log" && ok || bad "the decoded literal differs from elaborateBytes"
grep -q "provenance-frozen true" "$WORK/a2.log" && ok || bad "the literal lacks the declarations' provenance"
[ "$(digest "$WORK/b2.log")" = "$da" ] && ok || bad "the literals of the two checkouts differ"
grep -q "decoded-equals true" "$WORK/b2.log" && ok || bad "the decoded literal differs from elaborateBytes in b"
# Shared types: each distinct type once in the literal (2 x 40 typedefs of
# chains 2^40 nodes deep as trees): a few hundred thousand characters.
(cd "$A" && lake build Consumer.Chains -v > "$WORK/chains.log" 2>&1) || { bad "the build of Consumer.Chains"; tail -5 "$WORK/chains.log"; }
chars=$(sed -n 's/.*chains-literal-chars \([0-9]*\).*/\1/p' "$WORK/chains.log" | head -1)
[ -n "$chars" ] && [ "$chars" -lt 1000000 ] && ok || bad "the literal of shared types has ${chars:-no} characters"
# A plain lean, outside Lake, with no lean on the PATH and no LEAN_SYSROOT,
# given the module's setup (its imports' files, which the artifact cache
# may hold outside the build directory).
(cd "$A" && lake setup-file Consumer/T.lean > "$WORK/setup.json" 2> "$WORK/setup.log") ||
  { bad "lake setup-file"; tail -5 "$WORK/setup.log"; }
t=$(mktemp -d)
(cd "$A" && env -u LEAN_SYSROOT -u LEAN_PATH PATH=/usr/bin:/bin TMPDIR="$t" \
   "$SYSROOT/bin/lean" --setup "$WORK/setup.json" Consumer/T.lean > "$WORK/a4.log" 2>&1) ||
  { bad "plain lean outside Lake"; tail -5 "$WORK/a4.log"; }
rm -rf "$t"
[ "$(digest "$WORK/a4.log")" = "$da" ] && ok || bad "the literal of a plain lean outside Lake differs"
# The consumer as a dependency, built from another package's directory.
O="$WORK/outer"
mkdir -p "$O"
cp "$ROOT/lean-toolchain" "$O/"
printf 'import Lake\nopen Lake DSL\npackage outer\nrequire consumer from "%s"\nlean_lib Outer\n' "$A" > "$O/lakefile.lean"
echo 'import Consumer.T' > "$O/Outer.lean"
if (cd "$O" && lake build Outer > "$WORK/o.log" 2>&1); then ok
else bad "the consumer as a dependency"; grep -i error "$WORK/o.log" | head -5; fi

# 3. Each drift is reported, naming the file, on the build after it and on
# a second incremental build; undoing it builds again.
drift() {  # drift <name> <file named> <do> <undo>
  eval "$3"
  for k in 1 2; do
    if build "$A" "$WORK/d.log"; then bad "$1: build $k succeeds"
    elif grep -q "pinned.drift" "$WORK/d.log" && grep "pinned.drift" "$WORK/d.log" | grep -q "$2"; then ok
    else bad "$1: build $k does not report $2"; grep error "$WORK/d.log" | head -3; fi
  done
  eval "$4"
  build "$A" "$WORK/d.log" && ok || bad "$1: the build after undoing it fails"
}
cd "$A" || exit 1
drift "a changed byte" "inc/a.h" "sed -i 's/int a(int);/int  a(int);/' c/inc/a.h" "cp '$FIX/c/inc/a.h' c/inc/a.h"
drift "changed line endings" "src/local.h" "sed -i 's/\$/\r/' c/src/local.h" "cp '$FIX/c/src/local.h' c/src/local.h"
drift "a file earlier in the search list" "inc2/a.h" "echo 'int shadow;' > c/inc2/a.h" "rm c/inc2/a.h"
cd "$ROOT" || exit 1

# 4.
(
  if [ "${LAKE_ARTIFACT_CACHE:-}" != true ]; then
    export LAKE_ARTIFACT_CACHE=true LAKE_CACHE_DIR="$WORK/lake-cache"
    echo "note: the artifact cache checks use a cache of their own ($LAKE_CACHE_DIR)"
  fi
  cd "$B" || exit 1
  fresh() { rm -rf .lake/build; build "$B" "$WORK/c.log"; }
  # The first build fills the cache (when it is the suite's own).
  fresh || bad "the build that fills the cache"
  if fresh && grep -q "Reused Consumer.T" "$WORK/c.log" && grep -q "restored artifact from cache" "$WORK/c.log"; then ok
  else bad "the module is not restored from the cache with nothing drifted"; fi
  refused() {  # refused <name> <file named> <do> <undo>
    eval "$3"
    if fresh; then bad "$1: the module builds after the drift"
    elif grep -q "Reused Consumer.T" "$WORK/c.log"; then bad "$1: the module is restored from the cache after the drift"
    elif grep "pinned.drift" "$WORK/c.log" | grep -q "$2"; then ok
    else bad "$1: the rebuild does not report $2"; fi
    eval "$4"
    fresh && grep -q "Reused Consumer.T" "$WORK/c.log" && ok || bad "$1: not restored after undoing it"
  }
  refused "changed line endings" "src/local.h" "sed -i 's/\$/\r/' c/src/local.h" "cp '$FIX/c/src/local.h' c/src/local.h"
  refused "a file earlier in the search list" "inc2/a.h" "echo 'int shadow;' > c/inc2/a.h" "rm c/inc2/a.h"
  echo "$pass $fail" > "$WORK/cache-result"
)
read -r pass fail < "$WORK/cache-result" 2> /dev/null || bad "the artifact cache checks did not finish"

if [ $fail = 0 ] && [ "$pass" -ne "$EXPECTED" ]; then
  bad "$pass checks passed, of $EXPECTED"
fi
if [ $fail = 0 ]; then echo "embedding: $pass checks passed"; else echo "embedding: failures above"; fi
exit $fail
