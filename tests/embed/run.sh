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
#     of the declarations (the record's hash of each file), and the kernel
#     decides properties of it by reduction (#253: its functions' names,
#     and WellTyped through the checker); so it does with a plain
#     `lean` outside Lake, with no `lean` on the PATH and no LEAN_SYSROOT
#     (include_c binds the toolchain roots under the running Lean's
#     sysroot); and the consumer builds as a dependency of another package
#     (the lakefile's check runs in the consumer's directory); a file of
#     shared types (chains of typedefs 2^40 nodes deep as trees) freezes
#     to a literal of linear size, each distinct type once; the literal
#     has the manifest's locator relative to the package root (#247),
#     the manifest itself, valid, whose digest the kernel proves to be the
#     record's (#463), and the primary file's bytes, those the record
#     hashes;
#  3. a changed byte of a header, changed line endings, and a file added
#     earlier in the search list are each reported with that file's name,
#     on the build after the change and on a second incremental build;
#  4. with the Lake artifact cache on, from a tree with no local module
#     output: the module is restored from the cache when nothing has
#     drifted, and the restore is refused after each drift (changed line
#     endings; a file added earlier in the search list). Without
#     LAKE_ARTIFACT_CACHE=true in the environment, the suite provisions a
#     cache of its own, in its temporary directory, for these builds;
#  5. a dependency's manifest with a machine root (#252), in a two-package
#     workspace: the dependency, a git repository whose expected record was
#     made with its author's local binding and whose lakefile replays it,
#     is built by a root package that binds the root in its own roots file
#     (cfrontend-roots.local.json), to another directory with the same
#     header, writing nothing into the dependency's checkout, and ignoring
#     a roots file above the workspace; `check` there gives the author's
#     digest; incremental builds fail, naming the root, with the roots file
#     gone and with CFRONTEND_ROOTS binding the root elsewhere, and report
#     the drift after rebinding to another header; each build after
#     undoing the change succeeds. The suite runs with CFRONTEND_ROOTS
#     empty. Every Lake workspace of the suite has its own clean checkout
#     of each of this checkout's Git dependencies at the revision its
#     lake-manifest.json pins, cloned from this checkout's without the
#     network (so no build of those workspaces fetches them), and a clone
#     from a dirty source has the pinned commit's tree only;
#  6. the frontend's header cache is exclusive (#243): with a file placed in
#     it (site-length.h), every compile through lean-cfront, with either
#     preprocessor, fails naming the file, and after its removal the
#     include is not found (the built-in route never reads the directory);
#     with one probed environment, a file added after the probe is refused
#     by the next run of the external preprocessor (cpp.frontend-headers);
#  7. the frontend root's headers on the disk (#248): `headers --out DIR`
#     writes them, into an empty directory only, with the digests that a
#     record's reads of the root have; the pinned Clang of the Lean
#     toolchain, with -nostdinc and the manifest's search list (DIR for
#     the root frontend, the toolchain's include/clang after it), compiles
#     the unit, with CPATH and C_INCLUDE_PATH cleared (set here to a
#     directory whose <stddef.h> fails), reading exactly the files the record read (its dependency
#     list, mapped to logical paths); with Clang's own headers in place of
#     the frontend's, it does not (FLT_ROUNDS is not a constant there);
#  8. `check`'s digest has each manifest's locator (#247): it changes
#     when a symbolic link above the manifest is retargeted to an identical
#     copy, and is the same in two checkouts at different paths;
#  9. inline_c (#220), in Consumer/Inline.lean with the manifest inline.json
#     at the package's root: without an expected record the build fails
#     (pinned.record-missing, naming update-inline); a build with the
#     variable that update-inline sets (naming the file) fails too and
#     writes nothing; `lake exe lean-cfront-embed update-inline` writes the
#     records, the same in both checkouts; the literals (a ⸨c| … ⸩ unit with
#     <stdint.h> from the toolchain's Clang headers and a quoted include of
#     the Lean file's directory, and a raw string literal) are the same in
#     both checkouts, have their logical names in __FILE__ and the record
#     (which has no read of the unit) and their bytes as written, decode to elaborateBytes on the same
#     input, and the kernel decides a property of one and that the frozen
#     manifest's digest is the record's (#463); a changed header is
#     a drift, on two builds, and an edit of the unit that observes the
#     same files is not; a C error is reported at its place in the Lean
#     file, by update-inline (writing no record) and by the build, in both
#     forms of literal (at inline_c after a #line directive); update-inline
#     writes nothing for a file with another error; two units outside a
#     declaration on one line get two names; two units of one
#     declaration, and a Lean file in no package root of the manifest, are
#     errors.
# 10. the predefined-macro set (#279): `predefines` is stable, sorted, and
#     the record's digest; the pinned Clang with -undef and the set starts
#     from exactly its definitions (with -U__STDC__, and in c99) and
#     compiles the unit; `check`'s text has the live set's digest; `check`
#     reports another digest and accepts a record without one; a set that
#     cannot be written, and a malformed -D, are refused.
# 11. the minimal <math.h> (#296): lean.h, with -DNDEBUG, under
#     lean-ffi-proofs' profile (gnu17, reject bit-field-type, the
#     elementwise builtins off, the toolchain's include as the system root
#     `lean`, the host's C headers as the machine root `usr`) with
#     "minimalMath":true, is updated and frozen by include_c: the frozen
#     AST has no FENV pragma and no pragma in a body, the frontend's
#     functions are those of isnan and signbit, lean.h's float minimum and
#     maximum are defined, and the literal equals elaborateBytes; the
#     record's manifest and predefined-set digests differ from those of the
#     same manifest without the member, whose sets differ by the one
#     #define of __LEAN_C_FRONTEND_MINIMAL_MATH__; `headers --minimal-math
#     --out` writes the root's minimal headers, whose math.h has the digest
#     of the record's read of it; the pinned Clang with -undef, the set,
#     those headers and their features header (so that lean.h sees no
#     elementwise builtin), and the host's multiarch include directory when
#     there is one (also the machine root `arch`), compiles the unit, and
#     its preprocessed text has no FENV pragma and no __builtin_inf, and has
#     the minimal isnan.
# 12. units on a header program (#409): `c_header` in the module
#     Consumer/OnHeaderHdr.lean freezes the header program hdr_p.c (which
#     only includes pair.h of the root inc) and its summary, and the kernel
#     proves its HeaderOK there; in Consumer/OnHeader.lean, which imports
#     it (so from its .olean), `include_c … extending` freezes the units
#     use_1.c and use_2.c (positions count bytes of each file's own text,
#     #402, so any primary file name does) as the header program's program extended by their
#     tails, in literals smaller than the header program's; bad_s.c (which
#     adds a struct), bad_d.c (which defines the header's `ext`), bad_t.c
#     (a thread-local object) and bad_w.c (an undefined weak function) are
#     frozen whole, each with a warning that says why, and the units on the
#     header program have none; every value as emitted is what `include_c`
#     without `extending` freezes, its program elaborateBytes on the same
#     input; the kernel proves WellTyped of each unit from the header's
#     HeaderOK, the unit's tail facts and its own chunks
#     (Check.wellTyped_extend), and that a unit's frozen manifest (#463)
#     has the record's digest, with no axiom beyond the standard ones; and
#     the literals are the same in both checkouts.
# Every check runs: the suite fails unless all $EXPECTED pass.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
FIX="$ROOT/tests/embed/fixture"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0; EXPECTED=109
export CFRONTEND_ROOTS=
ok() { pass=$((pass+1)); }
bad() { echo "FAIL $*"; fail=1; }

(cd "$ROOT" && lake build lean-cfront lean-cfront-embed LeanCFrontendEmbed > "$WORK/build.log" 2>&1) ||
  { tail -20 "$WORK/build.log"; echo "FAIL building lean-cfront-embed"; exit 1; }
EXE="$ROOT/.lake/build/bin/lean-cfront-embed"
SYSROOT="$(cd "$ROOT" && lake env printenv LEAN_SYSROOT)"
[ -d "$SYSROOT/include/lean" ] || { echo "FAIL no Lean sysroot ('$SYSROOT')"; exit 1; }

# This checkout's Git dependencies (hardwarefloat), "name rev url" per
# line, from its lake-manifest.json. Every Lake workspace of the suite (a,
# b, outer, top) starts with a checkout of each at the pinned revision,
# cloned without the network from this checkout's repository of it (which
# the build above provisioned): Lake, finding each at the revision the
# manifests pin, does not fetch it, so once this checkout's toolchain and
# Git dependencies are in place those four workspaces need no network, and
# a failed fetch from GitHub cannot fail them (nightly run 50349699687:
# four builds failed fetching hardwarefloat during GitHub's Git incident of
# 2026-12-18). The build above may itself fetch them, or the toolchain, on
# a fresh checkout; top's fetch of the suite's own `dep` is from a local
# path. Each clone is a repository of its own (whatever the source's layout:
# a symbolic link, a linked worktree) whose tree is the pinned commit's,
# without the source's local changes, untracked files or build directory;
# the checks after section 5 confirm that each workspace's checkout is at
# the pinned revision and clean, and that a dirty source does not leak.
GITDEPS=$(python3 -I -c '
import json, sys
for p in json.load(open(sys.argv[1]))["packages"]:
    if p["type"] == "git": print(p["name"], p["rev"], p["url"])' "$ROOT/lake-manifest.json")
[ -n "$GITDEPS" ] || { echo "FAIL no Git dependencies in $ROOT/lake-manifest.json"; exit 1; }
clone_at() {  # clone_at <source checkout> <destination> <rev> <url>
  local src
  src=$(git -C "$1" rev-parse --path-format=absolute --git-common-dir 2> /dev/null) &&
    src=$(realpath "$src") || return 1
  git clone -q --no-checkout --no-hardlinks "$src" "$2" 2> /dev/null || return 1
  # As Lake's own checkout of it: a partial clone (tree:0) of the manifest's URL.
  git -C "$2" config remote.origin.url "$4" && git -C "$2" config remote.origin.promisor true &&
    git -C "$2" config remote.origin.partialclonefilter tree:0 &&
    git -C "$2" checkout -q --detach "$3" -- 2> /dev/null
}
seed() {  # seed <workspace>: checkouts of this checkout's Git dependencies
  local n rev url
  mkdir -p "$1/.lake/packages"
  while read -r n rev url; do
    clone_at "$ROOT/.lake/packages/$n" "$1/.lake/packages/$n" "$rev" "$url" ||
      { echo "FAIL a clone of $ROOT/.lake/packages/$n at $rev in $1"; exit 1; }
  done <<< "$GITDEPS"
}

# A checkout of the consumer at $1.
instantiate() {
  mkdir -p "$1"
  cp -r "$FIX/c" "$1/c"
  mkdir -p "$1/c/inc2" "$1/Consumer"
  cp "$FIX/Consumer/T.lean.in" "$1/Consumer/T.lean"
  cp "$FIX/Consumer/Chains.lean.in" "$1/Consumer/Chains.lean"
  cp "$FIX/Consumer/Inline.lean.in" "$1/Consumer/Inline.lean"
  cp "$FIX/Consumer/inline.h" "$1/Consumer/inline.h"
  cp "$FIX/inline.json" "$1/inline.json"
  sed "s|@ROOT@|$ROOT|" "$FIX/lakefile.lean.in" > "$1/lakefile.lean"
  cp "$ROOT/lean-toolchain" "$1/"
  seed "$1"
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
grep -q "source-frozen true" "$WORK/a2.log" && ok || bad "the literal's source is not the primary file's bytes"
grep -q "kernel-decided true" "$WORK/a2.log" && ok || bad "decide +kernel on the literal (WellTyped) failed or used another axiom"
[ "$(digest "$WORK/b2.log")" = "$da" ] && ok || bad "the literals of the two checkouts differ"
grep -q "decoded-equals true" "$WORK/b2.log" && ok || bad "the decoded literal differs from elaborateBytes in b"
# The manifest's locator (#247), relative to each checkout's package root.
grep -q "manifest-path c/embed.json" "$WORK/a2.log" && grep -q "manifest-path c/embed.json" "$WORK/b2.log" && ok ||
  bad "the literal's manifest locator is not c/embed.json in both checkouts"
# The frozen manifest (#463): the one on the disk, valid, with the
# record's digest, which the kernel computes.
grep -q "manifest-frozen true" "$WORK/a2.log" && grep -q "manifest-frozen true" "$WORK/b2.log" && ok ||
  bad "the literal's frozen manifest is not the manifest, or its digest is not the record's (by the kernel)"
# Shared types: each distinct type once in the literal (2 x 40 typedefs of
# chains 2^40 nodes deep as trees): a few hundred thousand characters.
# (lean on the module: a build that restores it from the artifact cache
# does not replay its messages.)
t=$(mktemp -d)
(cd "$A" && TMPDIR="$t" lake lean Consumer/Chains.lean > "$WORK/chains.log" 2>&1) ||
  { bad "lean on Consumer/Chains.lean"; tail -5 "$WORK/chains.log"; }
rm -rf "$t"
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
seed "$O"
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

# 5. The dependency, with the machine root `fixmach`, its header in
# machine-a for its author and in machine-b for the root package; machine-c
# has another header. Its lakefile has the pattern's replay of the records
# (`check`, in the dependency's directory), so a change of binding reaches
# Lake's up-to-date decision.
D="$WORK/dep"; T="$WORK/top"
for mdir in machine-a machine-b machine-c; do mkdir -p "$WORK/$mdir/include"; done
echo '#define M 7' > "$WORK/machine-a/include/m.h"; echo '#define M 7' > "$WORK/machine-b/include/m.h"
echo '#define M 8' > "$WORK/machine-c/include/m.h"
mkdir -p "$D/c/src" "$D/Dep" "$T"
cp "$ROOT/lean-toolchain" "$D/"; cp "$ROOT/lean-toolchain" "$T/"
seed "$T"
cat > "$D/lakefile.lean" <<EOF
import Lake
open Lake DSL
package dep
require LeanCFrontend from "$ROOT"
target cRecords : Unit := do
  let some exe ← findLeanExe? \`«lean-cfront-embed» | error "lean-cfront-embed not found"
  let job ← exe.exe.fetch
  let dir : System.FilePath := __dir__
  job.mapM fun path => do
    let out ← captureProc { cmd := path.toString, args := #["check", "c/lean.json"], cwd := dir }
    setTrace (.ofHash (pureHash out) "cfrontend records")
lean_lib Dep where
  extraDepTargets := #[\`cRecords]
EOF
cat > "$D/c/lean.json" <<'EOF'
{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"gnu17",
 "roots":[{"name":"src","package":"src","search":false},{"name":"frontend"},{"name":"fixmach","system":true}],
 "source":"src"}
EOF
printf '#include <m.h>\nint v = M;\n' > "$D/c/src/main.c"
printf 'import LeanCFrontendEmbed\ndef lit : LeanCFrontend.Embed.Included := include_c "main.c" using "../c/lean.json"\n' > "$D/Dep/T.lean"
printf '/.lake\n*.local.json\n' > "$D/.gitignore"
printf '{"format":"cfrontend/roots","version":1,"roots":{"fixmach":"%s"}}\n' "$WORK/machine-a/include" > "$D/c/lean.local.json"
(cd "$D" && "$EXE" update c/lean.json main.c > "$WORK/dep-update.log" 2>&1) || { bad "update in the dependency"; cat "$WORK/dep-update.log"; }
dep_digest=$(cd "$D" && "$EXE" check c/lean.json 2> "$WORK/dep-check.log")
(cd "$D" && git init -q && git add -A && git -c user.name=t -c user.email=t@t commit -qm dep) || bad "the dependency's commit"
REV=$(git -C "$D" rev-parse HEAD)
printf 'import Lake\nopen Lake DSL\npackage top\nrequire dep from git "%s" @ "%s"\nlean_lib Top\n' "$D" "$REV" > "$T/lakefile.lean"
echo 'import Dep.T' > "$T/Top.lean"
roots() {  # roots <file> <dir>: a roots file binding fixmach to <dir>
  printf '{"format":"cfrontend/roots","version":1,"roots":{"fixmach":"%s"}}\n' "$2" > "$1"
}
# The root package's roots file, relative to its own directory; one above
# the workspace, which is not looked at.
roots "$T/cfrontend-roots.local.json" ../machine-b/include
roots "$WORK/cfrontend-roots.local.json" machine-c/include
top_build() { (cd "$T" && lake build Top > "$1" 2>&1); }
if top_build "$WORK/t.log"; then ok
else bad "the root package's build of the dependency"; grep -i error "$WORK/t.log" | head -5; fi
P="$T/.lake/packages/dep"
if [ -d "$P/c" ] && [ -z "$(git -C "$P" status --porcelain)" ] && [ -z "$(find "$P" -name '*.local.json')" ]; then ok
else bad "the dependency's checkout was written to"; git -C "$P" status --porcelain | head -5; fi
t_digest=$(cd "$P" && "$EXE" check c/lean.json 2> "$WORK/t-check.log")
[ -n "$dep_digest" ] && [ "$t_digest" = "$dep_digest" ] && [ ! -s "$WORK/t-check.log" ] && ok ||
  { bad "check in the dependency's checkout: '$t_digest', not '$dep_digest'"; head -5 "$WORK/t-check.log"; }
# Incremental builds of the root package after each change of binding.
mv "$T/cfrontend-roots.local.json" "$WORK/roots.saved"
if top_build "$WORK/t2.log"; then bad "the build succeeds with the machine root bound nowhere"
elif grep -q "the root 'fixmach' has no directory in the local binding of this machine" "$WORK/t2.log" &&
     grep -q "$(cd "$T" && pwd -P)/cfrontend-roots.local.json" "$WORK/t2.log"; then ok
else bad "a machine root bound nowhere: $(grep -i error "$WORK/t2.log" | head -3)"; fi
mv "$WORK/roots.saved" "$T/cfrontend-roots.local.json"
top_build "$WORK/t3.log" && ok || { bad "the build after restoring the roots file"; grep -i error "$WORK/t3.log" | head -3; }
# The machine's roots file (CFRONTEND_ROOTS) binding the root elsewhere.
roots "$WORK/machine-roots.json" machine-a/include
TR=$(cd "$T" && pwd -P)
if (export CFRONTEND_ROOTS="$WORK/machine-roots.json"; top_build "$WORK/t4.log"); then
  bad "the build succeeds with the machine root bound twice"
elif grep -qF "the binding of the root 'fixmach' is ambiguous: $TR/cfrontend-roots.local.json binds it to '$TR/../machine-b/include'" "$WORK/t4.log" &&
     grep -qF "and $WORK/machine-roots.json to '$WORK/machine-a/include'" "$WORK/t4.log"; then ok
else bad "an ambiguous machine root: $(grep -i error "$WORK/t4.log" | head -3)"; fi
# Rebound to a directory with another header: the drift is reported.
roots "$T/cfrontend-roots.local.json" ../machine-c/include
if top_build "$WORK/t5.log"; then bad "the build succeeds after rebinding to another header"
elif grep "pinned.drift" "$WORK/t5.log" | grep -q "fixmach/m.h"; then ok
else bad "rebinding to another header: $(grep -i error "$WORK/t5.log" | head -3)"; fi
roots "$T/cfrontend-roots.local.json" ../machine-b/include
top_build "$WORK/t6.log" && ok || { bad "the build after rebinding back"; grep -i error "$WORK/t6.log" | head -3; }
# Each workspace's Git dependencies: repositories of their own, at the
# revisions this checkout's manifest pins, with no local change and no
# untracked file (outside the build directory, which .gitignore covers).
pins=ok
for w in "$A" "$B" "$O" "$T"; do
  while read -r n rev _; do
    d="$w/.lake/packages/$n"
    got=$(git -C "$d" rev-parse HEAD 2> /dev/null)
    [ "$got" = "$rev" ] || { pins=bad; echo "FAIL $d is at '$got', not $rev"; }
    [ ! -L "$d" ] && [ -d "$d/.git" ] && [ ! -L "$d/.git" ] || { pins=bad; echo "FAIL $d is not a repository of its own"; }
    [ -z "$(git -C "$d" status --porcelain 2> /dev/null)" ] || { pins=bad; echo "FAIL $d has local changes"; }
  done <<< "$GITDEPS"
done
[ $pins = ok ] && ok || bad "a workspace's Git dependency is not a clean checkout at the pinned revision"
# A dirty source does not leak: from a linked worktree, reached through a
# symbolic link, with a changed tracked file and an untracked one, the
# clone has the pinned commit's tree only, and its own repository.
read -r n rev url <<< "$(head -1 <<< "$GITDEPS")"
S="$WORK/dirty-src"
if clone_at "$ROOT/.lake/packages/$n" "$S/repo" "$rev" "$url" &&
   git -C "$S/repo" worktree add -q --detach "$S/wt" "$rev" 2> /dev/null && ln -s wt "$S/link" &&
   echo '# a local change' >> "$S/wt/lakefile.toml" && echo 'untracked' > "$S/wt/Untracked.lean" &&
   clone_at "$S/link" "$WORK/dirty-dst" "$rev" "$url"; then
  if [ "$(git -C "$WORK/dirty-dst" rev-parse HEAD)" = "$rev" ] && [ ! -e "$WORK/dirty-dst/Untracked.lean" ] &&
     git -C "$WORK/dirty-dst" show "$rev:lakefile.toml" | cmp -s - "$WORK/dirty-dst/lakefile.toml" &&
     [ -z "$(git -C "$WORK/dirty-dst" status --porcelain)" ] && [ -d "$WORK/dirty-dst/.git" ] &&
     [ "$(git -C "$WORK/dirty-dst" rev-parse --path-format=absolute --git-common-dir)" = "$(cd "$WORK/dirty-dst/.git" && pwd -P)" ]; then ok
  else bad "a clone from a dirty source has its changes or shares its repository"; fi
else bad "the clone from a dirty source (a linked worktree through a symbolic link)"; fi

# 6. The header cache (#243), in a cache home of the suite's own.
CF="$ROOT/.lake/build/bin/lean-cfront"
printf '#include <site-length.h>\nint n = SITE;\n' > "$WORK/site.c"
XDG_CACHE_HOME="$WORK/xdg" "$CF" "$WORK/site.c" > /dev/null 2>&1
hdir=$(ls -d "$WORK"/xdg/cfrontend/include-* 2> /dev/null | grep -v '\.tmp$' | head -1)
if [ -d "$hdir" ]; then
  echo '#define SITE sizeof __FILE__' > "$hdir/site-length.h"
  for cpp in internal external; do
    if XDG_CACHE_HOME="$WORK/xdg" "$CF" --cpp=$cpp "$WORK/site.c" > "$WORK/site.log" 2>&1; then
      bad "a file placed in the header cache is included (--cpp=$cpp)"
    elif grep -q "cpp.probe" "$WORK/site.log" && grep -q "'site-length.h'" "$WORK/site.log"; then ok
    else bad "a file placed in the header cache (--cpp=$cpp): $(cat "$WORK/site.log")"; fi
  done
  rm "$hdir/site-length.h"
  if XDG_CACHE_HOME="$WORK/xdg" "$CF" --cpp=internal "$WORK/site.c" > "$WORK/site.log" 2>&1; then
    bad "site-length.h is found after its removal"
  elif grep -q "cpp.include-not-found" "$WORK/site.log"; then ok
  else bad "after the removal: $(cat "$WORK/site.log")"; fi
  # One probed environment, several runs: a file added after the probe is
  # refused by the next run (cpp.frontend-headers), not found.
  printf '#include <stddef.h>\nint n;\n' > "$WORK/plain.c"
  cp "$FIX/HeaderRun.lean.in" "$WORK/HeaderRun.lean"
  t=$(mktemp -d)
  (cd "$ROOT" && XDG_CACHE_HOME="$WORK/xdg" CFRONTEND_TEST_SOURCE="$WORK/plain.c" TMPDIR="$t" lake lean "$WORK/HeaderRun.lean") > "$WORK/hrun.log" 2>&1
  rm -rf "$t"
  if grep -qx "before true \[\]" "$WORK/hrun.log" && grep -qx "added false \[cpp.frontend-headers\]" "$WORK/hrun.log" &&
     grep -qx "removed true \[\]" "$WORK/hrun.log"; then ok
  else bad "a file added after the probe: $(cat "$WORK/hrun.log")"; fi
else bad "no header cache directory in $WORK/xdg"; fi

# 7. The frontend root on the disk (#248), with the pinned Clang.
H="$WORK/hdr"
mkdir -p "$H/c/src"
cat > "$H/c/h.json" <<'EOF'
{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"gnu17",
 "roots":[{"name":"src","package":"src","search":false},{"name":"frontend"},
          {"name":"clang","system":true,"toolchain":"include/clang"}],
 "source":"src"}
EOF
cat > "$H/c/src/unit.c" <<'EOF'
#include <stddef.h>
#include <stdarg.h>
#include <float.h>
#include <limits.h>
_Static_assert(FLT_ROUNDS == 1, "the frontend's float.h");
size_t sum(int n, ...) {
  va_list ap; va_start(ap, n);
  size_t s = 0;
  for (int i = 0; i < n; i++) s += (size_t)va_arg(ap, int);
  va_end(ap);
  return s + CHAR_BIT + offsetof(struct { char c; int i; }, i);
}
EOF
(cd "$H" && "$EXE" update --sysroot "$SYSROOT" c/h.json unit.c > /dev/null) || bad "update of the unit of section 7"
(cd "$H" && "$EXE" headers --out fe > "$WORK/sums") || bad "headers --out"
CLANG="$SYSROOT/bin/clang"
# CPATH and C_INCLUDE_PATH reach the compiler despite -nostdinc, so the
# command clears them; here they name a directory whose <stddef.h> fails.
mkdir -p "$WORK/shadow"
echo '#error "an ambient include path reached the compiler"' > "$WORK/shadow/stddef.h"
export CPATH="$WORK/shadow" C_INCLUDE_PATH="$WORK/shadow"
cc_pinned() { env -u CPATH -u C_INCLUDE_PATH -u CPLUS_INCLUDE_PATH -u OBJC_INCLUDE_PATH "$CLANG" "$@"; }
if [ -x "$CLANG" ]; then
  # The digests: those printed are the files', and each read of the root
  # in the record has its file's.
  (cd "$H/fe" && sha256sum -c --quiet "$WORK/sums") && ok || bad "the digests printed are not the files'"
  python3 -I - "$H/c/h.records/unit.c.json" "$H/fe" <<'PY' && ok || bad "the record's reads of the root differ from the files written"
import hashlib, json, os, posixpath, sys
rec = json.load(open(sys.argv[1]))
reads = [e for e in rec["events"] if "read" in e and e["read"].startswith("frontend/")]
assert reads, "no read of the root"
for e in reads:
    n = posixpath.normpath(e["read"][len("frontend/"):])
    with open(os.path.join(sys.argv[2], n), "rb") as f:
        assert hashlib.sha256(f.read()).hexdigest() == e["sha256"], n
PY
  if (cd "$H" && cc_pinned -std=gnu17 -nostdinc -isystem fe -isystem "$SYSROOT/include/clang" \
        -c c/src/unit.c -o unit.o -MD -MF unit.d 2> "$WORK/clang.log"); then ok
  else bad "the pinned Clang on the materialised headers"; cat "$WORK/clang.log"; fi
  # Clang's dependency list, as logical paths, is the set of files the
  # record read.
  python3 -I - "$H/c/h.records/unit.c.json" "$H/unit.d" "$SYSROOT/include/clang" <<'PY' && ok || bad "Clang read other files than the record"
import json, posixpath, sys
rec = json.load(open(sys.argv[1]))
want = {posixpath.normpath(e["read"]) for e in rec["events"] if "read" in e}
deps = open(sys.argv[2]).read().replace("\\\n", " ").split(":", 1)[1].split()
roots = [("fe/", "frontend/"), (sys.argv[3].rstrip("/") + "/", "clang/"), ("c/src/", "src/")]
got = set()
for d in deps:
    for pre, root in roots:
        if d.startswith(pre):
            got.add(root + d[len(pre):])
            break
    else:
        sys.exit("a file in no root: " + d)
if got != want:
    sys.exit("only clang: %s; only the record: %s" % (sorted(got - want), sorted(want - got)))
PY
  if (cd "$H" && cc_pinned -std=gnu17 -nostdinc -isystem "$SYSROOT/include/clang" \
        -c c/src/unit.c -o other.o > /dev/null 2>&1); then
    bad "the unit compiles with Clang's own headers in place of the frontend's"
  else ok; fi
else bad "no Clang in the Lean toolchain ($CLANG)"; fi
unset CPATH C_INCLUDE_PATH
mkdir -p "$WORK/nonempty"; touch "$WORK/nonempty/x.h"
if "$EXE" headers --out "$WORK/nonempty" > /dev/null 2>&1; then bad "headers --out into a nonempty directory"
else ok; fi

# 8. The manifest's locator in `check`'s digest (#247): retargeting a
# symbolic link above the manifest to an identical copy changes the digest,
# which is the same in two checkouts at different paths.
L="$WORK/loc/pkg"
mkdir -p "$L/c1/src"
touch "$L/lakefile.toml"
printf '{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"gnu17","roots":[{"name":"src","package":"src","search":false},{"name":"frontend"}],"source":"src"}\n' > "$L/c1/m.json"
echo 'int f;' > "$L/c1/src/f.c"
# The package has no lean-toolchain, so the sysroot is passed: a `lean` run
# here would need elan's default toolchain, which CI does not configure.
(cd "$L" && "$EXE" update --sysroot "$SYSROOT" c1/m.json f.c > /dev/null) || bad "update of the locator's package"
cp -r "$L/c1" "$L/c2"
ln -s c1 "$L/c"
d1=$(cd "$L" && "$EXE" check c/m.json 2> /dev/null)
cp -a "$WORK/loc" "$WORK/loc-elsewhere"
d1b=$(cd "$WORK/loc-elsewhere/pkg" && "$EXE" check c/m.json 2> /dev/null)
ln -sfn c2 "$L/c"
d2=$(cd "$L" && "$EXE" check c/m.json 2> /dev/null)
[ -n "$d1" ] && [ "$d1" = "$d1b" ] && ok || bad "check's digest differs between two checkouts ('$d1', '$d1b')"
[ -n "$d2" ] && [ "$d1" != "$d2" ] && ok || bad "retargeting the manifest's directory leaves check's digest unchanged"

# 9. inline_c (#220).
build_inl() {  # build_inl <dir> <log> [module]: lake build of an inline module
  (cd "$1" && lake build "${3:-Consumer.Inline}" > "$2" 2>&1)
}
lean_inl() {  # lean_inl <dir> <log> <file>: lean on a file, with its own TMPDIR
  local t rc; t=$(mktemp -d)
  (cd "$1" && TMPDIR="$t" lake lean "$3" > "$2" 2>&1); rc=$?
  rm -rf "$t"; return $rc
}
IREC=inline.inline-records/Consumer/Inline.unit.c.json
if build_inl "$A" "$WORK/i0.log"; then bad "an inline unit without an expected record builds"
elif grep -q "pinned.record-missing" "$WORK/i0.log" && grep -q "lean-cfront-embed update-inline" "$WORK/i0.log"; then ok
else bad "an inline unit without an expected record: $(grep -i error "$WORK/i0.log" | head -3)"; fi
# The variable update-inline sets, naming the file, in a build: the build
# fails with the report, and nothing is written.
if (export CFRONTEND_INLINE_REPORT="$(cd "$A" && pwd -P)/Consumer/Inline.lean"; build_inl "$A" "$WORK/i1.log"); then
  bad "a build with CFRONTEND_INLINE_REPORT succeeds"
elif grep -q "the record for update-inline, not elaborated" "$WORK/i1.log" && [ ! -e "$A/inline.inline-records" ]; then ok
else bad "a build with CFRONTEND_INLINE_REPORT: $(grep -i error "$WORK/i1.log" | head -3)"; fi
for d in "$A" "$B"; do
  (cd "$d" && lake exe lean-cfront-embed update-inline Consumer/Inline.lean > "$WORK/iu.log" 2>&1) ||
    { bad "update-inline in $d"; tail -5 "$WORK/iu.log"; }
done
[ -s "$A/$IREC" ] && cmp -s "$A/$IREC" "$B/$IREC" &&
  cmp -s "$A/inline.inline-records/Consumer/Inline.raw.c.json" "$B/inline.inline-records/Consumer/Inline.raw.c.json" &&
  ok || bad "the inline units' records of the two checkouts differ"
build_inl "$A" "$WORK/i2.log" && build_inl "$B" "$WORK/i3.log" && ok ||
  { bad "the builds of the inline units"; grep -i error "$WORK/i2.log" "$WORK/i3.log" | head -5; }
lean_inl "$A" "$WORK/i4.log" Consumer/Inline.lean || bad "lean on a's Consumer/Inline.lean"
lean_inl "$B" "$WORK/i5.log" Consumer/Inline.lean || bad "lean on b's Consumer/Inline.lean"
idig() { grep "inline-digest" "$1" | sed 's/.*inline-digest //' | sort; }
[ "$(idig "$WORK/i4.log" | wc -l)" = 2 ] && [ "$(idig "$WORK/i4.log")" = "$(idig "$WORK/i5.log")" ] && ok ||
  bad "the inline units' literals of the two checkouts differ"
grep -q "inline-main Consumer/Inline.unit.c Consumer/Inline.raw.c" "$WORK/i4.log" && ok || bad "the inline units' logical names"
for k in file quoted stdint no-primary-read source decoded-equals kernel-decided manifest; do
  grep -q "inline-$k true" "$WORK/i4.log" && ok || bad "inline-$k: $(grep "inline-$k" "$WORK/i4.log")"
done
cd "$A" || exit 1
# A changed header: a drift, on the build after it and on a second one.
echo '#define K  3' > Consumer/inline.h
for k in 1 2; do
  if build_inl "$A" "$WORK/id.log"; then bad "a changed header of an inline unit: build $k succeeds"
  elif grep "pinned.drift" "$WORK/id.log" | grep -q "Consumer/inline.h"; then ok
  else bad "a changed header of an inline unit: build $k: $(grep -i error "$WORK/id.log" | head -3)"; fi
done
cp "$FIX/Consumer/inline.h" Consumer/inline.h
build_inl "$A" "$WORK/id.log" && ok || bad "the build after undoing the header's change"
# An edit of the unit that observes the same files needs no update.
sed -i 's/return x + x + K;/return K + x + x;/' Consumer/Inline.lean
build_inl "$A" "$WORK/id.log" && ok ||
  { bad "an edit of an inline unit's text that observes the same files"; grep -i error "$WORK/id.log" | head -3; }
# C errors, at their place in the Lean file (lines 3 and 6, column 21).
cat > Consumer/Bad.lean <<'LEAN'
import LeanCFrontendEmbed
def bad : LeanCFrontend.Embed.Included := inline_c ⸨c|
int f(void) { return zz; }
⸩ using "../inline.json"
def badRaw : LeanCFrontend.Embed.Included := inline_c r#"
int g(void) { return yy; }
"# using "../inline.json"
def badLine : LeanCFrontend.Embed.Included := inline_c ⸨c|
#line 1
int h(void) { return ww; }
⸩ using "../inline.json"
LEAN
cerr() {  # cerr <log>: the C errors at their places; after #line, at inline_c
  grep -q "Bad.lean:3:21: error: inline_c: Consumer/Bad.bad.c:2:22: error: .*zz.*\[expr.undeclared\]" "$1" &&
    grep -q "Bad.lean:6:21: error: inline_c: Consumer/Bad.badRaw.c:2:22: error: .*yy.*\[expr.undeclared\]" "$1" &&
    grep -q "Bad.lean:8:46: error: inline_c: Consumer/Bad.badLine.c:1:22: error: .*ww.*\[expr.undeclared\]" "$1"
}
if lake exe lean-cfront-embed update-inline Consumer/Bad.lean > "$WORK/ib.log" 2>&1; then
  bad "update-inline of units with C errors succeeds"
elif cerr "$WORK/ib.log" && [ ! -e inline.inline-records/Consumer/Bad.bad.c.json ]; then ok
else bad "update-inline of units with C errors: $(head -5 "$WORK/ib.log")"; fi
sed -i 's/return zz;/return 0;/; s/return yy;/return 1;/; s/return ww;/return 2;/' Consumer/Bad.lean
lake exe lean-cfront-embed update-inline Consumer/Bad.lean > "$WORK/ib.log" 2>&1 &&
  [ -e inline.inline-records/Consumer/Bad.bad.c.json ] && ok || { bad "update-inline of Consumer/Bad.lean"; head -5 "$WORK/ib.log"; }
sed -i 's/return 0;/return zz;/; s/return 1;/return yy;/; s/return 2;/return ww;/' Consumer/Bad.lean
if lean_inl "$A" "$WORK/ib.log" Consumer/Bad.lean; then bad "units with C errors elaborate"
elif cerr "$WORK/ib.log"; then ok
else bad "C errors of inline units: $(head -5 "$WORK/ib.log")"; fi
rm -f Consumer/Bad.lean inline.inline-records/Consumer/Bad.*
# Another error after a unit that reports its record: update-inline fails
# and writes nothing.
cat > Consumer/Partial.lean <<'LEAN'
import LeanCFrontendEmbed
def good : LeanCFrontend.Embed.Included := inline_c ⸨c|int g;⸩ using "../inline.json"
def broken : LeanCFrontend.Embed.Included := inline_c ⸨c|int b;
LEAN
if lake exe lean-cfront-embed update-inline Consumer/Partial.lean > "$WORK/ip.log" 2>&1; then
  bad "update-inline of a file with a parse error succeeds"
elif grep -q "not closed" "$WORK/ip.log" && [ ! -e inline.inline-records/Consumer/Partial.good.c.json ]; then ok
else bad "update-inline of a file with a parse error: $(head -5 "$WORK/ip.log")"; fi
rm -f Consumer/Partial.lean inline.inline-records/Consumer/Partial.*
# Units outside a declaration, two #check on one line: two names, two records.
printf 'import LeanCFrontendEmbed
#check (inline_c ⸨c|int a;⸩ using "../inline.json") #check (inline_c ⸨c|int b;⸩ using "../inline.json")
' > Consumer/Checks.lean
if lake exe lean-cfront-embed update-inline Consumer/Checks.lean > "$WORK/ic.log" 2>&1 &&
   [ "$(ls inline.inline-records/Consumer/ | grep -c '^Checks\._L2C[0-9]*\.c\.json$')" = 2 ]; then ok
else bad "two units outside a declaration on one line: $(head -5 "$WORK/ic.log"; ls inline.inline-records/Consumer/)"; fi
rm -f Consumer/Checks.lean inline.inline-records/Consumer/Checks.*
# Two units of one declaration; a Lean file in no root of the manifest.
cat > Consumer/Dup.lean <<'LEAN'
import LeanCFrontendEmbed
def two : LeanCFrontend.Embed.Included × LeanCFrontend.Embed.Included :=
  (inline_c ⸨c|int a;⸩ using "../inline.json", inline_c ⸨c|int b;⸩ using "../inline.json")
LEAN
if lake exe lean-cfront-embed update-inline Consumer/Dup.lean > "$WORK/iq.log" 2>&1; then bad "two inline units of one declaration"
elif grep -q "a second inline unit of this file is named 'two'" "$WORK/iq.log"; then ok
else bad "two inline units of one declaration: $(head -3 "$WORK/iq.log")"; fi
rm -f Consumer/Dup.lean inline.inline-records/Consumer/Dup.*
printf 'import LeanCFrontendEmbed\ndef top : LeanCFrontend.Embed.Included := inline_c ⸨c|int t;⸩ using "inline.json"\n' > Top.lean
if lean_inl "$A" "$WORK/it.log" Top.lean; then bad "a Lean file in no root of the manifest"
elif grep -q "is in no package root of the manifest" "$WORK/it.log"; then ok
else bad "a Lean file in no root of the manifest: $(head -3 "$WORK/it.log")"; fi
rm Top.lean
cd "$ROOT" || exit 1

# 10. The predefined-macro set (#279). `predefines` prints the same set in
# both checkouts: #define lines sorted by name, then the #undef lines of the
# standard macros it lacks, sorted; its SHA-256 is the record's
# `predefines`. The pinned Clang given -undef and the set, at the flags of a
# consumer's facet, starts from exactly the set's definitions (its -dM
# output, but for the trailing space of an empty body), also for manifests
# that remove macros Clang keeps under -undef (-U__STDC__, and c99, where
# Clang keeps __STDC_UTF_16__ and the #embed macros), and compiles the unit
# of section 7 so; without -undef it differs (__OPTIMIZE__). `check`'s text
# has the digest of the set computed now, and hashes to its line; it
# reports a record whose digest differs, and accepts a record written
# before #279, without the member, which `update` rewrites with it.
(cd "$A" && "$EXE" predefines c/embed.json > "$WORK/pre-a.h") || bad "predefines in a"
(cd "$B" && "$EXE" predefines c/embed.json > "$WORK/pre-b.h") || bad "predefines in b"
grep '^#define ' "$WORK/pre-a.h" > "$WORK/pre-a.def"; grep '^#undef ' "$WORK/pre-a.h" > "$WORK/pre-a.undef"
if [ -s "$WORK/pre-a.def" ] && [ -s "$WORK/pre-a.undef" ] && cmp -s "$WORK/pre-a.h" "$WORK/pre-b.h" &&
   cat "$WORK/pre-a.def" "$WORK/pre-a.undef" | cmp -s - "$WORK/pre-a.h" &&
   LC_ALL=C sort -c -u "$WORK/pre-a.def" && LC_ALL=C sort -c -u "$WORK/pre-a.undef" &&
   grep -qx '#undef __STDC_NO_VLA__' "$WORK/pre-a.undef"; then ok
else bad "predefines: not one stable set of sorted #define lines, then sorted #undef lines"; fi
want=$(sha256sum < "$WORK/pre-a.h" | cut -d' ' -f1)
got=$(python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1])).get("predefines"))' "$A/$REC")
[ "$want" = "$got" ] && ok || bad "the record's predefines ($got) is not the set's digest ($want)"
"$EXE" predefines > /dev/null 2>&1; u1=$?
(cd "$A" && "$EXE" predefines --sysroot "$SYSROOT" c/embed.json > /dev/null 2>&1); u2=$?
[ $u1 = 2 ] && [ $u2 = 2 ] && ok || bad "predefines: the usage ($u1, $u2)"
(cd "$H" && "$EXE" predefines c/h.json > "$WORK/pre-h.h") || bad "predefines of section 7's manifest"
# Manifests that remove macros Clang keeps under -undef.
sed 's/"dialect":"gnu17",/"dialect":"gnu17","macros":[{"undef":"__STDC__"},{"undef":"__STDC_UTF_16__"}],/' \
  "$H/c/h.json" > "$H/c/h-undef.json"
sed 's/"dialect":"gnu17"/"dialect":"c99"/' "$H/c/h.json" > "$H/c/h-c99.json"
: > "$WORK/empty.c"
FACET=(-O2 -fPIC -nostdinc)
if [ -x "$CLANG" ]; then
  rc=0
  for m in h:gnu17 h-undef:gnu17 h-c99:c99; do
    (cd "$H" && "$EXE" predefines "c/${m%%:*}.json" > "$WORK/pre-m.h") || { rc=1; echo "predefines of ${m%%:*}"; }
    cc_pinned "${FACET[@]}" -std="${m#*:}" -undef -include "$WORK/pre-m.h" -Wno-builtin-macro-redefined -dM -E "$WORK/empty.c" 2> /dev/null |
      sed 's/ *$//' | LC_ALL=C sort > "$WORK/clang-undef.h"
    grep '^#define ' "$WORK/pre-m.h" | cmp -s - "$WORK/clang-undef.h" ||
      { rc=1; echo "${m%%:*}: $(grep '^#define ' "$WORK/pre-m.h" | diff - "$WORK/clang-undef.h" | head -5)"; }
  done
  (cd "$H" && "$EXE" predefines c/h-undef.json) | grep -qx '#undef __STDC__' || { rc=1; echo "no #undef __STDC__"; }
  [ $rc = 0 ] && ok || bad "the pinned Clang with -undef and the set does not start from exactly the set (above)"
  if (cd "$H" && cc_pinned "${FACET[@]}" -std=gnu17 -undef -include "$WORK/pre-h.h" -Wno-builtin-macro-redefined \
        -isystem fe -isystem "$SYSROOT/include/clang" -c c/src/unit.c -o undef.o 2> "$WORK/clang-u.log"); then ok
  else bad "the pinned Clang with -undef and the set on the unit: $(head -5 "$WORK/clang-u.log")"; fi
  cc_pinned "${FACET[@]}" -std=gnu17 -dM -E "$WORK/empty.c" 2> /dev/null | sed 's/ *$//' | LC_ALL=C sort > "$WORK/clang-own.h"
  if grep -qx '#define __OPTIMIZE__ 1' "$WORK/clang-own.h" && ! grep -q '__OPTIMIZE__' "$WORK/pre-h.h"; then ok
  else bad "the pinned Clang's own predefines at -O2: no __OPTIMIZE__, or the set has it"; fi
else bad "no Clang in the Lean toolchain ($CLANG)"; bad "(again)"; bad "(again)"; fi
# `check`'s line hashes its text, which has the live set's digest.
HREC="$H/c/h.records/unit.c.json"
d0=$(cd "$H" && "$EXE" check --sysroot "$SYSROOT" c/h.json 2> "$WORK/hc0.log")
t0=$(cd "$H" && "$EXE" check --sysroot "$SYSROOT" --text c/h.json 2> /dev/null | sha256sum | cut -d' ' -f1)
hd=$(sha256sum < "$WORK/pre-h.h" | cut -d' ' -f1)
if [ "$d0" = "$t0" ] && (cd "$H" && "$EXE" check --sysroot "$SYSROOT" --text c/h.json 2> /dev/null) | grep -qx "predefines $hd"; then ok
else bad "check's text: no 'predefines $hd', or its digest ($t0) is not the line ($d0)"; fi
cp "$HREC" "$WORK/hrec.json"
sed -i -E 's/"predefines":"[0-9a-f]*"/"predefines":"0000"/' "$HREC"
(cd "$H" && "$EXE" check --sysroot "$SYSROOT" c/h.json > /dev/null 2> "$WORK/hc1.log")
if [ ! -s "$WORK/hc0.log" ] && grep -q "the predefined macros differ" "$WORK/hc1.log"; then ok
else bad "check of a record with another predefines digest: $(cat "$WORK/hc0.log" "$WORK/hc1.log")"; fi
sed -E 's/,"predefines":"[0-9a-f]*"//' "$WORK/hrec.json" > "$HREC"
if ! grep -q predefines "$HREC" && (cd "$H" && "$EXE" check --sysroot "$SYSROOT" c/h.json > /dev/null 2> "$WORK/hc2.log") &&
   [ ! -s "$WORK/hc2.log" ] && (cd "$H" && "$EXE" update --sysroot "$SYSROOT" c/h.json unit.c > /dev/null) &&
   cmp -s "$HREC" "$WORK/hrec.json"; then ok
else bad "a record without predefines: $(cat "$WORK/hc2.log")"; fi
# The feature-query table's digest (#330): in check's text, in the record,
# and a drift when it differs; a record without it (before #330) of a
# manifest that does not reject atomics is accepted.
qd=$(cd "$H" && "$EXE" check --sysroot "$SYSROOT" --text c/h.json 2> /dev/null | sed -n 's/^queries \([0-9a-f]*\)$/\1/p')
if [ -n "$qd" ] && grep -q "\"queries\":\"$qd\"" "$WORK/hrec.json"; then ok
else bad "check's text has no 'queries' line ($qd) that is the record's"; fi
sed -E 's/"queries":"[0-9a-f]*"/"queries":"0000"/' "$WORK/hrec.json" > "$HREC"
(cd "$H" && "$EXE" check --sysroot "$SYSROOT" c/h.json > /dev/null 2> "$WORK/hc3.log")
if grep -q "the answers of the feature queries" "$WORK/hc3.log"; then ok
else bad "check of a record with another queries digest: $(cat "$WORK/hc3.log")"; fi
sed -E 's/,"queries":"[0-9a-f]*"//' "$WORK/hrec.json" > "$HREC"
if ! grep -q queries "$HREC" && (cd "$H" && "$EXE" check --sysroot "$SYSROOT" c/h.json > /dev/null 2> "$WORK/hc4.log") &&
   [ ! -s "$WORK/hc4.log" ] && (cd "$H" && "$EXE" update --sysroot "$SYSROOT" c/h.json unit.c > /dev/null) &&
   cmp -s "$HREC" "$WORK/hrec.json"; then ok
else bad "a record without queries: $(cat "$WORK/hc4.log")"; fi
# A manifest whose set cannot be written (a trigraph in c11) or whose -D
# is malformed: `predefines` fails, printing nothing, and so does `update`.
sed 's/"dialect":"gnu17",/"dialect":"c11","macros":[{"define":"TRI=\\"??=\\""}],/' "$H/c/h.json" > "$H/c/h-tri.json"
sed 's/"dialect":"gnu17",/"dialect":"gnu17","macros":[{"define":"BAD(x=3"}],/' "$H/c/h.json" > "$H/c/h-bad.json"
rc=0
for m in tri bad; do
  if (cd "$H" && "$EXE" predefines "c/h-$m.json" > "$WORK/pm.out" 2> "$WORK/pm.err"); then rc=1; echo "predefines of h-$m succeeds"; fi
  [ -s "$WORK/pm.out" ] && { rc=1; echo "predefines of h-$m prints a set"; }
  if (cd "$H" && "$EXE" update --sysroot "$SYSROOT" "c/h-$m.json" unit.c > /dev/null 2> "$WORK/pu.err"); then rc=1; echo "update of h-$m succeeds"; fi
  [ -e "$H/c/h-$m.records" ] && { rc=1; echo "update of h-$m wrote a record"; }
done
grep -q "read back the same: TRI" <(cd "$H" && "$EXE" predefines c/h-tri.json 2>&1) || { rc=1; echo "h-tri: no reason"; }
grep -q "cpp.macro-params" <(cd "$H" && "$EXE" predefines c/h-bad.json 2>&1) || { rc=1; echo "h-bad: no reason"; }
[ $rc = 0 ] && ok || bad "a set that cannot be written, or a malformed -D (above)"

# 11. The minimal <math.h> (#296), on lean.h under lean-ffi-proofs' profile.
cd "$A" || exit 1
# The host's multiarch include directory, where a Debian or Ubuntu C
# library has bits/ (lean.h reaches bits/libc-header-start.h), searched
# before /usr/include, as GCC does: the machine root `arch`, and the pinned
# Clang's -isystem, when the host has it ($CFRONTEND_MULTIARCH_INCLUDE
# names another, for a check of this path on a host without one).
MA=${CFRONTEND_MULTIARCH_INCLUDE:-/usr/include/x86_64-linux-gnu}
archroot=""; archbind=""; archinc=()
if [ -d "$MA" ]; then
  archroot='{"name":"arch","system":true},'
  archbind=',"arch":"'"$MA"'"'
  archinc=(-isystem "$MA")
fi
for v in on off; do
  mm=""; [ $v = on ] && mm=',"minimalMath":true'
  cat > "c/lean-$v.json" <<JSON
{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"gnu17","reject":["bit-field-type"],
 "macros":[{"define":"NDEBUG"}],
 "roots":[{"name":"src","package":"src","search":false},
          {"name":"lean","system":true,"toolchain":"include"},
          {"name":"frontend"},
          {"name":"clang","system":true,"toolchain":"include/clang"},
          $archroot{"name":"usr","system":true}],
 "source":"src"$mm}
JSON
done
mv c/lean-on.json c/lean.json
for m in lean lean-off; do
  printf '{"format":"cfrontend/roots","version":1,"roots":{"usr":"/usr/include"%s}}\n' "$archbind" > "c/$m.local.json"
done
printf '#include <lean/lean.h>\n' > c/src/lean_h.c
cp "$FIX/Consumer/LeanH.lean.in" Consumer/LeanH.lean
rc=0
for m in lean lean-off; do
  "$EXE" update --sysroot "$SYSROOT" "c/$m.json" lean_h.c > "$WORK/lu.log" 2>&1 || { rc=1; echo "update of $m:"; head -5 "$WORK/lu.log"; }
done
[ $rc = 0 ] && ok || bad "update of lean.h under the profile, with and without the minimal math.h (above)"
member() { python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1])).get(sys.argv[2]))' "$1" "$2"; }
LR=c/lean.records/lean_h.c.json; LRO=c/lean-off.records/lean_h.c.json
if [ -e "$LR" ] && [ -e "$LRO" ] && [ "$(member "$LR" manifest)" != "$(member "$LRO" manifest)" ] &&
   [ "$(member "$LR" predefines)" != "$(member "$LRO" predefines)" ]; then ok
else bad "the records with and without the minimal math.h have the same manifest or predefined-set digest"; fi
"$EXE" predefines c/lean.json > "$WORK/lpre-on.h" && "$EXE" predefines c/lean-off.json > "$WORK/lpre-off.h" ||
  bad "predefines of the lean.h manifests"
if [ "$(diff "$WORK/lpre-off.h" "$WORK/lpre-on.h" | grep '^[<>]')" = "> #define __LEAN_C_FRONTEND_MINIMAL_MATH__ 1" ] &&
   [ "$(sha256sum < "$WORK/lpre-on.h" | cut -d' ' -f1)" = "$(member "$LR" predefines)" ]; then ok
else bad "the predefined sets do not differ by the one macro, or the record's digest is not the set's: $(diff "$WORK/lpre-off.h" "$WORK/lpre-on.h" | head -5)"; fi
lean_inl "$A" "$WORK/lh.log" Consumer/LeanH.lean || { bad "lean on Consumer/LeanH.lean"; tail -20 "$WORK/lh.log"; }
for k in "no-fenv true" "minmax true" "decoded-equals true" \
    "helpers __lean_cfront_isnan __lean_cfront_isnanf __lean_cfront_isnanl __lean_cfront_signbit __lean_cfront_signbitf __lean_cfront_signbitl"; do
  grep -qF "leanh-$k" "$WORK/lh.log" && ok || bad "leanh-$k: $(grep "leanh-${k%% *}" "$WORK/lh.log")"
done
# The root `frontend` of the manifest, on the disk: the minimal headers,
# with the digest of math.h that the record's read of it has.
"$EXE" headers --minimal-math --out "$WORK/fe-min" > "$WORK/sums-min" || bad "headers --minimal-math --out"
if python3 -I - "$LR" "$WORK/fe-min" <<'PY'
import hashlib, json, sys
reads = {e["read"]: e.get("sha256") for e in json.load(open(sys.argv[1]))["events"] if "read" in e}
mine = hashlib.sha256(open(sys.argv[2] + "/math.h", "rb").read()).hexdigest()
full = "FENV_ACCESS" in open(sys.argv[2] + "/math.h").read()
sys.exit(0 if reads.get("frontend/math.h") == mine and not full else 1)
PY
then ok; else bad "the minimal headers written are not those of the record's read of frontend/math.h"; fi
if [ -x "$CLANG" ]; then
  # The frontend's feature queries too, so that lean.h sees no elementwise
  # builtin, as in the frontend, and includes <math.h>.
  LCL=(-O2 -fPIC -nostdinc -std=gnu17 -undef -include "$WORK/lpre-on.h" -Wno-builtin-macro-redefined
       -include "$WORK/fe-min/__lean_cfront_features.h"
       -isystem "$SYSROOT/include" -isystem "$WORK/fe-min" -isystem "$SYSROOT/include/clang"
       "${archinc[@]}" -isystem /usr/include)
  if cc_pinned "${LCL[@]}" -E c/src/lean_h.c -o "$WORK/lh.i" 2> "$WORK/lh-clang.log" &&
     cc_pinned "${LCL[@]}" -c c/src/lean_h.c -o "$WORK/lh.o" 2>> "$WORK/lh-clang.log" &&
     ! grep -q 'FENV\|__builtin_inf' "$WORK/lh.i" && grep -q '__lean_cfront_isnan' "$WORK/lh.i"; then ok
  else bad "the pinned Clang on lean.h with the set and the minimal math.h: $(grep -v Wgcc-install-dir "$WORK/lh-clang.log" | head -5; grep -c 'FENV\|__builtin_inf' "$WORK/lh.i") $(grep -c __lean_cfront_isnan "$WORK/lh.i")"; fi
else bad "no Clang in the Lean toolchain ($CLANG)"; fi
cd "$ROOT" || exit 1

# 12. Units on a header program (#409), in both checkouts.
for d in "$A" "$B"; do
  printf '%s\n' '#pragma once' 'struct pair { int a, b; };' 'enum mode { M0, M1 = 4 };' 'static int hits;' \
    'static inline int sum(struct pair p) { hits++; return p.a + p.b; }' \
    'static inline const char *name(void) { return "pair"; }' 'int ext(int);' > "$d/c/inc/pair.h"
  printf '#include <pair.h>\n' > "$d/c/src/hdr_p.c"
  printf '#include <pair.h>\nint f(int x) { struct pair q = { x, 1 }; return sum(q) + ext(x); }\n' > "$d/c/src/use_1.c"
  printf '#include <pair.h>\nstatic int calls;\nint g(void) { calls++; return name()[0] + M1 + ext(2); }\n' \
    > "$d/c/src/use_2.c"
  printf '#include <pair.h>\nstruct other { int z; };\nint k(struct other *o) { return o->z + ext(o->z); }\n' \
    > "$d/c/src/bad_s.c"
  printf '#include <pair.h>\nint ext(int x) { return x; }\n' > "$d/c/src/bad_d.c"
  printf '#include <pair.h>\n_Thread_local int tl;\nint t(void) { return tl + ext(1); }\n' > "$d/c/src/bad_t.c"
  printf '#include <pair.h>\n__attribute__((weak)) int wk(int);\nint w(void) { return wk(1) + ext(1); }\n' \
    > "$d/c/src/bad_w.c"
  cp "$FIX/Consumer/OnHeaderHdr.lean.in" "$d/Consumer/OnHeaderHdr.lean"
  cp "$FIX/Consumer/OnHeader.lean.in" "$d/Consumer/OnHeader.lean"
  (cd "$d" && "$EXE" update --sysroot "$SYSROOT" c/embed.json hdr_p.c use_1.c use_2.c bad_s.c bad_d.c bad_t.c bad_w.c \
    > "$WORK/ohu.log" 2>&1) || { bad "update of the units on a header program in $d"; head -5 "$WORK/ohu.log"; }
done
lean_inl "$A" "$WORK/oha.log" Consumer/OnHeader.lean || { bad "lean on Consumer/OnHeader.lean"; tail -20 "$WORK/oha.log"; }
lean_inl "$B" "$WORK/ohb.log" Consumer/OnHeader.lean || { bad "lean on Consumer/OnHeader.lean in b"; tail -20 "$WORK/ohb.log"; }
grep -q "onhdr-shapes true" "$WORK/oha.log" && ok ||
  bad "the units on the header program are not frozen as its program extended by their tails, or the others not whole"
grep -q "onhdr-decoded-equals true" "$WORK/oha.log" && ok ||
  bad "a value on the header program differs from include_c's, or its program from elaborateBytes"
grep -q "onhdr-kernel-decided true" "$WORK/oha.log" && ok ||
  bad "the kernel's HeaderOK or the units' WellTyped failed, or used another axiom"
# The warnings of the units that do not extend the header program, at
# their include_c, each saying why; none for the units on it.
grep -A3 "OnHeader.lean:19:.*warning" "$WORK/oha.log" | grep -q "does not extend the header program 'hdrP': it adds a struct" && ok ||
  bad "no warning that bad_s.c adds a struct: $(grep -A2 'OnHeader.lean:19' "$WORK/oha.log" | head -3)"
grep -A3 "OnHeader.lean:20:.*warning" "$WORK/oha.log" | grep -q "functions ('ext') is not the unit's: the unit defines or" && ok ||
  bad "no warning that bad_d.c defines ext: $(grep -A2 'OnHeader.lean:20' "$WORK/oha.log" | head -3)"
grep -A3 "OnHeader.lean:21:.*warning" "$WORK/oha.log" | grep -q "it adds the thread-local object 'tl'" && ok ||
  bad "no warning that bad_t.c adds a thread-local object: $(grep -A2 'OnHeader.lean:21' "$WORK/oha.log" | head -3)"
grep -A3 "OnHeader.lean:22:.*warning" "$WORK/oha.log" | grep -q "it adds the undefined weak function 'wk'" && ok ||
  bad "no warning that bad_w.c adds an undefined weak function: $(grep -A2 'OnHeader.lean:22' "$WORK/oha.log" | head -3)"
[ "$(grep -c "OnHeader.lean:1[78]:.*warning" "$WORK/oha.log")" = 0 ] && ok || bad "a unit on the header program has a warning"
da=$(grep "onhdr-digest" "$WORK/oha.log"); db=$(grep "onhdr-digest" "$WORK/ohb.log")
[ "$(echo "$da" | wc -l)" = 4 ] && [ "$da" = "$db" ] && ok || bad "the literals on the header program differ between the checkouts"
grep -q "onhdr-decoded-equals true" "$WORK/ohb.log" && ok || bad "a value on the header program differs from include_c's in b"

if [ $fail = 0 ] && [ "$pass" -ne "$EXPECTED" ]; then
  bad "$pass checks passed, of $EXPECTED"
fi
if [ $fail = 0 ]; then echo "embedding: $pass checks passed"; else echo "embedding: failures above"; fi
exit $fail
