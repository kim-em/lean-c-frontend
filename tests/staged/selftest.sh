#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
#
# Self-test of tests/staged/run.sh, with stub binaries in place of the
# frontend and the compilers, on a corpus and oracles of its own (no
# frontend is built or run): each property run.sh's comments state, and
# each way it was found to fail.
#  - A run that fails (a missing binary, a crash, an exit the frontend
#    does not make, an uncaught exception, a command line the frontend
#    refuses, #501) fails the check, on this host
#    and on another (where it once exempted itself: an absolute path in
#    the failure's message flagged the entry `host`), and is never
#    recorded: --update and --rerecord fail and change nothing.
#  - A run that ends with the frontend's diagnostics (exit 1) is a hash.
#  - The `host` flag comes from line markers, not from the output's text.
#  - On another host, an oracle without `host` entries compares them all.
#  - Keys are sorted and joined in the C locale, whatever the caller's.
#  - A re-recording over two oracle files publishes both or neither.
#  - --record-new adds only files not yet recorded, keeps every other
#    line as it was, and changes nothing when it refuses.
#  - The header directory is a fresh private one of one length, removed
#    at the end.
#  - A Clang host compiler is told apart by its version.
#  - Each file is run with the flags its first line declares, as its
#    suite reads them: -fpermissive from the `expect:` line of
#    tests/elab/fail and tests/elab/warn only, on both targets, in the
#    check and in a recording's every run (#488).
#  - And with the dialect and flags its suite gives it otherwise (#491):
#    each rule of STAGED_FLAG_TABLE (always, native, line1, lines2, the Lean
#    toolchain's include directory on the default target only, named
#    @LEANINC@ in what is hashed, and a failed run without one) and the
#    `dialects:` line; and (#502) the `manifest` rule: a primary file of a
#    pinned environment is run in its manifest's directory, by its path
#    from there, in the manifest's dialect, with an -I for each package
#    root of its search list in order, and a manifest the rule cannot give
#    as flags fails the run (tests/staged/manifest_flags.py, which also
#    takes tests/embed/fixture's manifest).
#  - The real code's hashing (tests/realcode/lib.sh) fails on a failed run,
#    hashes the other units, and hashes the bytes the shell pipeline did.
#  - --record-new adds real-code units (#502: c-testsuite's excluded
#    files), of a project already recorded or a new one, keeping every
#    other line, and refuses, changing nothing, a unit already recorded,
#    one its runner does not hash, the second target, and another host.
#  - (#501) Each other configuration of a file (STAGED_CONFIGS, a stub of
#    tests/staged/configs.py) is the entry PATH@OPTS: recorded and checked
#    once, where the target has it (one equal to the base or an earlier
#    one is that entry), with its own `host` flag, and a difference fails
#    the check; --rerecord of PATH@OPTS re-records it alone, of PATH all
#    the file's entries; --record-new adds PATH@OPTS where the target has
#    it, a new file in all its configurations, and refuses (changing
#    nothing) one recorded, one no target has, and one of a file not
#    recorded; --list lists them without a run; a failed configurations
#    script, or no Lean toolchain for -I@LEANINC@, fails the run; the
#    toolchain's directory is not in the hash; STAGED_DUMP keeps them (a
#    name cut at 200 bytes); a manifest's file runs them from its own
#    directory; configs.py's rules for tests/profile and
#    tests/interp/multi; the real code's entries LABEL/FILE@OPTS; and the
#    caller's STAGED_CONFIG and STAGED_LIST change nothing.
#  - With STAGED_DUMP, both keep the bytes they hash (for
#    tests/staged/bijection.sh), and the bijection checker
#    (tests/staged/bijection.py) passes its self-test.
# Usage: selftest.sh
set -uo pipefail
export LC_ALL=C
HERE="$(cd "$(dirname "$0")" && pwd)"
RUN="${STAGED_SELFTEST_RUN:-$HERE/run.sh}"
T=$(mktemp -d) || exit 1
trap 'chmod -R u+w "$T" 2>/dev/null; rm -rf "$T"' EXIT
pass=0; failed=0
ok() { echo "ok $1"; pass=$((pass + 1)); }
bad() { echo "FAIL $1"; shift; for l in "$@"; do echo "  $l"; done; failed=$((failed + 1)); }

# The stub frontend: the file as its output (exit 1, with a diagnostic
# naming an absolute path, for a file that says DIAG); with -E, line
# markers, one for a host header for a file that says HOSTHDR. STUB_MODE
# makes it fail (as does a file named crash.c); STUB_XDG_LOG records the header directory it is given,
# and STUB_ARGS_LOG each run's file, header directory and arguments (by tabs).
mkdir -p "$T/bin" "$T/corpus/tests/sub" "$T/o" "$T/o64"
cat > "$T/bin/cf" <<'EOF'
#!/usr/bin/env bash
f="${@: -1}"; E=0
for a; do [ "$a" = -E ] && E=1; done
[ -n "${STUB_XDG_LOG:-}" ] && echo "$XDG_CACHE_HOME $(stat -c %a "$XDG_CACHE_HOME")" >> "$STUB_XDG_LOG"
[ -n "${STUB_ARGS_LOG:-}" ] && printf '%s\t%s\t%s\n' "$PWD/$f" "$XDG_CACHE_HOME" "$*" >> "$STUB_ARGS_LOG"
# (With STUB_ECHO_ARGS, the arguments, and the length and the code units
# of each -I's directory, as `__FILE__` in a header there would put them
# in the AST.)
if [ -n "${STUB_ECHO_ARGS:-}" ] && [ $E = 0 ]; then
  echo "args: $*"
  echo "cpath: ${CPATH-unset} ${C_INCLUDE_PATH-unset}"
  for a; do
    case $a in -I*) echo "ilen: ${#a} \"units\":[$(printf '%s' "${a#-I}" | od -An -v -tu1 | tr -s ' \n' '  ' | sed 's/^ //; s/ $//; s/ /,/g'),0]" ;; esac
  done
fi
case ${STUB_MODE:-good} in
  segv) kill -SEGV $$ ;;
  exit2) exit 2 ;;
  exception) echo "uncaught exception: boom"; exit 1 ;;
  usage) echo "lean-cfront: error: unknown option '--x'"; echo "run 'lean-cfront --help' for usage"; exit 1 ;;
  # (The same under --diagnostics=json, which the runs give, #585.)
  usage-json) echo '{"format":"cfrontend/diagnostic","version":1,"id":"cli.unknown-option","severity":"error","message":"unknown option '"'--x'"'","range":null,"notes":[{"message":"run '"'lean-cfront --help'"' for usage","range":null}],"expansion":[]}'; exit 1 ;;
esac
[ "${f##*/}" = crash.c ] && kill -SEGV $$
if [ $E = 1 ]; then
  # (As lean-cfront, refusing --erase-enums with -E; with STUB_NO_E, -E.)
  for a; do [ "$a" = --erase-enums ] && { echo "error: --erase-enums applies to --emit=json"; exit 1; }; done
  [ -n "${STUB_NO_E:-}" ] && { echo "error: no -E"; exit 1; }
  echo "# 1 \"$f\""
  if grep -q HOSTHDR "$f"; then echo "# 1 \"/usr/include/fake.h\" 1 3"; fi
  exit 0
fi
cat "$f"
if grep -q DIAG "$f"; then echo '{"severity":"error","message":"in /abs/path/x.h"}'; exit 1; fi
exit 0
EOF
# A cross compiler, and a Clang `cc`.
cat > "$T/bin/xcc" <<'EOF'
#!/usr/bin/env bash
case $1 in -dumpfullversion) echo 1.0 ;; --version) echo "xcc 1.0" ;;
  -xc) printf '#include <...> search starts here:\n %s\nEnd of search list.\n' "${XCC_INC:-/nonexistent/xinc}" >&2 ;;
  *) exit 1 ;; esac
EOF
mkdir -p "$T/clang"
cat > "$T/clang/cc" <<'EOF'
#!/usr/bin/env bash
case $1 in --version) echo "clang version 15.0.7 (stub)"; echo "Target: x86_64-pc-linux-gnu" ;;
  -dumpmachine) echo x86_64-pc-linux-gnu ;; *) echo "clang: error: unknown argument: '$1'" >&2; exit 1 ;; esac
EOF
chmod +x "$T/bin/cf" "$T/bin/xcc" "$T/clang/cc"
# The corpus: names whose order differs between C and other locales.
echo 'int a;' > "$T/corpus/tests/a.c"
echo 'int B;' > "$T/corpus/tests/B.c"
echo 'int u; /* HOSTHDR */' > "$T/corpus/tests/sub/_u.c"
echo 'int d; /* DIAG */' > "$T/corpus/tests/sub/d.c"
export STAGED_CORPUS_ROOT="$T/corpus" STAGED_ORACLE="$T/o/oracle.txt" STAGED_ORACLE64="$T/o64/oracle-aarch64.txt"
export STAGED_ORACLERC="$T/o/oracle-realcode.txt" CFRONTEND_JOBS=2 AARCH64_CC=/nonexistent/xcc
# run ARGS...: run.sh's output in $T/out, its status in rc.
run() { bash "$RUN" "$@" > "$T/out" 2>&1; rc=$?; }
has() { grep -q -F -- "$1" "$T/out"; }

# Recording, with the stub.
run --update "$T/bin/cf" 0000000
if [ $rc = 0 ] && [ "$(grep -vc '^#' "$STAGED_ORACLE")" = 4 ]; then ok "--update records every file"
else bad "--update records every file" "$(cat "$T/out")"; fi
# The flag from line markers only (d.c names an absolute path in a
# diagnostic, and has none).
if grep -q '^tests/sub/_u.c [0-9a-f]* host$' "$STAGED_ORACLE" && grep -q '^tests/sub/d.c [0-9a-f]*$' "$STAGED_ORACLE"; then
  ok "the host flag comes from line markers"
else bad "the host flag comes from line markers" "$(cat "$STAGED_ORACLE")"; fi
if grep -q '^tests/sub/d.c ' "$STAGED_ORACLE"; then ok "a run that ends with diagnostics (exit 1) is recorded"
else bad "a run that ends with diagnostics (exit 1) is recorded"; fi
cp "$STAGED_ORACLE" "$T/good"
LEAN_CFRONT="$T/bin/cf" run
if [ $rc = 0 ] && has "4 entries compared (4 files, 0 other configurations), 0 different"; then ok "the check passes on its own recording"
else bad "the check passes on its own recording" "$(cat "$T/out")"; fi

# The same oracle as recorded on another host.
other() { { sed '1s/native: .*; path sha256$/native: cc 0.0 other \/ none; path sha256/' "$T/good"; } > "$STAGED_ORACLE"; }
for m in missing segv exit2 exception usage usage-json; do
  for where in this other; do
    cp "$T/good" "$STAGED_ORACLE"; [ $where = other ] && other
    if [ $m = missing ]; then LEAN_CFRONT=/nonexistent/abs/lean-cfront run
    else STUB_MODE=$m LEAN_CFRONT="$T/bin/cf" run; fi
    if [ $rc != 0 ] && has "runs of the frontend failed"; then ok "a failed run ($m) fails the check on $where host"
    else bad "a failed run ($m) fails the check on $where host" "$(cat "$T/out")"; fi
  done
done
other
LEAN_CFRONT="$T/bin/cf" run
if [ $rc = 0 ] && has "host-independent files: 3 entries compared (3 files, 0 other configurations), 0 different"; then
  ok "on another host, the entries without host are compared"
else bad "on another host, the entries without host are compared" "$(cat "$T/out")"; fi
# No `host` entry at all: every entry is compared, and a change is found.
grep -v '^tests/sub/_u.c ' "$STAGED_ORACLE" | sed 's/^\(tests\/a.c \)[0-9a-f]*/\1'"$(printf '0%.0s' {1..64})"'/' > "$T/x"
cp "$T/x" "$STAGED_ORACLE"
LEAN_CFRONT="$T/bin/cf" run
if [ $rc != 0 ] && has "differs from the pre-split elaborator's on:" && has "3 entries compared (3 files, 0 other configurations), 1 different"; then
  ok "with no host entries, every entry is compared"
else bad "with no host entries, every entry is compared" "$(cat "$T/out")"; fi

# The caller's locale changes nothing.
cp "$T/good" "$STAGED_ORACLE"
for l in en_US.utf8 de_DE.utf8; do
  locale -a 2>/dev/null | grep -qx "$l" || { echo "skip the locale $l: not installed"; continue; }
  LC_ALL=$l LANG=$l LEAN_CFRONT="$T/bin/cf" bash "$RUN" > "$T/out" 2>&1; rc=$?
  if [ $rc = 0 ] && has "4 entries compared (4 files, 0 other configurations), 0 different"; then ok "the check sorts and joins in the C locale ($l)"
  else bad "the check sorts and joins in the C locale ($l)" "$(cat "$T/out")"; fi
done

# A recording in another locale is in C order (`B.c` before `a.c`).
for l in en_US.utf8; do
  locale -a 2>/dev/null | grep -qx "$l" || { echo "skip the locale $l: not installed"; continue; }
  LC_ALL=$l LANG=$l bash "$RUN" --update "$T/bin/cf" 0000000 > "$T/out" 2>&1; rc=$?
  if [ $rc = 0 ] && grep -v '^#' "$STAGED_ORACLE" | cut -d' ' -f1 | LC_ALL=C sort -c 2>/dev/null &&
     cmp -s "$T/good" "$STAGED_ORACLE"; then ok "a recording in the locale $l is in C order"
  else bad "a recording in the locale $l is in C order" "$(cat "$STAGED_ORACLE")"; fi
done

# A failed run is never recorded (#501: nor a refused command line).
for m in segv exception usage usage-json; do
  cp "$T/good" "$STAGED_ORACLE"
  STUB_MODE=$m run --update "$T/bin/cf" 0000000
  if [ $rc != 0 ] && cmp -s "$T/good" "$STAGED_ORACLE"; then ok "--update with a failed run ($m) changes nothing"
  else bad "--update with a failed run ($m) changes nothing" "$(cat "$T/out")"; fi
  STUB_MODE=$m LEAN_CFRONT="$T/bin/cf" run --rerecord test tests/a.c
  if [ $rc != 0 ] && cmp -s "$T/good" "$STAGED_ORACLE"; then ok "--rerecord with a failed run ($m) changes nothing"
  else bad "--rerecord with a failed run ($m) changes nothing" "$(cat "$T/out")"; fi
done
LEAN_CFRONT=/nonexistent/abs/lean-cfront run --rerecord test tests/a.c
if [ $rc != 0 ] && cmp -s "$T/good" "$STAGED_ORACLE"; then ok "--rerecord with a missing binary changes nothing"
else bad "--rerecord with a missing binary changes nothing" "$(cat "$T/out")"; fi

# Adding entries newer than the oracle.
cp "$T/good" "$STAGED_ORACLE"
echo 'int n;' > "$T/corpus/tests/sub/new.c"
echo 'int m;' > "$T/corpus/tests/aaa.c"
LEAN_CFRONT="$T/bin/cf" run --record-new test tests/a.c
if [ $rc != 0 ] && has "already recorded" && cmp -s "$T/good" "$STAGED_ORACLE"; then ok "--record-new refuses a recorded file"
else bad "--record-new refuses a recorded file" "$(cat "$T/out")"; fi
LEAN_CFRONT="$T/bin/cf" run --record-new test tests/sub/../a.c
if [ $rc != 0 ] && has "already recorded" && cmp -s "$T/good" "$STAGED_ORACLE"; then
  ok "--record-new refuses a recorded file however it is spelt"
else bad "--record-new refuses a recorded file however it is spelt" "$(cat "$T/out")"; fi
echo 'int x;' > "$T/corpus/tests/x.h"
LEAN_CFRONT="$T/bin/cf" run --record-new test tests/x.h
if [ $rc != 0 ] && cmp -s "$T/good" "$STAGED_ORACLE"; then ok "--record-new refuses a file outside the corpus"
else bad "--record-new refuses a file outside the corpus" "$(cat "$T/out")"; fi
rm -f "$T/corpus/tests/x.h"
LEAN_CFRONT="$T/bin/cf" run --record-new test tests/sub/new.c tests/a.c
if [ $rc != 0 ] && cmp -s "$T/good" "$STAGED_ORACLE"; then ok "--record-new with a recorded file among new ones changes nothing"
else bad "--record-new with a recorded file among new ones changes nothing" "$(cat "$T/out")"; fi
LEAN_CFRONT="$T/bin/cf" run --record-new test Lua/lvm.c
if [ $rc != 0 ] && cmp -s "$T/good" "$STAGED_ORACLE"; then ok "--record-new of a real-code unit without a real-code oracle changes nothing"
else bad "--record-new of a real-code unit without a real-code oracle changes nothing" "$(cat "$T/out")"; fi
STUB_MODE=segv LEAN_CFRONT="$T/bin/cf" run --record-new test tests/sub/new.c
if [ $rc != 0 ] && cmp -s "$T/good" "$STAGED_ORACLE"; then ok "--record-new with a failed run changes nothing"
else bad "--record-new with a failed run changes nothing" "$(cat "$T/out")"; fi
LEAN_CFRONT="$T/bin/cf" run --record-new test tests/sub/../sub/new.c ./tests/aaa.c
if [ $rc = 0 ] && grep -v -x -e '# test' -e 'tests/sub/new.c [0-9a-f]*' -e 'tests/aaa.c [0-9a-f]*' "$STAGED_ORACLE" | cmp -s - "$T/good" &&
   [ "$(grep -vc '^#' "$STAGED_ORACLE")" = 6 ] && grep -v '^#' "$STAGED_ORACLE" | cut -d' ' -f1 | sort -c 2>/dev/null; then
  ok "--record-new adds the new files in order and keeps every other line"
else bad "--record-new adds the new files in order and keeps every other line" "$(cat "$T/out")" "$(cat "$STAGED_ORACLE")"; fi
LEAN_CFRONT="$T/bin/cf" run
if [ $rc = 0 ] && has "6 entries compared (6 files, 0 other configurations), 0 different, 0 newer"; then ok "the check passes after --record-new"
else bad "the check passes after --record-new" "$(cat "$T/out")"; fi
# A note the oracle has already, before a later one (#502, the Codex
# review): the check that nothing else changed removes the line added.
awk '!/^#/ && !d { print "# later note"; d = 1 } { print }' "$STAGED_ORACLE" > "$T/o.l" && cp "$T/o.l" "$STAGED_ORACLE"
cp "$STAGED_ORACLE" "$T/o.before"
echo 'int n2;' > "$T/corpus/tests/sub/new2.c"
LEAN_CFRONT="$T/bin/cf" run --record-new test tests/sub/new2.c
if [ $rc = 0 ] && [ "$(grep -c -x -e '# test' "$STAGED_ORACLE")" = 2 ] &&
   grep -v -x -e 'tests/sub/new2.c [0-9a-f]*' "$STAGED_ORACLE" | awk '$0 == "# test" && ++k == 2 { next } { print }' | cmp -s - "$T/o.before"; then
  ok "--record-new with a note the oracle has already"
else bad "--record-new with a note the oracle has already" "$(cat "$T/out")" "$(cat "$STAGED_ORACLE")"; fi
rm -f "$T/corpus/tests/sub/new.c" "$T/corpus/tests/aaa.c" "$T/corpus/tests/sub/new2.c"

# Two oracle files: both published, or neither.
export AARCH64_CC="$T/bin/xcc"
cp "$T/good" "$STAGED_ORACLE"
run --update-aarch64 "$T/bin/cf" 0000000
cp "$STAGED_ORACLE64" "$T/good64"
LEAN_CFRONT="$T/bin/cf" run --rerecord test tests/a.c
if [ $rc = 0 ] && [ "$(grep -cx '# test' "$STAGED_ORACLE")" = 1 ] && [ "$(grep -cx '# test' "$STAGED_ORACLE64")" = 1 ]; then
  ok "--rerecord over both targets publishes both"
else bad "--rerecord over both targets publishes both" "$(cat "$T/out")"; fi
cp "$T/good" "$STAGED_ORACLE"; chmod u+w "$T/o64"; cp "$T/good64" "$STAGED_ORACLE64"
chmod a-w "$T/o64"
if [ -w "$T/o64" ]; then echo "skip the unwritable oracle: the directory stays writable (root?)"
else
  LEAN_CFRONT="$T/bin/cf" run --rerecord test tests/a.c
  if [ $rc != 0 ] && cmp -s "$T/good" "$STAGED_ORACLE" && cmp -s "$T/good64" "$STAGED_ORACLE64"; then
    ok "--rerecord that cannot write one oracle changes neither"
  else bad "--rerecord that cannot write one oracle changes neither" "$(cat "$T/out")"; fi
fi
chmod u+w "$T/o64"
cp "$T/good" "$STAGED_ORACLE"; cp "$T/good64" "$STAGED_ORACLE64"
echo 'int n;' > "$T/corpus/tests/sub/new.c"
LEAN_CFRONT="$T/bin/cf" run --record-new test tests/sub/new.c
if [ $rc = 0 ] && grep -q '^tests/sub/new.c ' "$STAGED_ORACLE" && grep -q '^tests/sub/new.c ' "$STAGED_ORACLE64"; then
  ok "--record-new over both targets adds to both"
else bad "--record-new over both targets adds to both" "$(cat "$T/out")"; fi
cp "$STAGED_ORACLE" "$T/x"
LEAN_CFRONT="$T/bin/cf" run --record-new-aarch64 test tests/sub/new.c
if [ $rc != 0 ] && has "already recorded in" && cmp -s "$T/x" "$STAGED_ORACLE"; then
  ok "--record-new-aarch64 refuses a file the second target records"
else bad "--record-new-aarch64 refuses a file the second target records" "$(cat "$T/out")"; fi
# Two oracles of the same basename are staged apart.
mkdir -p "$T/o64same"
cp "$T/good" "$STAGED_ORACLE"; cp "$T/good64" "$T/o64same/oracle.txt"
STAGED_ORACLE64="$T/o64same/oracle.txt" LEAN_CFRONT="$T/bin/cf" run --record-new test tests/sub/new.c
if [ $rc = 0 ] && [ "$(grep -c '^tests/sub/new.c ' "$STAGED_ORACLE")" = 1 ] &&
   [ "$(grep -c '^tests/sub/new.c ' "$T/o64same/oracle.txt")" = 1 ] &&
   [ "$(head -1 "$T/o64same/oracle.txt")" = "$(head -1 "$T/good64")" ]; then
  ok "--record-new with two oracles of one basename adds to each"
else bad "--record-new with two oracles of one basename adds to each" "$(cat "$T/out")"; fi
rm -f "$T/corpus/tests/sub/new.c"
export AARCH64_CC=/nonexistent/xcc

# The header directory: private, fresh, of one length, removed.
cp "$T/good" "$STAGED_ORACLE"
: > "$T/xdg"
STUB_XDG_LOG="$T/xdg" LEAN_CFRONT="$T/bin/cf" run
dirs=$(cut -d' ' -f1 "$T/xdg" | sort -u)
if [ $rc = 0 ] && [ "$(echo "$dirs" | wc -l)" = 1 ] && [[ $dirs =~ ^/tmp/cfrontend-staged\.[A-Za-z0-9]{10}$ ]] &&
   [ "$(cut -d' ' -f2 "$T/xdg" | sort -u)" = 700 ] && [ ! -e "$dirs" ]; then
  ok "the header directory is private, of one length, and removed"
else bad "the header directory is private, of one length, and removed" "$(cat "$T/xdg")" "$(cat "$T/out")"; fi

# A Clang `cc`.
PATH="$T/clang:$PATH" run --fingerprints
if has "native: cc clang version 15.0.7 (stub) x86_64-pc-linux-gnu"; then ok "a Clang host compiler is fingerprinted by its version"
else bad "a Clang host compiler is fingerprinted by its version" "$(cat "$T/out")"; fi

# The real code's hashing.
(
  export CFRONTEND_REALCODE_CACHE="$T/rc" STAGED_WORK="$T/corpus" GCC=gcc
  # shellcheck source=../realcode/lib.sh
  source "$HERE/../realcode/lib.sh"
  BIN="$T/bin/cf"
  l=$(staged_hash L "$T/corpus/tests" gnu17 -- a.c) && [[ $l =~ ^L/a\.c\ [0-9a-f]{64}$ ]] || exit 1
  l=$(staged_hash L "$T/corpus/tests/sub" gnu17 -- d.c) && [[ $l =~ ^L/d\.c\ [0-9a-f]{64}$ ]] || exit 2
  for m in segv exit2 exception usage usage-json; do
    l=$(STUB_MODE=$m staged_hash L "$T/corpus/tests" gnu17 -- a.c 2>/dev/null) && exit 3
    [ -z "$l" ] || exit 4
  done
  # Several units: a line for each, in any order; one that crashes fails
  # the batch, names itself, and the others are hashed.
  l=$(staged_hash L "$T/corpus/tests" gnu17 -- a.c B.c sub/d.c | sort | cut -d' ' -f1 | paste -sd ' ' -) &&
    [ "$l" = "L/B.c L/a.c L/sub/d.c" ] || exit 6
  mkdir -p "$work/c"; echo 'int c;' > "$work/c/crash.c"; cp "$T/corpus/tests/a.c" "$work/c/a.c"
  l=$(staged_hash L "$work/c" gnu17 -- a.c crash.c 2> "$work/c/err") && exit 7
  [[ $l =~ ^L/a\.c\ [0-9a-f]{64}$ ]] && grep -q '^FAIL L/crash\.c: the run of the frontend failed (exit 139): ' "$work/c/err" || exit 8
  # A panic after a NUL byte is a failed run too (grep's lines of binary
  # output end at NUL bytes).
  printf 'int p;\0PANIC at x\n' > "$work/c/p.c"
  l=$(staged_hash L "$work/c" gnu17 -- p.c 2>/dev/null) && exit 10
  # The hashed bytes are what the shell pipeline of sed and sha256sum
  # hashed: the unpacked sources, the rest of the temporary directory and
  # the header directory replaced, line by line, and `exit N` appended
  # (here to a last line without a newline, which the last replacement
  # then takes in).
  local_hc=${XDG_CACHE_HOME:-${HOME:-}/.cache}
  s="$work/src.Ab3dE9"; mkdir -p "$s"
  { echo "int x; /* $s/p.h $work/q.h $work/src.toolong/r.h $local_hc/cfrontend/include-1.2/x.h \"$local_hc/cfrontend/include-z\" */"
    printf 'a\0b %s/cfrontend/include-1\n%s/src.Ab3dE9/\n[*]{1}.h %s/cfrontend/include-2' "$local_hc" "$work" "$local_hc"; } > "$s/u.c"
  esc() { printf '%s' "$1" | sed 's/[][\\.*^$#+?(){}|]/\\&/g'; }
  w=$(esc "$work"); hc=$(esc "$local_hc")
  want=$({ cd "$s" && "$BIN" --cc=gcc -std=gnu17 --cpp=internal --emit=json --diagnostics=json u.c; echo "exit $?"; } 2>&1 |
    sed -E -e "s#$w/src\.[A-Za-z0-9]{6}/#@SRC@/#g" -e "s#$w/#@WORK@/#g" -e "s#$hc/cfrontend/include-[^/\"]*#@HDRCACHE@#g" |
    sha256sum | cut -c1-64)
  l=$(staged_hash L "$s" gnu17 -- u.c) && [ "$l" = "L/u.c $want" ] || exit 9
  BIN=/nonexistent/abs/lean-cfront
  l=$(staged_hash L "$T/corpus/tests" gnu17 -- a.c 2>/dev/null) && exit 5
  exit 0
)
r=$?
if [ $r = 0 ]; then ok "the real code's hashing fails on a failed run, and hashes the others"
else bad "the real code's hashing fails on a failed run, and hashes the others" "case $r"; fi

# The declared flags (#488): -fpermissive from the first line of a file of
# tests/elab/fail or tests/elab/warn (tests/elab/run.sh's reading), with
# the dialect; not from another corpus's `expect:` line (tests/parse/run.sh
# gives no -fpermissive), nor where the line lacks it or has only GCC's
# gcc=-fpermissive. On both targets, when recording (each run: the hash,
# -E and the second header directory) and when checking.
F="$T/fcorpus/tests"
mkdir -p "$F/elab/fail" "$F/elab/warn" "$F/parse/fail" "$T/fo" "$T/fo64"
echo '/* expect: e.x -std=c23 -fpermissive at 1:2 */' > "$F/elab/fail/p.c"
echo '/* expect: w.x -fpermissive */' > "$F/elab/warn/p.c"
echo '/* expect: w.x -std=c17 */' > "$F/elab/warn/q.c"
echo '/* expect: e.x gcc=-fpermissive */' > "$F/elab/fail/g.c"
echo '/* expect: parse.x -fpermissive */' > "$F/parse/fail/p.c"
# (#491) The flags the suites give outside `expect:` lines.
mkdir -p "$F/json/permissive" "$F/staticdata" "$F/interp/progs" "$F/emitc/progs" "$F/profile/ok" \
  "$F/profile/fail" "$F/elementwise/progs" "$F/layout" "$T/lean1/lean" "$T/lean22/lean" \
  "$F/embed/fixture/c/src"
echo 'int j;' > "$F/json/permissive/j.c"
echo '/* -fcommon */' > "$F/staticdata/c.c"
echo '/* -fno-common */' > "$F/staticdata/n.c"
printf '/* x */\n/* --minimal-math */\n' > "$F/interp/progs/m.c"
printf '/* x */\n/* y */\n/* --minimal-math */\n' > "$F/interp/progs/m3.c"
echo '/* lean-cfront: -std=gnu17 --minimal-math */' > "$F/emitc/progs/m.c"
printf '/* x */\n/* --minimal-math */\n' > "$F/emitc/progs/m2.c"
echo 'int o;' > "$F/profile/ok/o.c"
echo '/* expect: profile.vla */' > "$F/profile/fail/v.c"
echo 'int e;' > "$F/elementwise/progs/e.c"
echo '#include <lean/lean.h>' > "$F/elementwise/progs/l.c"
printf '/* x */\n/* dialects: c23 gnu23 */\n' > "$F/layout/c23.c"
printf '/* x */\n/* dialects: gnu11 gnu17 */\n' > "$F/layout/g.c"
: > "$T/lean1/lean/lean.h"; : > "$T/lean22/lean/lean.h"
# (#502) A primary file of a pinned environment, whose manifest's dialect
# is not the default (with MEMBERS and ROOTS added: `manifest MEMBERS ROOTS`).
manifest() {
  printf '{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"gnu11",%s
 "roots":[{"name":"src","package":"src","search":false},{"name":"inc2","package":"inc2"},
          {"name":"inc","package":"inc"},{"name":"frontend"},%s
          {"name":"lean","system":true,"toolchain":"include"}],
 "source":"src"}\n' "${1:-}" "${2:-}" > "$F/embed/fixture/c/embed.json"
}
manifest
echo 'int m;' > "$F/embed/fixture/c/src/m.c"
export STAGED_LEAN_INCLUDE="$T/lean1"
fl() {
  STAGED_CONFIGS="${FL_CONFIGS:-}" STAGED_CORPUS_ROOT="$T/fcorpus" STAGED_ORACLE="$T/fo/oracle.txt" STAGED_ORACLE64="$T/fo64/oracle-aarch64.txt" \
    AARCH64_CC="${FL_CC:-$T/bin/xcc}" STUB_ARGS_LOG="$T/args" run "$@"
}
# runs FILE [TARGET]: the arguments of each run of FILE (by its path under
# the corpus), for the default target, or with TARGET `aarch64` the
# second; with a third argument `alt`, only the runs with the second
# header directory (STAGED_ALT).
runs() {
  awk -F '\t' -v p="$T/fcorpus/tests/$1" -v t="${2:-}" -v alt="${3:-}" '
    $1 == p && (index($3, "--target=aarch64-linux") > 0) == (t == "aarch64") &&
      (alt == "" || $2 ~ /\/cfrontend-staged-alt\.[A-Za-z0-9]+$/) { print $3 }' "$T/args"
}
# flagged FILE WANT [TARGET [alt]]: FILE was run (`runs`), and every run
# had the arguments WANT (a fixed string), or, with WANT `!-fpermissive`,
# no run had the argument -fpermissive.
flagged() {
  local l; l=$(runs "$1" "${3:-}" "${4:-}")
  [ -n "$l" ] || return 1
  case $2 in
    '!-fpermissive') ! tr ' ' '\n' <<< "$l" | grep -q -x -e '-fpermissive' ;;
    *) ! grep -v -F -e "$2" <<< "$l" | grep -q . ;;
  esac
}
# exactly FILE ARGS [TARGET]: every run of FILE (but -E) had exactly the
# arguments ARGS before --cpp=internal.
exactly() {
  local l; l=$(runs "$1" "${3:-}" | grep -v -e ' -E ')
  [ -n "$l" ] && ! grep -v -x -F -e "$2 --cpp=internal --emit=json --diagnostics=json ${1##*/}" <<< "$l" | grep -q .
}
flagok() {
  local t a
  for t in "" aarch64; do
    a=; [ "$t" = aarch64 ] && a=" --target=aarch64-linux --cc=$T/bin/xcc"
    flagged elab/fail/p.c '-std=c23 -fpermissive ' $t && flagged elab/warn/p.c '-std=gnu17 -fpermissive ' $t &&
      flagged elab/warn/q.c '!-fpermissive' $t && flagged parse/fail/p.c '!-fpermissive' $t &&
      flagged elab/fail/g.c '!-fpermissive' $t && flagged elab/warn/q.c '-std=c17 ' $t &&
      exactly json/permissive/j.c "-std=gnu17 -fpermissive$a" $t &&
      exactly staticdata/c.c "-std=gnu17 -fcommon$a" $t && exactly staticdata/n.c "-std=gnu17$a" $t &&
      exactly interp/progs/m.c "-std=gnu17 --minimal-math$a" $t && exactly interp/progs/m3.c "-std=gnu17$a" $t &&
      exactly emitc/progs/m.c "-std=gnu17 --minimal-math$a" $t && exactly emitc/progs/m2.c "-std=gnu17$a" $t &&
      exactly profile/fail/v.c "-std=gnu17$a" $t &&
      exactly elementwise/progs/e.c "-std=gnu17 --elementwise-builtins$a" $t &&
      exactly layout/c23.c "-std=c23$a" $t && exactly layout/g.c "-std=gnu17$a" $t &&
      inmanifest "$a" $t || return 1
  done
  exactly profile/ok/o.c "-std=gnu17 --reject=all" && exactly profile/ok/o.c "-std=gnu17 --target=aarch64-linux --cc=$T/bin/xcc" aarch64 &&
    runs elementwise/progs/l.c | grep -v -e ' -E ' |
      grep -q -x -E -e '-std=gnu17 --elementwise-builtins -I/tmp/cfrontend-staged-lean\.[A-Za-z0-9]{10}/include --cpp=internal --emit=json --diagnostics=json l\.c' &&
    ! runs elementwise/progs/l.c | grep -v -E -e ' -I/tmp/cfrontend-staged-lean\.[A-Za-z0-9]{10}/include ' | grep -q . &&
    exactly elementwise/progs/l.c "-std=gnu17 --elementwise-builtins --target=aarch64-linux --cc=$T/bin/xcc" aarch64
}
# inmanifest A [TARGET]: every run of the pinned environment's file was in
# its manifest's directory (the stub names the file by $PWD), on its path
# from there, in the manifest's dialect, with its package roots' -I flags.
inmanifest() {
  local l; l=$(runs embed/fixture/c/src/m.c "${2:-}" | grep -v -e ' -E ')
  [ -n "$l" ] && ! grep -v -x -F -e "-std=gnu11 -Iinc2 -Iinc$1 --cpp=internal --emit=json --diagnostics=json src/m.c" <<< "$l" | grep -q .
}
# recflagok: in a recording, the -E run and the run with the second header
# directory had the flags too, on both targets.
recflagok() {
  local t
  for t in "" aarch64; do
    [ "$(runs elab/warn/p.c $t | grep -c -e ' -E ')" = 1 ] &&
      flagged elab/warn/p.c '-std=gnu17 -fpermissive ' $t alt &&
      flagged elab/fail/g.c '!-fpermissive' $t alt || return 1
  done
}
: > "$T/args"
fl --update "$T/bin/cf" 0000000; r1=$rc
fl --update-aarch64 "$T/bin/cf" 0000000
if [ $r1 = 0 ] && [ $rc = 0 ] && flagok && recflagok; then
  ok "a recording runs each file with the flags its first line declares"
else bad "a recording runs each file with the flags its first line declares" "$(cat "$T/out")" "$(cat "$T/args")"; fi
: > "$T/args"
LEAN_CFRONT="$T/bin/cf" fl
if [ $rc = 0 ] && has "19 entries compared (19 files, 0 other configurations), 0 different" && flagok; then
  ok "the check runs each file with the flags its first line declares"
else bad "the check runs each file with the flags its first line declares" "$(cat "$T/out")" "$(cat "$T/args")"; fi
# The Lean toolchain's include directory is given through a link of one
# length, named @LEANINC@ in what is hashed: with another directory (of
# another length) the hashes are the same, though the stub echoes the
# arguments and the -I directory's length; without one, the run of the
# file that includes <lean/lean.h> fails; and the link is removed.
lhash() { awk '$1 == "tests/elementwise/progs/l.c" { print $2 }' "$1"; }
cp "$T/fo/oracle.txt" "$T/fo.plain"
STUB_ECHO_ARGS=1 fl --update "$T/bin/cf" 0000000; r1=$rc; cp "$T/fo/oracle.txt" "$T/fo.echo"
STUB_ECHO_ARGS=1 STAGED_LEAN_INCLUDE="$T/lean22" LEAN_CFRONT="$T/bin/cf" FL_CC=/nonexistent/xcc fl
ldirs=$(awk -F '\t' '{ print $3 }' "$T/args" | grep -o -E -e '-I/tmp/cfrontend-staged-lean\.[A-Za-z0-9]{10}' | sed 's/^-I//' | sort -u)
if [ $r1 = 0 ] && [ $rc = 0 ] && has "19 entries compared (19 files, 0 other configurations), 0 different" && [ -n "$ldirs" ] &&
   ! for l in $ldirs; do [ -e "$l" ] && echo "$l"; done | grep -q . &&
   [ -n "$(lhash "$T/fo.echo")" ] && [ "$(lhash "$T/fo.echo")" != "$(lhash "$T/fo.plain")" ]; then
  ok "the Lean toolchain's include directory is not in the hash"
else bad "the Lean toolchain's include directory is not in the hash" "$(cat "$T/out")"; fi
STAGED_LEAN_INCLUDE="$T/nolean" LEAN_CFRONT="$T/bin/cf" FL_CC=/nonexistent/xcc fl
if [ $rc != 0 ] && has "tests/elementwise/progs/l.c FAILED exit ? (no Lean toolchain"; then
  ok "without the Lean toolchain's headers, the run of a file that includes them fails"
else bad "without the Lean toolchain's headers, the run of a file that includes them fails" "$(cat "$T/out")"; fi

# The `manifest` rule refuses a manifest it cannot give as flags (#502):
# a member with flags of its own, a machine root, a file that names a
# header of a toolchain root; each fails the run, naming why.
mrefused() {
  LEAN_CFRONT="$T/bin/cf" FL_CC=/nonexistent/xcc fl
  [ $rc != 0 ] && has "tests/embed/fixture/c/src/m.c FAILED exit ? (the manifest tests/embed/fixture/c/embed.json, for tests/embed/run.sh: manifest_flags.py: $1"
}
r1=0; mf="$F/embed/fixture/c/embed.json"
manifest '"reject":["vla"],'; mrefused "$mf has members this rule does not give as flags: reject" || r1=1
manifest "" '{"name":"usr","system":true},'; mrefused "the root usr of $mf is a machine root" || r1=1
manifest "" '{"name":"late","package":"late"},'; mrefused "the root late of $mf comes after frontend" || r1=1
sed -i 's/{"name":"inc","package":"inc"}/{"name":"inc","package":"inc","system":true}/' "$mf"
mrefused "the root inc of $mf is a system root" || r1=1
manifest
# A header name of the toolchain root (also in __has_include, also from a
# header of a package root), or of the host compiler's search list only
# (here the cross compiler's, on the second target), or given by a macro.
echo '#if __has_include("lean/lean.h")' > "$F/embed/fixture/c/src/m.c"
mrefused "the header name lean/lean.h is a file of /tmp/cfrontend-staged-lean." || r1=1
echo 'int m;' > "$F/embed/fixture/c/src/m.c"; mkdir -p "$F/embed/fixture/c/inc"
echo '#include <lean/lean.h>' > "$F/embed/fixture/c/inc/h.h"
mrefused "the header name lean/lean.h is a file of /tmp/cfrontend-staged-lean." || r1=1
rm -f "$F/embed/fixture/c/inc/h.h"
mkdir -p "$T/xinc"; : > "$T/xinc/xonly.h"; echo '#include "xonly.h"' > "$F/embed/fixture/c/src/m.c"
XCC_INC="$T/xinc" LEAN_CFRONT="$T/bin/cf" fl
{ [ $rc != 0 ] && has "aarch64-linux" && grep -q -F "m.c FAILED exit ? (the manifest tests/embed/fixture/c/embed.json, for tests/embed/run.sh: manifest_flags.py: the header name xonly.h is a file of $T/xinc" "$T/out"; } || r1=1
echo '#include HDR' > "$F/embed/fixture/c/src/m.c"
mrefused "src/m.c names a header by a macro" || r1=1
echo 'int m;' > "$F/embed/fixture/c/src/m.c"
if [ $r1 = 0 ]; then ok "the manifest rule refuses a manifest it cannot give as flags"
else bad "the manifest rule refuses a manifest it cannot give as flags" "$(cat "$T/out")"; fi
# With CPATH and C_INCLUDE_PATH set (lean-cfront reads them; the stub
# echoes them, and its outputs were recorded without them) and a corpus
# root relative to the current directory, the check passes as before.
: > "$T/args"
(cd "$T" && STAGED_CONFIGS= STUB_ECHO_ARGS=1 STAGED_LEAN_INCLUDE="$T/lean22" CPATH="$T/xinc" C_INCLUDE_PATH="$T/xinc" STAGED_CORPUS_ROOT=fcorpus STAGED_ORACLE="$T/fo/oracle.txt" STAGED_ORACLE64="$T/fo64/oracle-aarch64.txt" \
   AARCH64_CC=/nonexistent/xcc STUB_ARGS_LOG="$T/args" LEAN_CFRONT="$T/bin/cf" bash "$RUN") > "$T/out" 2>&1; rc=$?
if [ $rc = 0 ] && has "staged elaboration oracle: 19 entries compared (19 files, 0 other configurations), 0 different" && inmanifest ""; then
  ok "the check passes with CPATH set and a relative corpus root"
else bad "the check passes with CPATH set and a relative corpus root" "$(cat "$T/out")"; fi
# tests/embed/fixture's own manifest gives its search list's package roots.
fx="$HERE/../embed/fixture/c"
if [ "$(cd "$fx" && python3 -I "$HERE/manifest_flags.py" "$fx/embed.json" src/main.c "$T/bin/xcc" "$T/lean1" | paste -sd ' ' -)" = "gnu17 src/main.c -Iinc2 -Iinc" ]; then
  ok "tests/embed/fixture's manifest gives its package roots as -I flags"
else bad "tests/embed/fixture's manifest gives its package roots as -I flags"; fi

# --record-new of real-code units (#502), in a scratch tree whose runners
# are stubs: each hashes the units it is given (a project's, when
# STAGED_PROJECTS names it), as tests/realcode/lib.sh does, and says so.
R2="$T/rctree/tests/staged/run.sh"; mkdir -p "$T/rctree/tests/staged" "$T/rctree/tests/realcode"
cp "$RUN" "$R2"
cat > "$T/rctree/tests/realcode/stub.sh" <<'STUB'
for e; do
  [ -z "${STAGED_PROJECTS:-}" ] || [[ " $STAGED_PROJECTS " == *" ${e%%/*} "* ]] || continue
  echo "$e $(printf '%s' "$e" | sha256sum | cut -c1-64)" >> "$STAGED_HASHES"
done
echo "$STUB_NAME" >> "$STAGED_HASHES.done"
STUB
echo 'STUB_NAME=run.sh . "$(dirname "$0")/stub.sh" P/a.c P/b.c Q/x.c' > "$T/rctree/tests/realcode/run.sh"
echo 'STUB_NAME=musl.sh . "$(dirname "$0")/stub.sh" M/m.c' > "$T/rctree/tests/realcode/musl.sh"
echo 'STUB_NAME=valkey.sh . "$(dirname "$0")/stub.sh"' > "$T/rctree/tests/realcode/valkey.sh"
RCO="$T/rco/oracle-realcode.txt"; mkdir -p "$T/rco"
rc2() { STAGED_ORACLERC="$RCO" GCC="${RC_GCC:-$T/bin/xcc}" LEAN_CFRONT="$T/bin/cf" bash "$R2" "$@" > "$T/out" 2>&1; rc=$?; }
rc2 --update-realcode "$T/bin/cf" 0000000
grep -v -e '^P/b\.c ' -e '^Q/' -e '^M/' "$RCO" > "$T/rco.o" && cp "$T/rco.o" "$RCO" && cp "$RCO" "$T/rco.before"
rc2 --record-new "the note" P/b.c Q/x.c; r1=$rc
want=$( { head -1 "$T/rco.before"; echo "# the note"
          { tail -n +2 "$T/rco.before"; for e in P/b.c Q/x.c; do echo "$e $(printf '%s' "$e" | sha256sum | cut -c1-64)"; done; } | sort; } )
if [ $r1 = 0 ] && [ "$(cat "$RCO")" = "$want" ] && rc2 --realcode && [ $rc = 0 ] && has "3 entries compared (3 files, 0 other configurations), 0 different, 1 newer"; then
  ok "--record-new adds real-code units, of a recorded project and of a new one, keeping the other lines"
else bad "--record-new adds real-code units, of a recorded project and of a new one, keeping the other lines" "$(cat "$T/out")" "$(cat "$RCO")"; fi
# Again with the same note, which is then not the last note line.
awk '!/^#/ && !d { print "# later note"; d = 1 } { print }' "$RCO" > "$T/rco.l" && cp "$T/rco.l" "$RCO"
rc2 --record-new "the note" M/m.c; r1=$rc
if [ $r1 = 0 ] && [ "$(grep -c -x -e '# the note' "$RCO")" = 2 ] && rc2 --realcode && [ $rc = 0 ] && has "4 entries compared (4 files, 0 other configurations), 0 different, 0 newer"; then
  ok "--record-new adds real-code units with a note the oracle has already"
else bad "--record-new adds real-code units with a note the oracle has already" "$(cat "$T/out")" "$(cat "$RCO")"; fi
# Its refusals change nothing.
r1=0; cp "$RCO" "$T/rco.before"
for c in "P/a.c:is already recorded" "P/zz.c:no unit P/zz.c" "aarch64:P/c.c:is not a corpus file" "host:P/c.c:recorded on another host"; do
  w=${c##*:}; e=${c%:*}; opt=--record-new; g=
  case $e in aarch64:*) opt=--record-new-aarch64; e=${e#*:} ;; host:*) g=/nonexistent/gcc; e=${e#*:} ;; esac
  RC_GCC=$g rc2 $opt n "$e"
  { [ $rc != 0 ] && has "$w" && cmp -s "$RCO" "$T/rco.before"; } || { r1=1; echo "  $c: $(cat "$T/out")"; }
done
if [ $r1 = 0 ]; then ok "--record-new refuses a recorded unit, one not hashed, the second target and another host, changing nothing"
else bad "--record-new refuses a recorded unit, one not hashed, the second target and another host, changing nothing"; fi

# Other configurations (#501): each a file's entry `PATH@OPTS`, from the
# configurations script (STAGED_CONFIGS, here a stub: tests/a.c in three,
# one its base, one twice, and one with a comma in a flag; tests/d.c and
# tests/l.c, by the Lean toolchain's directory, in one on the default
# target only; tests/long.c in one whose name is too long for a file).
V="$T/vcorpus/tests"; mkdir -p "$V/sub" "$T/vo" "$T/vo64" "$T/vdump"
echo 'int a;' > "$V/a.c"; echo 'int u; /* HOSTHDR */' > "$V/sub/_u.c"; echo 'int d; /* DIAG */' > "$V/d.c"
echo 'int l;' > "$V/l.c"; echo 'int long_;' > "$V/long.c"
cat > "$T/bin/cfgs.py" <<'EOF2'
import os, sys
croot, target, key = sys.argv[1:4]
if os.environ.get("CFGS_FAIL") in ("1", target) and key == "tests/a.c":
    sys.exit("boom")
native = target == "x86_64-linux"
c = {"tests/a.c": ["gnu17", "gnu17\t--reject=x,y", "c11", "c11"],
     "tests/sub/_u.c": ["c11", "gnu17\t--erase-enums"],
     "tests/d.c": ["gnu17\t--native"] if native else [],
     "tests/l.c": ["gnu17\t-I@LEANINC@"] if native else [],
     "tests/n.c": ["c11"],
     "tests/long.c": ["gnu17\t--" + "x" * 200],
     "tests/embed/fixture/c/src/m.c": ["c11"]}.get(key, [])
for l in c:
    print(l)
EOF2
vrun() {
  STAGED_CONFIGS="$T/bin/cfgs.py" STAGED_CORPUS_ROOT="$T/vcorpus" STAGED_ORACLE="$T/vo/oracle.txt" \
    STAGED_ORACLE64="$T/vo64/oracle-aarch64.txt" AARCH64_CC="${V_CC:-$T/bin/xcc}" STUB_ARGS_LOG="$T/args" LEAN_CFRONT="$T/bin/cf" run "$@"
}
VO="$T/vo/oracle.txt"; VO64="$T/vo64/oracle-aarch64.txt"
keys() { grep -v '^#' "$1" | cut -d' ' -f1 | paste -sd ' ' -; }
lx='tests/long.c@-std=gnu17,--'$(printf 'x%.0s' {1..200})
want="tests/a.c tests/a.c@-std=c11 tests/a.c@-std=gnu17,--reject=x,y tests/d.c tests/d.c@-std=gnu17,--native tests/l.c tests/l.c@-std=gnu17,-I@LEANINC@ tests/long.c $lx tests/sub/_u.c tests/sub/_u.c@-std=c11 tests/sub/_u.c@-std=gnu17,--erase-enums"
want64="tests/a.c tests/a.c@-std=c11 tests/a.c@-std=gnu17,--reject=x,y tests/d.c tests/l.c tests/long.c $lx tests/sub/_u.c tests/sub/_u.c@-std=c11 tests/sub/_u.c@-std=gnu17,--erase-enums"
# vruns FILE ARGS [aarch64]: the number of runs (but -E) of FILE with
# exactly the arguments ARGS before --cpp=internal.
vruns() {
  local a=; [ "${3:-}" = aarch64 ] && a=" --target=aarch64-linux --cc=$T/bin/xcc"
  awk -F '\t' -v p="$V/$1" -v w="$2$a --cpp=internal --emit=json --diagnostics=json ${1##*/}" '$1 == p && $3 == w { n++ } END { print n + 0 }' "$T/args"
}
: > "$T/args"
vrun --update "$T/bin/cf" 0000000; r1=$rc
vrun --update-aarch64 "$T/bin/cf" 0000000
if [ $r1 = 0 ] && [ $rc = 0 ] && [ "$(keys "$VO")" = "$want" ] && [ "$(keys "$VO64")" = "$want64" ] &&
   grep -q '^tests/sub/_u.c@-std=c11 [0-9a-f]* host$' "$VO" && grep -q '^tests/sub/_u.c@-std=gnu17,--erase-enums [0-9a-f]* host$' "$VO64" && grep -q '^tests/d.c@-std=gnu17,--native [0-9a-f]*$' "$VO" &&
   [ "$(vruns a.c '-std=gnu17 --reject=x,y')" = 2 ] && [ "$(vruns a.c -std=c11 aarch64)" = 2 ]; then
  ok "a recording records each other configuration as PATH@OPTS, once, on the targets that have it, with its own host flag"
else bad "a recording records each other configuration as PATH@OPTS, once, on the targets that have it, with its own host flag" "$(cat "$T/out")" "$(keys "$VO")" "$(keys "$VO64")"; fi
# A file that elaborates but whose -E run is refused is no evidence: the
# recording fails, changing nothing.
cp "$VO" "$T/v.b"
STUB_NO_E=1 vrun --update "$T/bin/cf" 0000000
if [ $rc != 0 ] && has "tests/a.c FAILED exit ? (the -E run exits 1: error: no -E" && cmp -s "$VO" "$T/v.b"; then
  ok "a recording whose -E run is refused fails"
else bad "a recording whose -E run is refused fails" "$(cat "$T/out")"; fi
cp "$VO" "$T/vgood"; cp "$VO64" "$T/vgood64"
: > "$T/args"
vrun
if [ $rc = 0 ] && has "staged elaboration oracle: 12 entries compared (5 files, 7 other configurations), 0 different, 0 newer" &&
   has "staged elaboration oracle, aarch64-linux: 10 entries compared (5 files, 5 other configurations), 0 different, 0 newer" &&
   [ "$(vruns a.c -std=c11)" = 1 ] && [ "$(vruns a.c -std=gnu17)" = 1 ] && [ "$(vruns a.c '-std=gnu17 --reject=x,y' aarch64)" = 1 ] &&
   [ "$(vruns d.c '-std=gnu17 --native' aarch64)" = 0 ]; then
  ok "the check runs and compares each other configuration once"
else bad "the check runs and compares each other configuration once" "$(cat "$T/out")"; fi
# A difference in another configuration fails the check; --rerecord of
# PATH@OPTS re-records that entry alone, of PATH the file's every entry.
z=$(printf '0%.0s' {1..64})
vbreak() { local k; cp "$T/vgood" "$VO"; for k; do sed -i "s|^$k [0-9a-f]*|$k $z|" "$VO"; done; }
vbreak 'tests/a.c@-std=c11'
vrun
if [ $rc != 0 ] && has "differs from the pre-split elaborator's on:" && grep -q -x 'tests/a.c@-std=c11' "$T/out" &&
   has "12 entries compared (5 files, 7 other configurations), 1 different"; then
  ok "a difference in another configuration fails the check"
else bad "a difference in another configuration fails the check" "$(cat "$T/out")"; fi
vbreak 'tests/a.c@-std=c11' 'tests/a.c@-std=gnu17,--reject=x,y'
vrun --rerecord test 'tests/a.c@-std=c11'
if [ $rc = 0 ] && has "oracle: 1 entries of oracle.txt re-recorded" && grep -v -x '# test' "$VO" | grep -q "^tests/a.c@-std=gnu17,--reject=x,y $z" &&
   [ "$(grep -v -x '# test' "$VO" | grep -v '^tests/a.c@-std=gnu17,--reject=x,y ')" = "$(grep -v '^tests/a.c@-std=gnu17,--reject=x,y ' "$T/vgood")" ] &&
   [ "$(grep -v -x '# test' "$VO64")" = "$(cat "$T/vgood64")" ]; then
  ok "--rerecord of PATH@OPTS re-records that entry alone"
else bad "--rerecord of PATH@OPTS re-records that entry alone" "$(cat "$T/out")" "$(cat "$VO")"; fi
vbreak 'tests/a.c@-std=c11' 'tests/a.c@-std=gnu17,--reject=x,y' 'tests/a.c'
cp "$T/vgood64" "$VO64"
vrun --rerecord test tests/sub/../a.c 'tests/a.c@-std=c11'
if [ $rc = 0 ] && has "oracle: 3 entries of oracle.txt re-recorded" && has "oracle: 3 entries of oracle-aarch64.txt re-recorded" &&
   [ "$(grep -v -x '# test' "$VO")" = "$(cat "$T/vgood")" ]; then
  ok "--rerecord of PATH re-records its entry and its other configurations', each once"
else bad "--rerecord of PATH re-records its entry and its other configurations', each once" "$(cat "$T/out")" "$(cat "$VO")"; fi
# --record-new of PATH@OPTS adds that entry where the target has it; it
# refuses (changing nothing) one recorded, a file recorded in some
# configuration named by its path, a configuration no target has, and one
# of a file not recorded; and adds a new file in all its configurations.
r1=0
grep -v -e '^tests/a.c@-std=c11 ' -e '^tests/d.c@' "$T/vgood" > "$VO"; grep -v -e '^tests/a.c@-std=c11 ' "$T/vgood64" > "$VO64"
cp "$VO" "$T/v.b"; cp "$VO64" "$T/v.b64"
echo 'int n;' > "$V/n.c"
for c in "tests/a.c:already recorded" "tests/sub/_u.c@-std=c11:already recorded" "tests/a.c@-std=gnu99:a configuration of no target" \
         "tests/n.c@-std=c11:tests/n.c is not recorded: add it by its path"; do
  vrun --record-new n "${c%%:*}"
  { [ $rc != 0 ] && has "${c#*:}" && cmp -s "$VO" "$T/v.b" && cmp -s "$VO64" "$T/v.b64"; } || { r1=1; echo "  $c: $(cat "$T/out")"; }
done
if [ $r1 = 0 ]; then ok "--record-new refuses a recorded entry, a configuration no target has, and one of a file not recorded"
else bad "--record-new refuses a recorded entry, a configuration no target has, and one of a file not recorded"; fi
vrun --record-new test 'tests/a.c@-std=c11' 'tests/d.c@-std=gnu17,--native'
if [ $rc = 0 ] && has "oracle: 2 entries added to oracle.txt" && has "oracle: 1 entries added to oracle-aarch64.txt" &&
   [ "$(grep -v -x '# test' "$VO")" = "$(cat "$T/vgood")" ] && [ "$(grep -v -x '# test' "$VO64")" = "$(cat "$T/vgood64")" ]; then
  ok "--record-new of PATH@OPTS adds the entry where the target has it"
else bad "--record-new of PATH@OPTS adds the entry where the target has it" "$(cat "$T/out")" "$(cat "$VO")"; fi
cp "$T/vgood" "$VO"; cp "$T/vgood64" "$VO64"
vrun --record-new test tests/n.c
if [ $rc = 0 ] && grep -q '^tests/n.c@-std=c11 ' "$VO" && grep -q '^tests/n.c@-std=c11 ' "$VO64" &&
   [ "$(grep -v -x -e '# test' -e 'tests/n.c [0-9a-f]*' -e 'tests/n.c@-std=c11 [0-9a-f]*' "$VO")" = "$(cat "$T/vgood")" ]; then
  ok "--record-new of a new file adds it in all its configurations"
else bad "--record-new of a new file adds it in all its configurations" "$(cat "$T/out")" "$(cat "$VO")"; fi
rm -f "$V/n.c"; cp "$T/vgood" "$VO"; cp "$T/vgood64" "$VO64"
# --list: every entry and its options, without a run.
: > "$T/args"
vrun --list
if [ $rc = 0 ] && [ ! -s "$T/args" ] && grep -q -x -F "tests/a.c@-std=gnu17,--reject=x,y	-std=gnu17 --reject=x,y" "$T/out" &&
   grep -q -x -F "aarch64-linux tests/a.c@-std=c11	-std=c11" "$T/out" && ! grep -q '^aarch64-linux tests/d.c@' "$T/out" &&
   [ "$(grep -c . "$T/out")" = 22 ]; then
  ok "--list prints every entry and its options without a run"
else bad "--list prints every entry and its options without a run" "$(cat "$T/out")"; fi
# A failure of the configurations script fails the file's run, --list,
# and --record-new of one of the file's configurations, though the other
# target lists it.
CFGS_FAIL=1 vrun
if [ $rc != 0 ] && has "tests/a.c FAILED exit ? (tests/staged/configs.py: boom)"; then ok "a failed configurations script fails the run"
else bad "a failed configurations script fails the run" "$(cat "$T/out")"; fi
CFGS_FAIL=1 vrun --list
if [ $rc != 0 ] && has "FAIL --list: the configurations of some files cannot be listed:"; then ok "a failed configurations script fails --list"
else bad "a failed configurations script fails --list" "$(cat "$T/out")"; fi
grep -v '^tests/a.c@-std=c11 ' "$T/vgood" > "$VO"; grep -v '^tests/a.c@-std=c11 ' "$T/vgood64" > "$VO64"
cp "$VO" "$T/v.b"; cp "$VO64" "$T/v.b64"
CFGS_FAIL=x86_64-linux vrun --record-new n 'tests/a.c@-std=c11'
if [ $rc != 0 ] && has "the run of the frontend failed: tests/a.c FAILED" && cmp -s "$VO" "$T/v.b" && cmp -s "$VO64" "$T/v.b64"; then
  ok "--record-new of PATH@OPTS fails, changing nothing, where the configurations cannot be listed"
else bad "--record-new of PATH@OPTS fails, changing nothing, where the configurations cannot be listed" "$(cat "$T/out")"; fi
cp "$T/vgood" "$VO"; cp "$T/vgood64" "$VO64"
# -I@LEANINC@ in another configuration is the `lean` rule's directory,
# named @LEANINC@ in what is hashed; without one the run fails.
lvh() { awk '$1 == "tests/l.c@-std=gnu17,-I@LEANINC@" { print $2 }' "$1"; }
STUB_ECHO_ARGS=1 vrun --update "$T/bin/cf" 0000000; r1=$rc; cp "$VO" "$T/v.echo"
STUB_ECHO_ARGS=1 STAGED_LEAN_INCLUDE="$T/lean22" V_CC=/nonexistent/xcc vrun
if [ $r1 = 0 ] && [ $rc = 0 ] && has "12 entries compared (5 files, 7 other configurations), 0 different" &&
   [ -n "$(lvh "$T/v.echo")" ] && [ "$(lvh "$T/v.echo")" != "$(lvh "$T/vgood")" ]; then
  ok "the Lean toolchain's directory in another configuration is not in the hash"
else bad "the Lean toolchain's directory in another configuration is not in the hash" "$(cat "$T/out")"; fi
cp "$T/vgood" "$VO"
STAGED_LEAN_INCLUDE="$T/nolean" vrun
if [ $rc != 0 ] && has "tests/l.c@-std=gnu17,-I@LEANINC@ FAILED exit ? (no Lean toolchain"; then
  ok "without the Lean toolchain's headers, the other configuration that names them fails"
else bad "without the Lean toolchain's headers, the other configuration that names them fails" "$(cat "$T/out")"; fi
# STAGED_DUMP keeps another configuration's output by its key; a name
# longer than 200 bytes is cut and ends with the key's digest.
STAGED_DUMP="$T/vdump" vrun
ln=$(ls "$T/vdump" | grep '^tests%2Flong\.c@')
lh=$(printf '%s' "${lx//\//%2F}" | sha256sum | cut -c1-16)
if [ $rc = 0 ] && [ -e "$T/vdump/tests%2Fa.c@-std=gnu17,--reject=x,y" ] && [ -e "$T/vdump/aarch64-linux%2Ftests%2Fa.c@-std=c11" ] &&
   [ ${#ln} = 200 ] && [ "${ln: -17}" = "#$lh" ] &&
   grep -q "^$lx $(sha256sum < "$T/vdump/$ln" | cut -c1-64)\$" "$VO"; then
  ok "STAGED_DUMP keeps another configuration's output, under a name cut to 200 bytes"
else bad "STAGED_DUMP keeps another configuration's output, under a name cut to 200 bytes" "$(ls "$T/vdump")" "$(cat "$T/out")"; fi
# Another configuration of a file the `manifest` rule runs from its
# manifest's directory is run from the file's own, by its name.
: > "$T/args"
# (The outputs were last recorded with the stub echoing its arguments.)
FL_CONFIGS="$T/bin/cfgs.py" STUB_ECHO_ARGS=1 STAGED_LEAN_INCLUDE="$T/lean22" LEAN_CFRONT="$T/bin/cf" FL_CC=/nonexistent/xcc fl
mruns() { awk -F '\t' -v p="$F/embed/fixture/c/src/m.c" -v w="$1 --cpp=internal --emit=json --diagnostics=json $2" '$1 == p && $3 == w { n++ } END { print n + 0 }' "$T/args"; }
if [ $rc = 0 ] && has "1 newer" && [ "$(mruns '-std=gnu11 -Iinc2 -Iinc' src/m.c)" = 1 ] && [ "$(mruns -std=c11 m.c)" = 1 ]; then
  ok "another configuration of a manifest's file runs in the file's directory"
else bad "another configuration of a manifest's file runs in the file's directory" "$(cat "$T/out")"; fi
# The rules of tests/staged/configs.py: a rejected fixture of
# tests/profile/fail under its class, all classes, none, and the others;
# tests/profile/ok's ldbl64 run on the default target only; a unit of
# tests/interp/multi with and without --erase-enums, but with expect-ub.
cfg() { python3 -I "$HERE/configs.py" "$1" "$2" "$3" | tr '\t' ' ' | paste -sd '|' -; }
C="$T/ccorpus"; mkdir -p "$C/tests/profile/fail" "$C/tests/profile/ok" "$C/tests/interp/multi/p" "$C/tests/interp/multi/u"
echo '/* expect: profile.vla at 1:1 */' > "$C/tests/profile/fail/v.c"
echo 'int o;' > "$C/tests/profile/ok/o.c"
echo 'int p;' > "$C/tests/interp/multi/p/a.c"; echo 'int u;' > "$C/tests/interp/multi/u/a.c"; echo 'x' > "$C/tests/interp/multi/u/expect-ub"
pf=$(cfg "$C" x86_64-linux tests/profile/fail/v.c); pf64=$(cfg "$C" aarch64-linux tests/profile/fail/v.c)
po=$(cfg "$C" x86_64-linux tests/profile/ok/o.c); po64=$(cfg "$C" aarch64-linux tests/profile/ok/o.c)
if [[ $pf == "gnu17 --reject=vla|gnu17 --reject=all|gnu17|gnu17 --reject="* ]] && [ "$pf" = "$pf64" ] &&
   [[ ${pf##*|} != *vla* ]] && [[ ${pf##*|} == *atomics* ]] &&
   [[ $po == *"--target=x86_64-linux-ldbl64 --reject=all"* ]] && [[ $po64 != *ldbl64* ]] &&
   [ "$(cfg "$C" x86_64-linux tests/interp/multi/p/a.c)" = "gnu17|gnu17 --erase-enums" ] &&
   [ "$(cfg "$C" aarch64-linux tests/interp/multi/u/a.c)" = "gnu17" ]; then
  ok "configs.py gives profile/fail's classes, profile/ok's native runs and interp/multi's erasure"
else bad "configs.py gives profile/fail's classes, profile/ok's native runs and interp/multi's erasure" "$pf" "$po" "$po64"; fi
# The real code's other configurations (tests/realcode/lib.sh,
# staged_hash_config): the entry LABEL/FILE@OPTS, of the run with those
# options, added to STAGED_HASHES; and run.sh ignores the caller's
# STAGED_CONFIG and STAGED_LIST.
(
  export CFRONTEND_REALCODE_CACHE="$T/rc" STAGED_WORK="$T/corpus" GCC=gcc
  # shellcheck source=../realcode/lib.sh
  source "$HERE/../realcode/lib.sh"
  BIN="$T/bin/cf"
  b=$(staged_hash L "$T/corpus/tests" gnu17 -- a.c | cut -d' ' -f2)
  l=$(STAGED_CONFIG=1 staged_hash L "$T/corpus/tests" gnu17 --reject=x,y -DZ= -- a.c) && [ "$l" = "L/a.c@-std=gnu17,--reject=x,y,-DZ= $b" ] || exit 1
  STAGED_HASHES="$work/h"; : > "$STAGED_HASHES"
  staged_hash_config L "$T/corpus/tests" c11 -- a.c && [ "$(cut -d' ' -f1 "$STAGED_HASHES")" = "L/a.c@-std=c11" ] || exit 2
  exit 0
)
r=$?
cp "$T/good" "$STAGED_ORACLE"
STAGED_CONFIG=1 STAGED_LIST=1 LEAN_CFRONT="$T/bin/cf" run
if [ $r = 0 ] && [ $rc = 0 ] && has "4 entries compared (4 files, 0 other configurations), 0 different"; then
  ok "the real code's other configurations are entries LABEL/FILE@OPTS; the caller's STAGED_CONFIG and STAGED_LIST do nothing"
else bad "the real code's other configurations are entries LABEL/FILE@OPTS; the caller's STAGED_CONFIG and STAGED_LIST do nothing" "case $r" "$(cat "$T/out")"; fi

# STAGED_DUMP (tests/staged/bijection.sh): the check keeps each output it
# hashes, by entry (`/` as `%2F`, `%` as `%25`), and the kept bytes are
# those hashed; so does the real code's hashing.
mkdir -p "$T/dump"
STAGED_DUMP="$T/dump" LEAN_CFRONT="$T/bin/cf" run
k=$(ls "$T/dump" | tr '\n' ' ')
h=$(sha256sum < "$T/dump/tests%2Fsub%2Fd.c" | cut -c1-64)
if [ "$k" = "tests%2FB.c tests%2Fa.c tests%2Fsub%2F_u.c tests%2Fsub%2Fd.c " ] && grep -q "^tests/sub/d.c $h\$" "$T/good"; then
  ok "STAGED_DUMP keeps the outputs the check hashes"
else bad "STAGED_DUMP keeps the outputs the check hashes" "kept: $k" "$(cat "$T/out")"; fi
mkdir -p "$T/dumprc"
l=$(cd "$T" && export BIN="$T/bin/cf" GCC=/nonexistent/gcc STAGED_WORK="$T" STAGED_DUMP="$T/dumprc" &&
  printf 'a.c\0' | python3 -I "$HERE/../realcode/staged_hash.py" L "$T/corpus/tests" gnu17 1)
if [ -n "$l" ] && [ "$l" = "L/a.c $(sha256sum < "$T/dumprc/L%2Fa.c" | cut -c1-64)" ]; then
  ok "STAGED_DUMP keeps the bytes the real code's hashing hashes"
else bad "STAGED_DUMP keeps the bytes the real code's hashing hashes" "$l" "$(ls "$T/dumprc")"; fi
# tests/staged/bijection.sh (Codex review of #405): with a binary given
# relative to the current directory, every pair compared; a capture in
# which runs of the frontend fail (in both runs alike) fails, not passes.
cp "$T/good" "$STAGED_ORACLE"
bij() { (cd "$T" && bash "$HERE/bijection.sh" "$@") > "$T/out" 2>&1; rc=$?; }
bij bin/cf bin/cf "$T/bij1"
if [ $rc = 0 ] && has "bijection: 4 pairs: 4 byte-identical"; then ok "bijection.sh compares every pair, with relative binaries"
else bad "bijection.sh compares every pair, with relative binaries" "$(cat "$T/out")"; fi
STUB_MODE=segv bij bin/cf bin/cf "$T/bij2"
if [ $rc != 0 ] && has "did not hash every entry"; then ok "bijection.sh fails when the runs do not hash every entry"
else bad "bijection.sh fails when the runs do not hash every entry" "$(cat "$T/out")"; fi
# The bijection checker (issue #405) accepts a renaming of generated keys
# and rejects each corruption of it (tests/staged/bijection.py).
if python3 -I "$HERE/bijection.py" --self-test > "$T/bij" 2>&1 && ! grep -q '^FAIL' "$T/bij"; then
  ok "the bijection checker accepts a renaming and rejects its corruptions"
else bad "the bijection checker accepts a renaming and rejects its corruptions" "$(grep -v '^ok' "$T/bij" | head -5)"; fi

echo "staged self-test: $pass passed, $failed failed"
[ $failed = 0 ]
