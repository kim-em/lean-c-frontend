#!/usr/bin/env bash
# The pre-split oracle of staged elaboration (PLAN.md, milestone 18 and
# Testing): the AST JSON, the diagnostics (as JSON) and the exit status of
# `--emit=json --diagnostics=json`, with the built-in preprocessor (and the
# dialect and flags each file's suite gives it: STAGED_FLAG_TABLE, `one`),
# must hash to what the elaborator before the split gave:
#  - on every C file of the corpus (tests/**/*.c but tests/realcode;
#    tests/aarch64/guest_preload.c, which only GCC builds for its suites,
#    is in it since #533, as tests/cpp/agree.sh elaborates it), for the
#    default target, in its base configuration
#    (the entry `PATH`) and in each other configuration some suite runs it
#    in (the entry `PATH@OPTS`, #501: tests/staged/configs.py, `one`), as
#    recorded in
#    tests/staged/oracle.txt, whose header records the host compiler and C
#    library (with others, only the entries that depend on no header of
#    the host are compared, and the run says so: an entry that includes a
#    header of the host, directly or through the frontend's own headers,
#    has a third field, `host`, found when recording: its preprocessed text
#    names one, by its absolute path, in a line marker, or its hash
#    changes with the length of the path of the frontend's own headers;
#    the check excludes the entries so recorded, and nothing else);
#  - on the same files but tests/ldbl64 (x86-64 fixtures) for the second
#    target (--target=aarch64-linux, with the cross compiler $AARCH64_CC,
#    default aarch64-linux-gnu-gcc, as tests/aarch64/run.sh; skipped, and
#    said so, without one), as recorded in tests/staged/oracle-aarch64.txt
#    (with another cross compiler, the entries without `host`);
#  - with --realcode, on every translation unit of the real code
#    (tests/realcode/run.sh, musl.sh and valkey.sh, each unit with its
#    project's flags, and the projects' excluded files: c-testsuite's
#    since #502; and, since #501, the units some suite elaborates in
#    another configuration again in it, as the entry LABEL/FILE@OPTS:
#    sqlite3.c in the two of tests/realcode/run.sh, under
#    --reject=atomics, with and without -DSQLITE_MEMORY_BARRIER=, such as
#    `SQLite/sqlite3.c@-std=gnu17,--reject=atomics`, and SQLite's and
#    Lua's units as tests/cpp/agree.sh elaborates them, with
#    -DSQLITE_THREADSAFE=0 and -DLUA_USE_JUMPTABLE=0; its other projects'
#    flags are their runners'), as recorded in
#    tests/staged/oracle-realcode.txt. The real code includes the host's
#    system headers, so these hashes hold on a host with the same ones: the
#    file records the host's GCC and C library, and on another host the
#    check is skipped (and says so) before any project is run. Every
#    runner must hash all its units, or the run fails (and records
#    nothing).
# A run of the frontend counts only when it ends as the frontend ends: with
# 0, or 1 and its diagnostics, and neither an uncaught exception nor a
# panic. A failure to launch it, a timeout or a crash fails the check (it
# is never a hash, nor an exemption), and fails a recording, which then
# changes nothing. A recording is prepared in full, every file it changes
# written beside it, and only then published, each file renamed into
# place; any failure is the script's. Keys are sorted and joined in the C
# locale. tests/staged/selftest.sh checks these properties with stub
# binaries.
# Because the recorded hashes come from another binary, a change to
# lowering that changes `elaborate` and `lower` alike cannot pass by
# agreeing with itself.
#
# Usage: run.sh                   check the built lean-cfront (or $LEAN_CFRONT)
#        run.sh --realcode        check the real code (fetches it, as
#                                 tests/realcode/run.sh does)
#        run.sh --update BIN REV  record the corpus outputs of BIN, a
#                                 lean-cfront built at commit REV (named in
#                                 the first line), for the default target
#        run.sh --update-aarch64 BIN REV    the second target's (needs the
#                                 cross compiler)
#        run.sh --update-realcode BIN REV   the real code's
#        run.sh --realcode PROJECT...       check only the real code of the
#                                 projects named (their units' labels, such
#                                 as Lua)
#        run.sh --rerecord NOTE ENTRY...    re-record only the entries named,
#                                 with the built lean-cfront (or
#                                 $LEAN_CFRONT): a corpus file (its path,
#                                 from the repository's root or absolute,
#                                 such as tests/elab/ok/vla.c: its entry
#                                 and those of its other configurations
#                                 recorded; or one of these, PATH@OPTS,
#                                 alone) in oracle.txt
#                                 and oracle-aarch64.txt, where it is
#                                 recorded and this host has the compiler
#                                 the header records (each other skipped,
#                                 and said so; an entry re-recorded in
#                                 neither fails); a real-code unit
#                                 (LABEL/FILE, as recorded, such as
#                                 Lua/lvm.c) in oracle-realcode.txt,
#                                 running only its projects (and failing on
#                                 another host). Each entry once, however
#                                 it is spelt. Each file changed gets the
#                                 line `# NOTE`, after its header and the
#                                 earlier such lines: NOTE says which
#                                 binary, and why
#        run.sh --rerecord-aarch64 NOTE FILE...
#                                 the same, for the second target only
#                                 (failing without the cross compiler the
#                                 header records)
#        run.sh --record-new NOTE ENTRY...  add entries for corpus files
#                                 that the oracle does not record yet
#                                 (newer than the oracle: a path, the
#                                 entries of all the file's configurations,
#                                 none recorded yet), or for a configuration
#                                 of a file it records that it does not
#                                 record yet (PATH@OPTS, added where the
#                                 target has that configuration and
#                                 records the file), with the built
#                                 lean-cfront (or $LEAN_CFRONT): in
#                                 oracle.txt and oracle-aarch64.txt, for
#                                 each target whose corpus has the file
#                                 (`files`, `files64`) and whose compiler
#                                 this host has as the header records
#                                 (each other skipped, and said so; a file
#                                 added to neither fails). A file already
#                                 recorded in either fails, as does one
#                                 that is not a corpus file of the target:
#                                 nothing is added. An ENTRY that is a
#                                 real-code unit (LABEL/FILE, #502) is
#                                 added to oracle-realcode.txt, running
#                                 only its projects (failing on another
#                                 host, or when one is recorded already or
#                                 its runner does not hash it).
#                                 The header, the earlier `# NOTE` lines
#                                 and every recorded entry stay as they
#                                 are, byte for byte: the new entries are
#                                 placed in order among them, and each
#                                 file changed gets the line `# NOTE`, as
#                                 with --rerecord
#        run.sh --record-new-aarch64 NOTE FILE...
#                                 the same, for the second target only
#                                 (a file recorded in oracle-aarch64.txt
#                                 fails; failing without the cross
#                                 compiler the header records)
#        run.sh --update-realcode-entries BIN NOTE ENTRY...
#                                 the same as `LEAN_CFRONT=BIN run.sh
#                                 --rerecord NOTE ENTRY...` (the real-code
#                                 interface, kept)
#        run.sh --fingerprints          print the compiler and C library
#                                 fingerprints the headers compare
#        run.sh --list            print every corpus entry a check computes,
#                                 and its options, without running the
#                                 frontend (the second target's after
#                                 `aarch64-linux `, with the cross compiler)
# STAGED_ORACLE, STAGED_ORACLE64 and STAGED_ORACLERC (the oracle files),
# STAGED_CORPUS_ROOT (the directory whose tests/ is the corpus) and
# STAGED_CONFIGS (the script that gives the other configurations, `one`)
# are for the self-test.
# An intended change of output re-records the oracle with --update, in a
# commit that lists the files whose hashes change and why; for an AST
# change made on purpose, only the affected entries are re-recorded (with
# --rerecord), with the branch's binary, once each file's change is checked
# to be exactly the intended one. Files added to the corpus since the
# recording are added with --record-new, once each one's output is checked
# against main's.
set -uo pipefail
# One collation for sorting, recording and joining.
export LC_ALL=C
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
# (The oracle files, and the root of the corpus, can be others, for the
# self-test.)
ORACLE="${STAGED_ORACLE:-$ROOT/tests/staged/oracle.txt}"
ORACLE64="${STAGED_ORACLE64:-$ROOT/tests/staged/oracle-aarch64.txt}"
ORACLERC="${STAGED_ORACLERC:-$ROOT/tests/staged/oracle-realcode.txt}"
CROOT="${STAGED_CORPUS_ROOT:-$ROOT}"
mode=check
# (--record-new: the re-recording of entries not yet recorded.)
RNEW=
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
case "${1:-}" in
  --update) mode=update; BIN=$2; REV=$3 ;;
  --realcode) mode=realcode; shift; STAGED_PROJECTS="$*" ;;
  --update-aarch64) mode=update-aarch64; BIN=$2; REV=$3 ;;
  --update-realcode) mode=update-realcode; BIN=$2; REV=$3 ;;
  --rerecord) mode=rerecord; RTARGETS=all; NOTE=${2:-}; RENTRIES=("${@:3}") ;;
  --rerecord-aarch64) mode=rerecord; RTARGETS=aarch64; NOTE=${2:-}; RENTRIES=("${@:3}") ;;
  --record-new) mode=rerecord; RNEW=1; RTARGETS=all; NOTE=${2:-}; RENTRIES=("${@:3}") ;;
  --record-new-aarch64) mode=rerecord; RNEW=1; RTARGETS=aarch64; NOTE=${2:-}; RENTRIES=("${@:3}") ;;
  --update-realcode-entries) mode=rerecord; RTARGETS=all; BIN=${2:-}; NOTE=${3:-}; RENTRIES=("${@:4}") ;;
  --fingerprints) mode=fingerprints ;;
  --list) mode=list ;;
esac
work="$(mktemp -d)" || { echo "FAIL: no temporary directory"; exit 1; }
# The frontend's own headers go into a private directory of one length
# (below), removed with the rest.
hdirs=()
trap 'rm -rf "$work" "${hdirs[@]}"' EXIT

# The compiler fingerprints, which the recording headers hold.
# ccver CC: GCC's full version, or the first line of Clang's --version
# (Clang rejects -dumpfullversion).
ccver() {
  local v
  v=$("$1" --version 2>/dev/null | head -1)
  case $v in
    *clang*) echo "$v" ;;
    *) "$1" -dumpfullversion 2>/dev/null || echo none ;;
  esac
}
# The host's system headers, which the real code includes.
host() { echo "host: $(ccver "${GCC:-gcc}") / $(ldd --version 2>/dev/null | head -1)"; }
# The host compiler (`cc`, the frontend's default `--cc`), whose headers
# the default target's runs include, and the C library.
native() { echo "native: cc $(ccver cc) $(cc -dumpmachine 2>/dev/null || echo none) / $(ldd --version 2>/dev/null | head -1)"; }
AARCH64_CC="${AARCH64_CC:-aarch64-linux-gnu-gcc}"
# The cross compiler, whose headers the second target's runs include.
cross() { echo "cross: $(basename "$AARCH64_CC") $(ccver "$AARCH64_CC")"; }
if [ $mode = fingerprints ]; then native; cross; host; exit 0; fi

# stage ORACLE: STAGEFILE, the copy of ORACLE that a recording changes
# ($work), made from ORACLE the first time (an empty file if there is
# none); publish: every staged copy into place.
staged=()
# stagefile ORACLE: its staged copy, named by ORACLE's whole path (two
# oracles may share a basename).
stagefile() { echo "$work/stage.$(printf '%s' "$1" | sha256sum | cut -c1-16)"; }
# (What a re-recording changed, said once it is published.)
rdone=()
stage() {
  STAGEFILE=$(stagefile "$1")
  if [ ! -e "$STAGEFILE" ]; then
    if [ -e "$1" ]; then cp "$1" "$STAGEFILE" || { echo "FAIL: cannot read $1"; return 1; }
    else : > "$STAGEFILE" || return 1
    fi
    staged+=("$1")
  fi
}
# publish: each staged file is written beside its oracle, and once all are,
# renamed into place; a failure leaves every oracle as it was (but for the
# renames already made, should a later one fail) and fails.
publish() {
  local o t tmps=()
  for o in "${staged[@]}"; do
    t=$(mktemp "$o.XXXXXX") && cat "$(stagefile "$o")" > "$t" && chmod 644 "$t" ||
      { echo "FAIL: cannot write beside $o"; rm -f "${tmps[@]}" "$t"; return 1; }
    tmps+=("$t")
  done
  local i=0
  for o in "${staged[@]}"; do
    mv -f "${tmps[$i]}" "$o" || { echo "FAIL: cannot replace $o"; rm -f "${tmps[@]:$i}"; return 1; }
    i=$((i + 1))
  done
}
# put_entry FILE LINE: LINE replaces the entry of its path in FILE.
put_entry() {
  awk -v l="$2" 'BEGIN { split(l, a, " ") } $1 == a[1] { print l; next } { print }' "$1" > "$work/o" &&
    cat "$work/o" > "$1"
}
# add_entries FILE NEW: the entries of NEW (not in FILE) are placed among
# FILE's, in order (C locale, by path), after its header and note lines,
# which stay as they are.
add_entries() {
  { grep '^#' "$1"; { grep -v '^#' "$1"; cat "$2"; } | sort -t ' ' -k1,1; } > "$work/o" &&
    cat "$work/o" > "$1"
}
# note FILE LINE: LINE is added after FILE's recording header and the
# earlier such lines.
note() {
  awk -v l="$2" 'NR > 1 && !done && !/^#/ { print l; done = 1 } { print } END { if (!done) print l }' "$1" > "$work/o" &&
    cat "$work/o" > "$1"
}
# unnote FILE LINE: FILE without the line `note` added, the last of its
# leading `#` lines, which must be LINE (an earlier note may have the same
# text); fails otherwise.
unnote() {
  awk -v l="$2" 'NR == FNR { if (!stop && /^#/) n = FNR; else stop = 1; next }
    FNR == n { if ($0 != l) bad = 1; next } { print } END { exit bad || !n }' "$1" "$1"
}
# The corpus files the oracle records (by absolute path).
files() {
  find "$CROOT/tests" -name '*.c' -not -path '*/realcode/*' | sort
}
# The files of the second target: the corpus but tests/ldbl64, whose
# fixtures are for x86-64's -mlong-double-64, which aarch64-linux refuses
# before reading the input (so their hashes would not test elaboration).
files64() { files | grep -v '/ldbl64/'; }
if [ $mode = rerecord ]; then
  # The option, in messages.
  ropt=--rerecord; [ -n "$RNEW" ] && ropt=--record-new
  [ $RTARGETS = aarch64 ] && ropt=$ropt-aarch64
  rnone="nothing re-recorded"; [ -n "$RNEW" ] && rnone="nothing added"
  # The note and the entries, checked before anything is run: corpus files
  # (tests/..., or absolute, or ./tests/...: each once) and real-code units.
  [ -n "$NOTE" ] || { echo "FAIL $ropt: no note"; exit 1; }
  [ ${#RENTRIES[@]} -gt 0 ] || { echo "FAIL $ropt: no entries"; exit 1; }
  RFILES=(); RCENTRIES=()
  declare -A rseen=()
  # (--record-new: the corpus keys of the target, `files` or `files64`.)
  if [ -n "$RNEW" ]; then
    if [ $RTARGETS = aarch64 ]; then files64; else files; fi |
      awk -v r="$CROOT/" 'index($0, r) == 1 { print substr($0, length(r) + 1) }' > "$work/keys" ||
      { echo "FAIL $ropt: cannot list the corpus"; exit 1; }
  fi
  for e in "${RENTRIES[@]}"; do
    e=${e#"$CROOT"/}; while [ "${e#./}" != "$e" ]; do e=${e#./}; done
    # A corpus file by its key: its path from the root, `..` and `.`
    # resolved (without following links), so that each is named once; and
    # after it, for another configuration of the file, `@OPTS` (#501).
    case $e in
      tests/*)
        ecfg=; case $e in *@*) ecfg=@${e#*@}; e=${e%%@*} ;; esac
        e=$(realpath -m -s --relative-to="$CROOT" "$CROOT/$e")$ecfg || { echo "FAIL $ropt: cannot resolve $e"; exit 1; } ;;
    esac
    [ -n "${rseen[$e]:-}" ] && continue
    rseen[$e]=1
    case $e in
      tests/*)
        [ -f "$CROOT/${e%%@*}" ] || { echo "FAIL $ropt: no file ${e%%@*}"; exit 1; }
        if [ $RTARGETS = aarch64 ]; then ros=("$ORACLE64"); else ros=("$ORACLE" "$ORACLE64"); fi
        if [ -n "$RNEW" ]; then
          # A file of the corpus (`files`; for the second target only,
          # `files64`), recorded in no oracle concerned: a file, in no
          # configuration (none of its entries); another configuration of
          # one, that entry (whether the file has it on a target is known
          # once it has run, below).
          grep -q -x -F -- "${e%%@*}" "$work/keys" ||
            { echo "FAIL $ropt: ${e%%@*} is not a file of the corpus the oracle records"; exit 1; }
          for o in "${ros[@]}"; do
            [ -e "$o" ] || continue
            awk -v e="$e" '!/^#/ && ($1 == e || (e !~ /@/ && index($1, e "@") == 1)) { found = 1 } END { exit !found }' "$o" &&
              { echo "FAIL $ropt: $e is already recorded in $(basename "$o")"; exit 1; }
          done
          # (Another configuration, of a file recorded: a file not yet
          # recorded is added by its path, with all its configurations.)
          if [ "$e" != "${e%%@*}" ]; then
            awk -v e="${e%%@*}" '!/^#/ && $1 == e { found = 1 } END { exit !found }' "${ros[@]}" 2>/dev/null ||
              { echo "FAIL $ropt: ${e%%@*} is not recorded: add it by its path, with all its configurations"; exit 1; }
          fi
        else
          awk -v e="$e" '!/^#/ && $1 == e { found = 1 } END { exit !found }' "${ros[@]}" 2>/dev/null ||
            { echo "FAIL --rerecord: $e is not recorded"; exit 1; }
        fi
        RFILES+=("$e") ;;
      *)
        [ $RTARGETS = all ] || { echo "FAIL $ropt: $e is not a corpus file (tests/...)"; exit 1; }
        if [ -n "$RNEW" ]; then
          # A real-code unit (LABEL/FILE) not recorded yet (#502); that its
          # project's runner hashes it is checked once it has run.
          [[ $e =~ ^[A-Za-z0-9_.+-]+/[^[:space:]]+$ ]] ||
            { echo "FAIL $ropt: $e is neither a corpus file (tests/...) nor a real-code unit (LABEL/FILE)"; exit 1; }
          awk -v e="$e" '!/^#/ && $1 == e { found = 1 } END { exit !found }' "$ORACLERC" 2>/dev/null &&
            { echo "FAIL $ropt: $e is already recorded in $(basename "$ORACLERC")"; exit 1; }
        else
          awk -v e="$e" '!/^#/ && $1 == e { found = 1 } END { exit !found }' "$ORACLERC" 2>/dev/null ||
            { echo "FAIL --rerecord: $e is not recorded"; exit 1; }
        fi
        RCENTRIES+=("$e") ;;
    esac
  done
  # The real code is run for the projects of its entries only.
  [ ${#RCENTRIES[@]} = 0 ] || STAGED_PROJECTS=$(printf '%s\n' "${RCENTRIES[@]}" | sed 's#/.*##' | sort -u | paste -sd ' ' -)
fi
export BIN
# The directory of the frontend's own headers (`Headers.directory`: under
# $XDG_CACHE_HOME, or $HOME/.cache) is in no output: the headers are named
# `<cfrontend-include>/NAME` (#290), and offsets count bytes of each file's
# own text (#402), not of the unit, so the directory's length moves none.
# To be safe, every mode still sets XDG_CACHE_HOME (and so the directory)
# to a private directory made for the run,
# /tmp/cfrontend-staged.XXXXXXXXXX (`mktemp -d`, so its path has one length
# on every host, for every user), removed at the end, and the path, if it
# appeared, is replaced with `@HDRCACHE@` before hashing: the hashes do
# not depend on $HOME, or on the user. Recording also runs with a second
# one of another length (STAGED_ALT), to find any entry that depends on it.
# (The real code's downloads stay where tests/realcode/lib.sh keeps them.)
export CFRONTEND_REALCODE_CACHE="${CFRONTEND_REALCODE_CACHE:-${XDG_CACHE_HOME:-${HOME:-}/.cache}/cfrontend/realcode}"
XDG_CACHE_HOME=$(mktemp -d /tmp/cfrontend-staged.XXXXXXXXXX) || { echo "FAIL: no header directory"; exit 1; }
hdirs+=("$XDG_CACHE_HOME")
STAGED_ALT=$(mktemp -d /tmp/cfrontend-staged-alt.XXXXXXXXXX) || { echo "FAIL: no header directory"; exit 1; }
hdirs+=("$STAGED_ALT")
export XDG_CACHE_HOME STAGED_ALT
# The Lean toolchain's include directory (the `lean` rule of
# STAGED_FLAG_TABLE), given to the frontend as
# /tmp/cfrontend-staged-lean.XXXXXXXXXX/include, a link to it made for the
# run (of one length on every host, as the header directory), so that
# nothing the frontend computes from the path (`__FILE__`, whose string's
# length is in the AST) depends on where the toolchain is installed; the
# path is replaced with `@LEANINC@` before hashing. STAGED_LEANINC is
# empty, and the rule's runs fail, without one.
STAGED_LEANINC=
case $mode in realcode|update-realcode|fingerprints) ;; *)
  linc=${STAGED_LEAN_INCLUDE:-}
  if [ -z "$linc" ]; then
    linc=$(cd "$ROOT" && lean --print-prefix 2>/dev/null) && [ -n "$linc" ] && linc=$linc/include || linc=
  fi
  if [ -n "$linc" ] && [ -f "$linc/lean/lean.h" ]; then
    ldir=$(mktemp -d /tmp/cfrontend-staged-lean.XXXXXXXXXX) || { echo "FAIL: no directory for the Lean headers"; exit 1; }
    hdirs+=("$ldir")
    ln -s "$linc" "$ldir/include" || { echo "FAIL: cannot link the Lean headers"; exit 1; }
    STAGED_LEANINC=$ldir/include
  fi ;;
esac
export STAGED_LEANINC
# The include-path variables, which lean-cfront reads (CPATH as -I
# directories, C_INCLUDE_PATH as system ones), are in no suite's
# configuration the oracle records: unset for every run (#502).
unset CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH OBJC_INCLUDE_PATH
# Nor do the caller's STAGED_LIST (--list's, `one`) and STAGED_CONFIG
# (tests/realcode/staged_hash.py's, for another configuration's entries)
# choose what a run computes (#501).
unset STAGED_LIST STAGED_CONFIG
hdrcache() {
  local base=${XDG_CACHE_HOME:-${HOME:-}/.cache}
  base=$(printf '%s' "$base" | sed 's/[][\\.*^$#+?(){}|]/\\&/g')
  sed -E -e "s#$base/cfrontend/include-[^/\"]*#@HDRCACHE@#g"
}
export -f hdrcache
# leanpath DIR: DIR, the link to the Lean toolchain's include directory
# (STAGED_LEANINC), replaced with `@LEANINC@`, and in the code units of a
# string (`"units":[47,116,...]`, as `__FILE__` in its headers gives it)
# with those of the same path with its random part (`mktemp`'s) as X's,
# of the same length; with no DIR, the text as it is.
leanpath() {
  if [ -z "$1" ]; then cat; return; fi
  local l u c
  l=$(printf '%s' "$1" | sed 's/[][\\.*^$#+?(){}|]/\\&/g')
  units() { printf '%s' "$1" | od -An -v -tu1 | tr -s ' \n' '  ' | sed 's/^ //; s/ $//; s/ /,/g'; }
  u=$(units "$1")
  c=$(units "$(printf '%s' "$1" | sed -E 's#(cfrontend-staged-lean\.)[A-Za-z0-9]{10}#\1XXXXXXXXXX#')")
  sed -E -e "s#$l#@LEANINC@#g" -e "s#([[,])$u([],])#\1$c\2#g"
}
export -f leanpath
# frontend_ok STATUS OUTPUT: the run ended as the frontend ends (0, or 1
# with its diagnostics), not with a failure to launch it (126, 127), a
# timeout (124), a crash or a kill (a signal, 128 and above), nor an
# uncaught exception or a panic; nor a command line the frontend refuses
# (`lean-cfront: error: `, such as an option or a class a binary has not,
# #501, or, as --diagnostics=json writes it since #585, a diagnostic
# `cli.*`), which is no hash of the file.
frontend_ok() {
  case $1 in 0|1) ;; *) return 1 ;; esac
  ! grep -q -E '^(uncaught exception: |PANIC at |INTERNAL PANIC|lean-cfront: error: |\{"format":"cfrontend/diagnostic","version":1,"id":"cli\.)' "$2"
}
export -f frontend_ok
# The frontend flags each corpus file is run with: those its owning suite
# gives lean-cfront, other than the target, the host compiler (--cc), the
# preprocessor (--cpp) and -w (which only removes warnings: the oracle
# keeps them). One rule a line, `PATTERN WHEN FLAG SUITE`: a file whose
# path (from the corpus root) matches PATTERN, a shell pattern (`*` takes
# `/` too), is given FLAG when WHEN holds, read as SUITE, the suite that
# gives the flag, reads it:
#  always  for every file the pattern matches, on both targets (as #488
#          gave -fpermissive to tests/elab, which tests/aarch64/run.sh does
#          not run either);
#  native  the same, on the default target only: tests/profile/run.sh runs
#          its ok/*.c on x86-64 only, and on aarch64-linux --reject=all
#          refuses headers.c (the __int128 of <signal.h>), whose entry
#          there then holds an error and not the headers' AST;
#  word1   FLAG is a word of its own on the file's first line (the
#          `expect:` line of tests/elab/fail and warn: gcc=-fpermissive is
#          GCC's alone);
#  line1   FLAG is in the first line's text;
#  lines2  FLAG is in the text of the first two lines;
#  lean    the file includes <lean/lean.h>, and the target is the default
#          one (tests/elementwise/run.sh runs such a program only on the
#          host): FLAG is -I@LEANINC@, the include directory of the Lean
#          toolchain the repository pins (`lean --print-prefix` in the
#          repository's root, or $STAGED_LEAN_INCLUDE; without one the run
#          fails), through a link of one length (STAGED_LEANINC, below),
#          so the hash does not depend on where the toolchain is installed;
#  manifest the file is a primary file of the pinned environment whose
#          manifest is FLAG (its path from the corpus root), as
#          tests/embed/run.sh elaborates tests/embed/fixture/c/src's
#          files through include_c (#502): the file is run in the
#          manifest's directory, named by its path from there, in the
#          manifest's dialect, with an -I for each root of its search list
#          bound to a directory of the checkout, in manifest order
#          (tests/staged/manifest_flags.py, which says why it refuses a
#          manifest it cannot give so, and the run then fails), so that the
#          file and its headers have the logical names the pinned
#          environment gives them (src/main.c, inc/a.h: __FILE__ and the
#          source locations); the root `frontend` is lean-cfront's own
#          headers. The tails of the two search lists differ: the
#          manifest's toolchain root `lean` (the Lean toolchain's
#          include directory, which the rule needs, as `lean` does), and
#          lean-cfront's host compiler's search list (that of --cc, cc
#          or $AARCH64_CC); so the rule refuses the manifest unless no
#          header name that the file or a file of a package root spells
#          (`<absent.h>` too, which main.c's __has_include looks for and
#          misses) is a file of either, and unless its package roots all
#          come before `frontend`, as user roots. Not what the manifest's
#          target, x86_64-linux, makes it: the second target runs the file
#          too, with the same flags. lean-cfront makes no record.
# Every suite whose corpus the oracle covers was read for the flags it
# gives (#488, #491, #502); the others give none but the dialect (read
# below) and the four the first sentence leaves out. This is each file's
# base configuration, its entry `PATH`. Where a suite (or another suite,
# or a Lean test) runs the file in other configurations, each is an entry
# of its own (#501), `PATH@OPTS`: tests/staged/configs.py says which, and
# why (tests/profile/fail with the --reject= its `expect:` line names,
# --reject=all and the others; tests/eraseenums and tests/interp/multi
# with --erase-enums; the dialects of tests/layout, tests/json and
# tests/staticdata; and the rest).
STAGED_FLAG_TABLE='
tests/elab/fail/*.c        word1  -fpermissive            tests/elab/run.sh
tests/elab/warn/*.c        word1  -fpermissive            tests/elab/run.sh
tests/json/permissive/*.c  always -fpermissive            tests/json/run.sh
tests/ldbl64/*.c           always -mlong-double-64        tests/ldbl64/run.sh
tests/elementwise/progs/*.c always --elementwise-builtins tests/elementwise/run.sh
tests/elementwise/progs/*.c lean  -I@LEANINC@             tests/elementwise/run.sh
tests/profile/ok/*.c       native --reject=all            tests/profile/run.sh
tests/staticdata/*.c       line1  -fcommon                tests/staticdata/run.sh
tests/emitc/progs/*.c      line1  --no-check              tests/emitc/run.sh
tests/emitc/progs/*.c      line1  --minimal-math          tests/emitc/run.sh
tests/interp/progs/*.c     lines2 --no-check              tests/interp/run.sh
tests/interp/progs/*.c     lines2 --minimal-math          tests/interp/run.sh
tests/interp/ub/*.c        lines2 --no-check              tests/interp/run.sh
tests/interp/ub/*.c        lines2 --minimal-math          tests/interp/run.sh
tests/interp/unsupported/*.c lines2 --no-check            tests/interp/run.sh
tests/interp/unsupported/*.c lines2 --minimal-math        tests/interp/run.sh
tests/embed/fixture/c/src/*.c manifest tests/embed/fixture/c/embed.json tests/embed/run.sh
'
export STAGED_FLAG_TABLE
# one FILE [FLAG...]: the line `PATH HASH` (with ` host` when recording
# and the entry depends on a header of the host), or `PATH FAILED exit N`
# when a run of the frontend failed (`frontend_ok`).
# Each file is run with the dialect its suite gives it: -std=STD on its
# first line; else, from a `/* dialects: STD... */` line (tests/json,
# tests/layout, which run the file in each), gnu17 if it is one of them,
# or the first; else gnu17. And with the flags of STAGED_FLAG_TABLE.
# (#488: before, the oracle ran every file without -fpermissive; #491,
# without the others but -mlong-double-64, and in gnu17 where the
# dialects line has no gnu17.)
one() {
  local f=$1 first first2 std flags=() key pat when flag suite x64=1 leaninc="" md="" mb=""; shift
  key=${f#"$CROOT"/}
  case " $* " in *" --target="*) x64= ;; esac
  first=$(head -1 "$f"); first2=$(head -2 "$f")
  std=$(printf '%s\n' "$first" | grep -o -- '-std=[a-z0-9]*' | head -1 | sed 's/-std=//')
  if [ -z "$std" ]; then
    local ds
    ds=$(sed -n 's|^/\* dialects: \([a-z0-9 ]*[a-z0-9]\) *\*/$|\1|p' "$f" | head -1)
    case " $ds " in "  ") ;; *" gnu17 "*) std=gnu17 ;; *) std=${ds%% *} ;; esac
  fi
  local d b ekey st o=""
  # (A failed run: its entry's line; the temporary files stay for the next
  # configuration, and are removed at the end.)
  failed() { echo "${ekey:-$key} FAILED exit $st"; }
  while read -r pat when flag suite; do
    case $pat in ''|'#'*) continue ;; esac
    # shellcheck disable=SC2254
    case $key in $pat) ;; *) continue ;; esac
    case $when in
      always) ;;
      native) [ -n "$x64" ] || continue ;;
      word1) case " $first " in *" $flag "*) ;; *) continue ;; esac ;;
      line1) case $first in *"$flag"*) ;; *) continue ;; esac ;;
      lines2) case $first2 in *"$flag"*) ;; *) continue ;; esac ;;
      lean)
        [ -n "$x64" ] && grep -q '<lean/lean.h>' "$f" || continue
        leaninc=$STAGED_LEANINC
        [ -n "$leaninc" ] ||
          { st="? (no Lean toolchain's lean/lean.h: lean --print-prefix, or STAGED_LEAN_INCLUDE, for $suite)"; failed; return 0; }
        flag=${flag//@LEANINC@/$leaninc} ;;
      manifest)
        # (The manifest's dialect, the file's path from the manifest's
        # directory, and the -I flags of its roots: manifest_flags.py, given
        # the host compiler and the Lean toolchain's headers, if any, to
        # check that the search lists agree. Paths resolved first: the
        # corpus root may be relative.)
        local mf mo mrel mcc=cc a mflags=()
        mf=$(realpath -m -s "$CROOT/$flag") && md=$(dirname "$mf") &&
          mrel=$(realpath -m -s --relative-to="$md" "$f") ||
          { st="? (the manifest $flag, for $suite: cannot resolve its path)"; failed; return 0; }
        for a; do case $a in --cc=*) mcc=${a#--cc=} ;; esac; done
        mo=$(cd "$md" && python3 -I "$ROOT/tests/staged/manifest_flags.py" "$mf" "$mrel" "$mcc" "$STAGED_LEANINC" 2>&1) ||
          { st="? (the manifest $flag, for $suite: $(printf '%s' "$mo" | tail -1))"; failed; return 0; }
        { read -r std; read -r mb; mapfile -t mflags; } <<< "$mo"
        flags+=("${mflags[@]}")
        continue ;;
      *) st="? (rule $when of STAGED_FLAG_TABLE unknown)"; failed; return 0 ;;
    esac
    flags+=("$flag")
  done <<< "$STAGED_FLAG_TABLE"
  d=$(dirname "$f"); b=$(basename "$f")
  # (The `manifest` rule: run in the manifest's directory, on the file's
  # path from there.)
  [ -z "$md" ] || { d=$md; b=$mb; }
  # The configurations (#501): the base one, above, as the entry `PATH`;
  # then each other one some suite runs the file in, on this target
  # (tests/staged/configs.py, one a line, the dialect and the flags by
  # tabs), as the entry `PATH@OPTS`, OPTS the options (-std=STD and the
  # flags, in order) joined by commas. A configuration whose options are
  # the base's, or an earlier one's, is that entry.
  local opts=() bopts v vo a target=x86_64-linux
  [ -n "$x64" ] || target=aarch64-linux
  # (Kept with the options joined by tabs: a flag may hold a comma.)
  # (And with the `lean` rule's directory as configs.py names it.)
  bopts="-std=${std:-gnu17}"; for a in "${flags[@]}"; do bopts+=$'\t'"${a//"${leaninc:-@LEANINC@}"/@LEANINC@}"; done
  opts=("$bopts")
  ekey=$key
  # (STAGED_CONFIGS, the script, is for the self-test; empty, there are
  # none.)
  local cs=${STAGED_CONFIGS-$ROOT/tests/staged/configs.py}
  vo=
  if [ -n "$cs" ]; then
    vo=$(python3 -I "$cs" "$CROOT" "$target" "$key" 2>&1) ||
      { st="? (tests/staged/configs.py: $(printf '%s' "$vo" | tail -1))"; failed; return 0; }
  fi
  while IFS= read -r v; do
    [ -n "$v" ] || continue
    v=-std=$v
    for a in "${opts[@]}"; do [ "$a" != "$v" ] || continue 2; done
    opts+=("$v")
  done <<< "$vo"
  local o h host st
  o=$(mktemp) || { echo "$key FAILED mktemp"; return 0; }
  # run1 [-E] FLAG...: the output in $o.raw, normalised (with the exit
  # status, `exit N`) in $o, the status in st.
  # (--erase-enums, which applies to the emitted AST and is refused with
  # -E, is left out of the -E run, #501: the text is the same.)
  run1() {
    local e=(--emit=json --diagnostics=json) fl=("${flags[@]}")
    [ "${1:-}" = -E ] && { e=(-E); shift; fl=(); for a in "${flags[@]}"; do [ "$a" = --erase-enums ] || fl+=("$a"); done; }
    (cd "$d" && exec timeout 120 "$BIN" -std="${std:-gnu17}" "${fl[@]}" "$@" --cpp=internal "${e[@]}" "$b") \
      > "$o.raw" 2>&1
    st=$?
    { cat "$o.raw"; [ "${e[0]}" = -E ] || echo "exit $st"; } | hdrcache | leanpath "$leaninc" > "$o"
  }
  local i
  for i in "${!opts[@]}"; do
    if [ "$i" -gt 0 ]; then
      # (Another configuration: its own dialect and flags, in the file's
      # directory, on its name, as the base one but for the `manifest`
      # rule; -I@LEANINC@ is the `lean` rule's directory, as there.)
      ekey="$key@${opts[$i]//$'\t'/,}"
      IFS=$'\t' read -r -a flags <<< "${opts[$i]}"
      std=${flags[0]#-std=}; flags=("${flags[@]:1}")
      d=$(dirname "$f"); b=$(basename "$f")
      case ${opts[$i]} in *@LEANINC@*)
        leaninc=$STAGED_LEANINC
        [ -n "$leaninc" ] ||
          { st="? (no Lean toolchain's lean/lean.h: lean --print-prefix, or STAGED_LEAN_INCLUDE)"; failed; continue; }
        flags=("${flags[@]//@LEANINC@/$leaninc}") ;;
      esac
    fi
    # (--list: the entry and its options, by a tab, without a run.)
    if [ -n "${STAGED_LIST:-}" ]; then printf '%s\t%s\n' "$ekey" "${opts[$i]//$'\t'/ }"; continue; fi
    host=""
    run1 "$@"
    frontend_ok "$st" "$o.raw" || { failed; continue; }
    h=$(sha256sum < "$o" | cut -c1-64)
    # (With STAGED_DUMP, a directory, the output hashed is kept there too,
    # named by the entry's key, after `aarch64-linux/` for the second
    # target, with each `%` `%25` and then each `/` `%2F`, which is
    # reversible, for tests/staged/bijection.sh; a name longer than 200
    # bytes is cut there, and ends with `#` and the first 16 digits of the
    # key's sha256, the same for every binary.)
    if [ -n "${STAGED_DUMP:-}" ]; then
      local dk=$ekey
      case " $* " in *" --target=aarch64-linux "*) dk="aarch64-linux/$dk" ;; esac
      dk=${dk//\%/%25}; dk=${dk//\//%2F}
      [ ${#dk} -le 200 ] || dk="${dk:0:183}#$(printf '%s' "$dk" | sha256sum | cut -c1-16)"
      cp "$o" "$STAGED_DUMP/$dk" || { st="? (cannot keep the output in STAGED_DUMP)"; failed; continue; }
    fi
    # When recording (STAGED_FLAGCHECK), the evidence that the entry depends
    # on a header of the host: its preprocessed text names one, by its
    # absolute path, in a line marker (the frontend's own are <cfrontend-include>/NAME).
    # That covers a header the output does not name, because it declares
    # nothing there (<stdbool.h>), or that one of the frontend's own headers
    # includes (their <stdarg.h> does the compiler's), whose path's length
    # moves the offsets after it. And, to be safe, an output that changes
    # with the length of the frontend's header directory.
    if [ -n "${STAGED_FLAGCHECK:-}" ]; then
      local est=$st
      run1 -E "$@"
      frontend_ok "$st" "$o.raw" || { failed; continue; }
      # (A file that elaborates preprocesses: else the -E run, refused,
      # would be no evidence.)
      [ "$est" != 0 ] || [ "$st" = 0 ] || { st="? (the -E run exits $st: $(head -c 200 "$o.raw"))"; failed; continue; }
      grep -q -E '^# [0-9]+ "/' "$o" && host=" host"
      if [ -z "$host" ]; then
        local h2
        h2=$(XDG_CACHE_HOME=$STAGED_ALT; export XDG_CACHE_HOME; run1 "$@"
             frontend_ok "$st" "$o.raw" && sha256sum < "$o" | cut -c1-64)
        [ -n "$h2" ] || { st="? (with the second header directory)"; failed; continue; }
        [ "$h2" = "$h" ] || host=" host"
      fi
    fi
    echo "$ekey $h$host"
  done
  rm -f "$o" "$o.raw"
}
export -f one
export ROOT CROOT

# failures NAME NOW: the runs that failed (`one`), which fail the check
# (or the recording), listed.
failures() {
  local bad
  bad=$(awk '$2 == "FAILED"' "$2")
  [ -z "$bad" ] && return 0
  echo "FAIL $1: $(echo "$bad" | wc -l) runs of the frontend failed (not an exit of the frontend: a failure to launch it, a timeout, a crash, an uncaught exception or a panic):"
  echo "$bad" | head -20
  return 1
}
# compare NAME WANT NOW: the recorded and the current hashes agree on the
# recorded files, which must all still exist (files added since are not
# compared); a run that failed fails the check.
fail=0
compare() {
  local name=$1 want="$work/cmp.want" now="$work/cmp.now"
  local missing diffs both new
  failures "$name" "$3" || fail=1
  cut -d' ' -f1,2 "$2" | sort > "$want" && awk '$2 != "FAILED"' "$3" | cut -d' ' -f1,2 | sort > "$now" ||
    { echo "FAIL $name: cannot sort the entries"; fail=1; return; }
  # (join's errors, such as input out of order, fail the check.)
  missing=$(join --check-order -v1 "$want" "$now") &&
    both=$(join --check-order "$want" "$now") &&
    new=$(join --check-order -v2 "$want" "$now") ||
    { echo "FAIL $name: join failed"; fail=1; return; }
  if [ -n "$missing" ]; then
    echo "FAIL $name: $(echo "$missing" | wc -l) recorded files are missing:"; echo "$missing" | head -5; fail=1
  fi
  diffs=$(echo -n "$both" | awk '$2 != $3 { print $1 }')
  if [ -n "$diffs" ]; then
    echo "FAIL $name: the output differs from the pre-split elaborator's on:"; echo "$diffs" | head -20; fail=1
  fi
  local n nc; n=$(echo -n "$both" | grep -c .); nc=$(echo -n "$both" | grep -c '^[^ ]*@')
  # An oracle with entries compares some.
  if [ -s "$want" ] && [ "$n" = 0 ]; then echo "FAIL $name: no recorded file compared"; fail=1; fi
  # (Entries: of files, `PATH`, and of their other configurations,
  # `PATH@OPTS`, #501.)
  echo "$name: $n entries compared ($((n - nc)) files, $nc other configurations), $(echo -n "$diffs" | grep -c . ) different, $(echo -n "$new" | grep -c .) newer than the oracle"
}

# compare_independent NAME WANT NOW: compare, on the entries that the
# oracle does not record as depending on a header of the host (`host`):
# on a host with other system headers (and compiler), the files that
# include none of them are still checked. The current runs exempt nothing.
compare_independent() {
  awk 'NF == 3 && $3 == "host" { print $1 }' "$2" > "$2.host" &&
    awk 'FILENAME == ARGV[1] { h[$1]; next } !($1 in h)' "$2.host" "$2" > "$2.ind" &&
    awk 'FILENAME == ARGV[1] { h[$1]; next } !($1 in h)' "$2.host" "$3" > "$3.ind" ||
    { echo "FAIL $1: cannot select the entries"; fail=1; return; }
  compare "$1" "$2.ind" "$3.ind"
}

export STAGED_PROJECTS="${STAGED_PROJECTS:-}"
if [ $mode = realcode ] || [ $mode = update-realcode ] || { [ $mode = rerecord ] && [ ${#RCENTRIES[@]} -gt 0 ]; }; then
  # The recorded host, checked before any project is run.
  if [ $mode != update-realcode ]; then
    [ -f "$ORACLERC" ] || { echo "FAIL real code: no $ORACLERC"; exit 1; }
    recorded=$(head -1 "$ORACLERC" | sed -n -E 's/^# recorded by lean-cfront built at [0-9a-f]+, before the split; (host: .+); unit sha256$/\1/p')
    [ -n "$recorded" ] || { echo "FAIL real code: the first line of $ORACLERC is not the recording header"; exit 1; }
    if [ "$recorded" != "$(host)" ]; then
      # (Entries are re-recorded only on the recording host.)
      [ $mode = realcode ] || { echo "FAIL real code: recorded on another host ($recorded; this is $(host))"; exit 1; }
      echo "skip real code: recorded on another host ($recorded; this is $(host))"; exit 0
    fi
  fi
  # The projects named must be recorded ones (a misspelt name would
  # otherwise compare nothing, and pass); with --record-new, a project may
  # be new, and each entry named must be hashed (below).
  [ -n "$RNEW" ] || for p in $STAGED_PROJECTS; do
    awk -v p="$p" '!/^#/ { split($1, a, "/"); if (a[1] == p) { found = 1; exit } } END { exit !found }' "$ORACLERC" ||
      { echo "FAIL real code: no project $p is recorded in $ORACLERC"; exit 1; }
  done
  : > "$work/rc"
  : > "$work/rc.done"
  # Every runner must hash all its units and say so (`staged_finish` in
  # tests/realcode/lib.sh): a partial collection, or a unit whose run of
  # the frontend failed (`staged_hash`), fails, and never replaces the
  # recorded oracle.
  for s in run.sh musl.sh valkey.sh; do
    LEAN_CFRONT="$BIN" STAGED_HASHES="$work/rc" bash "$ROOT/tests/realcode/$s" > "$work/$s.log" 2>&1
    st=$?
    if [ $st != 0 ] || ! grep -qx "$s" "$work/rc.done"; then
      echo "FAIL real code: $s did not hash all its units (exit $st):"
      grep FAIL "$work/$s.log" | head -5; tail -3 "$work/$s.log"; fail=1
    fi
  done
  sort "$work/rc" > "$work/now" || { echo "FAIL real code: cannot sort the units"; exit 1; }
  if [ $mode = update-realcode ]; then
    [ $fail = 0 ] || { echo "FAIL real code: not recorded"; exit 1; }
    stage "$ORACLERC" &&
      { echo "# recorded by lean-cfront built at $REV, before the split; $(host); unit sha256"
        cat "$work/now"; } > "$STAGEFILE" && publish || { echo "FAIL real code: not recorded"; exit 1; }
    echo "oracle: $(wc -l < "$work/now") real-code units recorded"; exit 0
  fi
  if [ $mode = rerecord ]; then
    [ $fail = 0 ] || { echo "FAIL real code: not re-recorded"; exit 1; }
    for e in "${RCENTRIES[@]}"; do
      awk -v e="$e" '$1 == e { found = 1 } END { exit !found }' "$work/now" || { echo "FAIL real code: no unit $e"; exit 1; }
    done
    # (Published with the corpus entries, below.)
    stage "$ORACLERC" || exit 1
    s=$STAGEFILE
    if [ -n "$RNEW" ]; then
      # (--record-new: the entries placed in order, the oracle's other lines
      # kept as they were, as for the corpus, below.)
      for e in "${RCENTRIES[@]}"; do awk -v e="$e" '$1 == e' "$work/now"; done > "$work/rcadded" &&
        cp "$s" "$work/rcbefore" && add_entries "$s" "$work/rcadded" && note "$s" "# $NOTE" &&
        awk 'FILENAME == ARGV[1] { a[$0]; next } !($0 in a)' "$work/rcadded" "$s" > "$work/o1" &&
        unnote "$work/o1" "# $NOTE" > "$work/o" &&
        cmp -s "$work/o" "$work/rcbefore" ||
        { echo "FAIL real code: adding the entries would change the oracle's other lines: nothing added"; exit 1; }
      rdone+=("oracle: ${#RCENTRIES[@]} entries added to $(basename "$ORACLERC")")
    else
      for e in "${RCENTRIES[@]}"; do
        put_entry "$s" "$(awk -v e="$e" '$1 == e' "$work/now")" || { echo "FAIL real code: not re-recorded"; exit 1; }
      done
      note "$s" "# $NOTE" || { echo "FAIL real code: not re-recorded"; exit 1; }
      rdone+=("oracle: ${#RCENTRIES[@]} entries of $(basename "$ORACLERC") re-recorded")
    fi
  else
    grep -v '^#' "$ORACLERC" > "$work/want"
    if [ -n "$STAGED_PROJECTS" ]; then
      # Only the projects named.
      for f in want now; do
        awk -v ps=" $STAGED_PROJECTS " '{ split($1, a, "/"); if (index(ps, " " a[1] " ")) print }' "$work/$f" > "$work/$f.p"
        mv "$work/$f.p" "$work/$f"
      done
    fi
    compare "staged elaboration oracle, real code${STAGED_PROJECTS:+ ($STAGED_PROJECTS)}" "$work/want" "$work/now"
    exit $fail
  fi
fi

one64() { one "$1" --target=aarch64-linux --cc="$AARCH64_CC"; }
export -f one64
# Recording finds the entries that depend on a header of the host.
case $mode in update|update-aarch64|rerecord) export STAGED_FLAGCHECK=1 ;; esac
# record NAME FN OUT: FN's lines for the files (`files`, or `files64` for
# one64), sorted, in OUT; fails, naming them, if a run failed or a file
# has no line.
record() {
  local list=files; [ "$2" = one64 ] && list=files64
  $list > "$work/list" || return 1
  xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c "$2"' "$1"' _ {} < "$work/list" | sort > "$3" || return 1
  failures "$1" "$3" || return 1
  # (Each file has its base entry, `PATH`, and maybe others, `PATH@OPTS`.)
  [ "$(awk '$1 !~ /@/' "$3" | wc -l)" = "$(wc -l < "$work/list")" ] || { echo "FAIL $1: not every file was hashed"; return 1; }
}
if [ $mode = update ]; then
  record "the default target" one "$work/now" || { echo "FAIL oracle: not recorded"; exit 1; }
  stage "$ORACLE" &&
    { echo "# recorded by lean-cfront built at $REV, before the split; $(native); path sha256"; cat "$work/now"; } > "$STAGEFILE" &&
    publish || { echo "FAIL oracle: not recorded"; exit 1; }
  echo "oracle: $(wc -l < "$work/now") files recorded"; exit 0
fi
if [ $mode = update-aarch64 ]; then
  command -v "$AARCH64_CC" > /dev/null || { echo "FAIL no cross compiler $AARCH64_CC (AARCH64_CC)"; exit 1; }
  export AARCH64_CC
  record "aarch64-linux" one64 "$work/now64" || { echo "FAIL oracle: not recorded"; exit 1; }
  stage "$ORACLE64" &&
    { echo "# recorded by lean-cfront built at $REV, before the split, with --target=aarch64-linux; $(cross); path sha256"
      cat "$work/now64"; } > "$STAGEFILE" && publish || { echo "FAIL oracle: not recorded"; exit 1; }
  echo "oracle: $(wc -l < "$work/now64") files recorded for aarch64-linux"; exit 0
fi
if [ $mode = rerecord ]; then
  # rerecord ORACLE FN HOW: stage the entry of each listed file that ORACLE
  # records, by FN, and the note; fails if a run failed, or gave no entry
  # of the file.
  # With --record-new, the entries of the listed files that the target's
  # corpus has (`files`, or `files64` for one64) are added instead, in
  # order, and the result is checked to be the oracle as it was, with the
  # note and those entries only.
  rerecord() {
    local oracle=$1 fn=$2 how=$3 f e s n=0 p k ks
    declare -A rdk=() rlines=()
    stage "$oracle" || return 1
    s=$STAGEFILE
    : > "$work/added"
    # (Each file named run once, however many of its entries are named,
    # the files in parallel, as a check runs them.)
    : > "$work/plist"
    for f in "${RFILES[@]}"; do
      p=${f%%@*}
      [ -z "${rlines[$p]:-}" ] || continue
      rlines[$p]="$work/lines.${#rlines[@]}"
      printf '%s\0%s\0' "$CROOT/$p" "${rlines[$p]}" >> "$work/plist"
    done
    xargs -0 -r -n 2 -P "${CFRONTEND_JOBS:-16}" bash -c '"$0" "$1" > "$2"' "$fn" < "$work/plist" || return 1
    for f in "${RFILES[@]}"; do
      p=${f%%@*}
      if [ -n "$RNEW" ]; then
        case $fn,/$p in one64,*/ldbl64/*) continue ;; esac
      else
        awk -v f="$f" '!/^#/ && $1 == f { found = 1 } END { exit !found }' "$oracle" || continue
      fi
      # (Every entry of the file, $fn's lines; the ones wanted: for a file,
      # its entry and, re-recording, its other configurations recorded
      # here, or, adding, all it has; for another configuration, its
      # entry, which, adding, this target may not have.)
      cp "${rlines[$p]}" "$work/lines" || return 1
      if [ "$f" != "$p" ]; then
        ks=("$f")
        # (A file whose configurations could not be listed fails: it is not
        # one this target lacks.)
        e=$(awk -v p="$p" '$1 == p && $2 == "FAILED"' "$work/lines")
        [ -z "$e" ] || { echo "FAIL $how: the run of the frontend failed: $e"; return 1; }
        if [ -n "$RNEW" ] && { ! awk -v f="$f" '$1 == f { found = 1 } END { exit !found }' "$work/lines" ||
             ! awk -v p="$p" '!/^#/ && $1 == p { found = 1 } END { exit !found }' "$oracle"; }; then continue; fi
      elif [ -n "$RNEW" ]; then
        mapfile -t ks < <(cut -d' ' -f1 "$work/lines")
      else
        mapfile -t ks < <(awk -v p="$p" '!/^#/ && ($1 == p || index($1, p "@") == 1) { print $1 }' "$oracle")
      fi
      for k in "${ks[@]}"; do
        # (Each entry once, a file and one of its configurations both named.)
        [ -z "${rdk[$k]:-}" ] || continue
        rdk[$k]=1
        e=$(awk -v k="$k" '$1 == k' "$work/lines")
        case $e in *" FAILED "*) echo "FAIL $how: the run of the frontend failed: $e"; return 1 ;; esac
        printf '%s\n' "$e" | grep -q -x -E "$(printf '%s' "$k" | sed 's/[][\\.*^$+?(){}|]/\\&/g') [0-9a-f]{64}( host)?" ||
          { echo "FAIL $how: no entry for $k: $e"; return 1; }
        if [ -n "$RNEW" ]; then printf '%s\n' "$e" >> "$work/added" || return 1
        else put_entry "$s" "$e" || return 1
        fi
        n=$((n + 1))
      done
      redone[$f]=1
    done
    [ $n = 0 ] && return 0
    if [ -n "$RNEW" ]; then
      cp "$s" "$work/before" || return 1
      add_entries "$s" "$work/added" || return 1
    fi
    note "$s" "# $NOTE" || return 1
    if [ -n "$RNEW" ]; then
      # Removing the note and the new entries gives back the oracle.
      awk 'FILENAME == ARGV[1] { a[$0]; next } !($0 in a)' "$work/added" "$s" > "$work/o1" &&
        unnote "$work/o1" "# $NOTE" > "$work/o" &&
        cmp -s "$work/o" "$work/before" ||
        { echo "FAIL $how: adding the entries would change the oracle's other lines"; return 1; }
      rdone+=("oracle: $n entries added to $(basename "$oracle")")
    else
      rdone+=("oracle: $n entries of $(basename "$oracle") re-recorded")
    fi
  }
  declare -A redone=()
  if [ ${#RFILES[@]} -gt 0 ]; then
    if [ $RTARGETS = all ]; then
      recn=$(head -1 "$ORACLE" | sed -n -E 's/^# recorded by .*; (native: .+); path sha256$/\1/p')
      if [ -n "$recn" ] && [ "$recn" = "$(native)" ]; then
        rerecord "$ORACLE" one "the default target" || { echo "FAIL $ropt: $rnone"; exit 1; }
      else
        echo "skip the default target: recorded with another host compiler (${recn:-no recording header}; this is $(native))"
      fi
    fi
    rec64=$(head -1 "$ORACLE64" 2>/dev/null | sed -n -E 's/^# recorded by .*; (cross: .+); path sha256$/\1/p')
    if ! command -v "$AARCH64_CC" > /dev/null; then
      why="no cross compiler $AARCH64_CC (AARCH64_CC)"
    elif [ -z "$rec64" ] || [ "$rec64" != "$(cross)" ]; then
      why="recorded with another cross compiler (${rec64:-no recording header}; this is $(cross))"
    else
      why=
    fi
    if [ -z "$why" ]; then
      export AARCH64_CC; rerecord "$ORACLE64" one64 "aarch64-linux" || { echo "FAIL $ropt: $rnone"; exit 1; }
    elif [ $RTARGETS = aarch64 ]; then
      echo "FAIL $ropt: $why: $rnone"; exit 1
    else
      echo "skip aarch64-linux: $why"
    fi
    # Every file named is re-recorded somewhere.
    for f in "${RFILES[@]}"; do
      if [ -n "$RNEW" ]; then
        [ -n "${redone[$f]:-}" ] || case $f in
          *@*) echo "FAIL $ropt: $f is a configuration of no target this host records the file for: nothing added"; exit 1 ;;
          *) echo "FAIL $ropt: $f would be recorded only with compilers this host does not have: nothing added"; exit 1 ;;
        esac
      else
        [ -n "${redone[$f]:-}" ] ||
          { echo "FAIL --rerecord: $f is recorded only with compilers this host does not have: nothing re-recorded"; exit 1; }
      fi
    done
  fi
  publish || { echo "FAIL $ropt: not published"; exit 1; }
  printf '%s\n' "${rdone[@]}"
  exit 0
fi
if [ $mode = list ]; then
  # Every entry a check computes, with its options, without running the
  # frontend: the default target's, then (with the cross compiler) the
  # second's, after `aarch64-linux `.
  # A file whose configurations cannot be listed (its `FAILED` line) fails
  # the listing, which would be incomplete.
  export STAGED_LIST=1
  files | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/list" || exit 1
  if command -v "$AARCH64_CC" > /dev/null; then
    export AARCH64_CC
    files64 | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one64 "$1"' _ {} | sort | sed 's/^/aarch64-linux /' >> "$work/list" || exit 1
  fi
  if grep -q -E '^(aarch64-linux )?[^ 	]+ FAILED ' "$work/list"; then
    echo "FAIL --list: the configurations of some files cannot be listed:"
    grep -E '^(aarch64-linux )?[^ 	]+ FAILED ' "$work/list" | head -20; exit 1
  fi
  cat "$work/list"
  exit 0
fi
recn=$(head -1 "$ORACLE" | sed -n -E 's/^# recorded by lean-cfront built at [0-9a-f]+, before the split; (native: .+); path sha256$/\1/p')
if [ -z "$recn" ]; then
  echo "FAIL the first line of $ORACLE is not the recording header"; fail=1
else
  files | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/now"
  grep -v '^#' "$ORACLE" > "$work/want"
  if [ "$recn" != "$(native)" ]; then
    echo "the default target: recorded with another host compiler ($recn; this is $(native)): only the entries not recorded as depending on a header of the host (\`host\`) are compared"
    compare_independent "staged elaboration oracle, host-independent files" "$work/want" "$work/now"
  else
    compare "staged elaboration oracle" "$work/want" "$work/now"
  fi
fi
if ! command -v "$AARCH64_CC" > /dev/null; then
  echo "skip aarch64-linux: no cross compiler $AARCH64_CC (AARCH64_CC)"
elif [ ! -e "$ORACLE64" ]; then
  echo "FAIL aarch64-linux: no tests/staged/oracle-aarch64.txt (run.sh --update-aarch64)"; fail=1
elif ! rec64=$(head -1 "$ORACLE64" | sed -n -E 's/^# recorded by lean-cfront built at [0-9a-f]+, before the split, with --target=aarch64-linux; (cross: .+); path sha256$/\1/p') \
    || [ -z "$rec64" ]; then
  echo "FAIL aarch64-linux: the first line of $ORACLE64 is not the recording header"; fail=1
else
  export AARCH64_CC
  files64 | xargs -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'one64 "$1"' _ {} | sort > "$work/now64"
  grep -v '^#' "$ORACLE64" > "$work/want64"
  if [ "$rec64" != "$(cross)" ]; then
    echo "aarch64-linux: recorded with another cross compiler ($rec64; this is $(cross)): only the entries not recorded as depending on a header of the host (\`host\`) are compared"
    compare_independent "staged elaboration oracle, aarch64-linux, host-independent files" "$work/want64" "$work/now64"
  else
    compare "staged elaboration oracle, aarch64-linux" "$work/want64" "$work/now64"
  fi
fi
exit $fail
