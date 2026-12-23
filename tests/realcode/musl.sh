#!/usr/bin/env bash
# musl and libc-test (PLAN.md, Testing 9): musl 1.2.5 for x86_64, every
# libc source of its `src/` (with its `crt1.c`) through the --emit=c round
# trip, built into a static libc.a and run against libc-test.
#
# 1. musl's sources are those its Makefile selects for ARCH=x86_64: every
#    src/*/*.c and src/malloc/mallocng/*.c, with the files of their x86_64
#    subdirectories (.c and .s) replacing the generic ones of the same name.
#    The generated headers (obj/include/bits/alltypes.h, bits/syscall.h and
#    obj/src/internal/version.h) are made outside the tree, as the Makefile
#    makes them (with sed, not by running anything of the tree's).
# 2. Every C file goes through `unit` (lib.sh) with musl's own flags:
#    -std=c99 -D_XOPEN_SOURCE=700 and its include path. GCC also gets
#    -ffreestanding -nostdinc, which lean-cfront does not have: musl never
#    tests __STDC_HOSTED__, and every header it includes is in its own -I
#    directories, which both search first (GCC's build of the original,
#    with -nostdinc, shows that it needs no other). Both GCC builds use
#    -fno-stack-protector (musl's startup code runs before the canary is
#    set), -frounding-math, -fexcess-precision=standard and
#    -fno-strict-aliasing, as musl's configure chooses, at -O0. crt/crt1.c
#    goes through the same checks with -DCRT.
#    The files listed in musl-exclusions.txt are not: each must fail to
#    elaborate, with exit status 1 and exactly the errors its listed
#    reasons account for (excluded.py), so that no exclusion hides
#    another error.
#    The generic C files that x86_64's replace go through the same checks
#    (with the same exclusions), but are not part of either library; so do
#    the files of src/malloc/oldmalloc/, the malloc that musl's Makefile
#    builds instead of mallocng with MALLOC_DIR=oldmalloc: libc.a has one
#    malloc, and the two define the same external symbols.
# 3. Two static libraries are built: the --emit=c one, from the objects of
#    the --emit=c output, the excluded files compiled by GCC from the
#    original, and the .s files assembled by GCC unchanged; and the
#    reference, from GCC's objects of every original file and the same
#    assembled files. Their crt1.o are the --emit=c and GCC builds of
#    crt1.c; crti.o and crtn.o are assembled.
# 4. libc-test, pinned to a commit and the SHA-256 of its `git archive`: its
#    functional, regression, math and musl tests and its API test are
#    compiled once by GCC against musl's installed headers (the libc-test
#    Makefile's flags), and linked statically against each library (the
#    `-static.exe` flavour; the tests that only exist as dynamically linked
#    programs are listed in libc-test-exclusions.txt). Each test runs under
#    libc-test's runtest (built against the reference) and `timeout`, the two
#    builds of a test one after the other, in a new directory. A test whose
#    builds differ (in result, or in output when both fail) is run again,
#    once, in both builds, and logged (a note with the first run's
#    outputs), and only the second run's results count (some tests are
#    flaky at a second boundary, #551). The results must agree test by test, with exactly one result for each test run; a
#    test that fails in both builds must be listed in
#    libc-test-exclusions.txt, with its reason, and fail as documented there:
#    the same output from both builds, with each of its `expect` strings.
#    The API test, which does not compile, must fail with exactly the
#    errors that its `expect` lines name.
# The checks of the exclusions and results are first tested on made-up
# results (the self-tests), which must be rejected.
#
# CFRONTEND_REALCODE_JOBS jobs run at a time (lib.sh).
. "$(dirname "$0")/lib.sh"
HERE="$ROOT/tests/realcode"
EXCL="$HERE/musl-exclusions.txt"
LTEXCL="$HERE/libc-test-exclusions.txt"
t0=$SECONDS

# lt_expect TEST [LIST]: the `expect` strings of TEST in LIST
# (libc-test-exclusions.txt), one per line.
lt_expect() { awk -v t="$1" '!/^#/ && $1 == t && $2 == "expect" { sub(/^[^ ]+ expect /, ""); print }' "${2:-$LTEXCL}"; }

# lt_same_out DIR NAME: whether the two builds of NAME gave the same output
# (DIR/emit/NAME.out and DIR/ref/NAME.out, apart from the build's directory).
lt_same_out() {
  cmp -s <(sed 's|/emit/|/BUILD/|g' "$1/emit/$2.out") <(sed 's|/ref/|/BUILD/|g' "$1/ref/$2.out")
}

# lt_differ DIR NAME RESULT-EMIT RESULT-REF: whether the two builds of NAME
# differ in a way lt_check rejects whatever LIST says: one passes and the
# other does not, one is not a result (PASS or FAIL[...]) at all, or both
# fail with different output.
lt_differ() {
  if [ "$3" = PASS ] && [ "$4" = PASS ]; then return 1; fi
  if [ "${3%%[*}" = FAIL ] && [ "${4%%[*}" = FAIL ]; then ! lt_same_out "$1" "$2"; return; fi
  return 0
}

# lt_retry DIR RUN: re-runs, once, each test whose results in DIR/results
# (or outputs) differ (lt_differ) between the two builds, with `RUN NAME`
# (lt_run, which runs both builds again and prints the line of the new
# results), and puts
# the new results in DIR/results in place of the old. The first run's
# outputs are kept as DIR/emit/NAME.out.1 and DIR/ref/NAME.out.1. Some
# tests compare the kernel's clock with time(), which can trail it by a
# tick at a second boundary (functional/ipc_msg, nightly run 51117783899,
# #551), and pass on a second run: so only a difference that persists is
# one (lt_check). Every re-run is logged, with the first run's outputs and
# the second run's results, so that a flaky test stays visible. Sets lt_nr,
# the number of re-runs.
lt_retry() {
  local d=$1 run=$2 n a b w line
  lt_nr=0
  : > "$d/results.retry"
  while read -r n a b; do
    if lt_differ "$d" "$n" "$a" "$b"; then
      lt_nr=$((lt_nr + 1))
      if [ "$a" = "$b" ]; then echo "note: libc-test $n: both builds give $a, with different output; running both again"
      else echo "note: libc-test $n: the --emit=c build gives $a, the reference $b; running both again"; fi
      for w in emit ref; do
        sed "s/^/  $w (first run): /" "$d/$w/$n.out" 2>/dev/null | head -5
        mv -f "$d/$w/$n.out" "$d/$w/$n.out.1" 2>/dev/null
      done
      line=$("$run" "$n" < /dev/null)
      if [ -n "$line" ]; then
        echo "note: libc-test $n: on the second run: ${line#"$n "}"
        echo "$line" >> "$d/results.retry"
      else echo "note: libc-test $n: no result from the second run"; fi
    else
      echo "$n $a $b" >> "$d/results.retry"
    fi
  done < "$d/results"
  mv -f "$d/results.retry" "$d/results"
}

# lt_check DIR LIST: DIR/scheduled names the tests run, DIR/results has a
# line `NAME RESULT-EMIT RESULT-REF` for each (sorted), and DIR/emit/NAME.out
# and DIR/ref/NAME.out their outputs. There must be exactly one result for
# each test; the results must agree; a test that fails in both must be
# listed in LIST as fails-in-both, and fail in the documented way: the same
# output in both (apart from the build's directory), with every `expect`
# string of the test. Prints the counts (lt_np, lt_nb, lt_nf) and a FAIL line
# for each problem; returns 1 if there is one.
lt_check() {
  local d=$1 list=$2 bad=0 n a b w
  if ! cmp -s "$d/scheduled" <(awk '{ print $1 }' "$d/results"); then
    echo "FAIL libc-test: the results are not one for each test:"
    diff "$d/scheduled" <(awk '{ print $1 }' "$d/results") | head -10 | sed 's/^/  /'; bad=1
  fi
  local -A may_fail=()
  for n in $(awk '!/^#/ && $2 == "fails-in-both" { print $1 }' "$list"); do may_fail[$n]=1; done
  lt_np=0; lt_nf=0; lt_nb=0
  while read -r n a b; do
    if [ "$a" = PASS ] && [ "$b" = PASS ]; then lt_np=$((lt_np + 1))
    elif [ "${a%%[*}" = FAIL ] && [ "${b%%[*}" = FAIL ]; then
      lt_nb=$((lt_nb + 1))
      if [ -z "${may_fail[$n]:-}" ]; then
        echo "FAIL libc-test $n: fails in both builds ($a, $b) and is not listed in $(basename "$list")"; bad=1; continue
      fi
      if ! lt_same_out "$d" "$n"; then
        echo "FAIL libc-test $n: fails in both builds, with different output:"
        diff <(sed 's|/emit/|/BUILD/|g' "$d/emit/$n.out") <(sed 's|/ref/|/BUILD/|g' "$d/ref/$n.out") | head -10 | sed 's/^/  /'; bad=1
      fi
      local want=()
      mapfile -t want < <(lt_expect "$n" "$list")
      [ ${#want[@]} -gt 0 ] || { echo "FAIL libc-test $n: listed as fails-in-both without expect lines"; bad=1; }
      for w in "${want[@]}"; do
        grep -qF -- "$w" "$d/ref/$n.out" ||
          { echo "FAIL libc-test $n: fails in both builds, but not with \"$w\":"; head -5 "$d/ref/$n.out" | sed 's/^/  /'; bad=1; }
      done
    else
      lt_nf=$((lt_nf + 1)); echo "FAIL libc-test $n: the --emit=c build gives $a, the reference $b"
      sed 's/^/  emit: /' "$d/emit/$n.out" | head -5; sed 's/^/  ref:  /' "$d/ref/$n.out" | head -5; bad=1
    fi
  done < "$d/results"
  return $bad
}

# Self-tests of the checks, on made-up results: each must be rejected.
selftest() { # NAME EXPECTED-STATUS COMMAND...
  local name=$1 want=$2; shift 2
  "$@" > "$work/selftest.out" 2>&1; local got=$?
  if [ $got != "$want" ]; then echo "FAIL self-test: $name (status $got, expected $want)"; cat "$work/selftest.out" | head -5; fail=1
  else echo "ok self-test: $name"; fi
}
st="$work/selftest"; mkdir -p "$st/emit/t" "$st/ref/t"
printf 'reason R expr.undeclared ^h\\.h$ ^\x27r(8|9|10)\x27\\sundeclared$\nt/a.c R\n' > "$st/excl.txt"
mkdir -p "$st/excl/t"
jdiag() { printf '{"id":"expr.undeclared","severity":"error","message":"%s","range":{"start":{"file":"h.h"}}}\n' "$1"; }
jdiag "'r10' undeclared" > "$st/excl/t/a.json"; echo 1 > "$st/excl/t/a.rc"
selftest "an exclusion that applies" 0 python3 -I "$HERE/excluded.py" "$st/excl.txt" "$st/excl" t/a.c
echo 139 > "$st/excl/t/a.rc"
selftest "an excluded file whose frontend crashes" 1 python3 -I "$HERE/excluded.py" "$st/excl.txt" "$st/excl" t/a.c
echo 1 > "$st/excl/t/a.rc"; jdiag "'a4' undeclared" >> "$st/excl/t/a.json"
selftest "an excluded file with another error than its reason's" 1 python3 -I "$HERE/excluded.py" "$st/excl.txt" "$st/excl" t/a.c
printf 't/x fails-in-both because\nt/x expect known failure\n' > "$st/list.txt"
printf 't/p\nt/x\n' > "$st/scheduled"
printf 't/p PASS PASS\n' > "$st/results"
selftest "a missing result" 1 lt_check "$st" "$st/list.txt"
printf 't/p PASS PASS\nt/x FAIL[[status_1]1] FAIL[[status_1]1]\n' > "$st/results"
echo "known failure" > "$st/emit/t/x.out"; echo "known failure" > "$st/ref/t/x.out"
selftest "a documented failure in both builds" 0 lt_check "$st" "$st/list.txt"
printf 't/p PASS PASS\nt/p PASS PASS\nt/x FAIL[[status_1]1] FAIL[[status_1]1]\n' > "$st/results"
selftest "a test with two results" 1 lt_check "$st" "$st/list.txt"
printf 't/p PASS PASS\nt/x FAIL[[signal_Segmentation_fault]1] FAIL[[status_1]1]\n' > "$st/results"
echo "FAIL t/x [signal Segmentation fault]" > "$st/emit/t/x.out"
selftest "a crash where the reference has the documented failure" 1 lt_check "$st" "$st/list.txt"
printf 't/p PASS PASS\nt/x FAIL[[status_1]1] FAIL[[status_1]1]\n' > "$st/results"
echo "another failure" > "$st/emit/t/x.out"; echo "another failure" > "$st/ref/t/x.out"
selftest "another failure in both builds than the documented one" 1 lt_check "$st" "$st/list.txt"
# lt_retry: a test whose builds differ is run again, once, in both builds,
# and only the second run's results count; the others are not run again.
# st_run_pass and st_run_fail stand for lt_run: the second run agrees, or
# differs again.
st_run_pass() { echo "$1" >> "$st/reruns"; echo pass > "$st/emit/$1.out"; echo pass > "$st/ref/$1.out"; echo "$1 PASS PASS"; }
st_run_fail() { echo "$1" >> "$st/reruns"; echo "FAIL $1 [status 1]" > "$st/emit/$1.out"; echo pass > "$st/ref/$1.out"; echo "$1 FAIL[[status_1]1] PASS"; }
# st_retry RUN STATUS: lt_retry with RUN, which must log the re-run of t/f
# and run nothing else again, and then lt_check, which must give STATUS.
st_retry() {
  printf 't/f\nt/p\nt/x\n' > "$st/scheduled"
  printf 't/f FAIL[[status_1]1] PASS\nt/p PASS PASS\nt/x FAIL[[status_1]1] FAIL[[status_1]1]\n' > "$st/results"
  echo "FAIL t/f [status 1]" > "$st/emit/t/f.out"; echo pass > "$st/ref/t/f.out"
  echo "known failure" > "$st/emit/t/x.out"; echo "known failure" > "$st/ref/t/x.out"
  rm -f "$st/reruns"
  lt_retry "$st" "$1" > "$st/retry.log"
  grep -q '^note: libc-test t/f: the --emit=c build gives FAIL\[\[status_1\]1\], the reference PASS; running both again$' "$st/retry.log" &&
    grep -q '^note: libc-test t/f: on the second run: ' "$st/retry.log" && [ "$lt_nr" = 1 ] &&
    [ "$(cat "$st/reruns")" = t/f ] && [ -f "$st/emit/t/f.out.1" ] && [ -f "$st/ref/t/f.out.1" ] ||
    { echo "lt_retry did not run t/f, and only t/f, again, with a note:"; cat "$st/retry.log"; return 2; }
  lt_check "$st" "$st/list.txt"; [ $? = "$2" ]
}
selftest "a difference between the builds that goes away when run again" 0 st_retry st_run_pass 0
selftest "a difference between the builds that persists when run again" 0 st_retry st_run_fail 1
# A documented failure in both builds whose outputs differ (one with an
# extra line) is run again too; st_run_known gives the documented failure.
st_run_known() { echo "$1" >> "$st/reruns"; echo "known failure" > "$st/emit/$1.out"; echo "known failure" > "$st/ref/$1.out"; echo "$1 FAIL[[status_1]1] FAIL[[status_1]1]"; }
st_retry_out() {
  printf 't/x\n' > "$st/scheduled"; printf 't/x FAIL[[status_1]1] FAIL[[status_1]1]\n' > "$st/results"
  printf 'known failure\nan extra failure\n' > "$st/emit/t/x.out"; echo "known failure" > "$st/ref/t/x.out"
  rm -f "$st/reruns"
  lt_retry "$st" st_run_known > "$st/retry.log"
  grep -q '^note: libc-test t/x: both builds give .*, with different output; running both again$' "$st/retry.log" &&
    [ "$lt_nr" = 1 ] && [ "$(cat "$st/reruns")" = t/x ] ||
    { echo "lt_retry did not run t/x again, with a note:"; cat "$st/retry.log"; return 2; }
  lt_check "$st" "$st/list.txt"
}
selftest "a failure in both builds with different output that goes away when run again" 0 st_retry_out

# Not fetched when the staged collection hashes none of its projects.
if staged_skipped musl && staged_skipped musl-crt && staged_skipped musl-generic && staged_skipped musl-excluded; then staged_finish musl.sh; fi
fetch musl-1.2.5.tar.gz https://musl.libc.org/releases/musl-1.2.5.tar.gz \
  a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4 || exit 1
src=$(unpack "$CACHE/musl-1.2.5.tar.gz") || { echo "FAIL extracting musl"; exit 1; }
M="$src/musl-1.2.5"
[ -f "$M/Makefile" ] || { echo "FAIL musl: no $M/Makefile"; exit 1; }

. "$HERE/musl-setup.sh"
gen="$work/musl-gen"
musl_gen "$M" "$gen" || { echo "FAIL musl: the generated headers"; exit 1; }
# The generated headers' -I paths relative to M, where every run of the
# frontend and of GCC with these flags starts: an absolute path names the
# temporary directory in the line markers of the preprocessed text, and the
# staged oracle's hashes (`staged_hash`, which replaces the path but cannot
# undo the offsets after it) would depend on the length of TMPDIR (#337).
rgen=$(realpath --relative-to="$M" "$gen") && [ -d "$M/$rgen/obj/include" ] ||
  { echo "FAIL musl: no path to the generated headers from $M"; exit 1; }
musl_flags "$rgen"; flags=("${musl_flags[@]}")
export UNIT_GCC_FLAGS="-ffreestanding -nostdinc -fno-stack-protector -frounding-math -fexcess-precision=standard -fno-strict-aliasing"
export UNIT_KEEP_DIRS=1

mapfile -t all < <(musl_sources "$M")
mapfile -t csrc < <(printf '%s\n' "${all[@]}" | grep '\.c$')
mapfile -t ssrc < <(printf '%s\n' "${all[@]}" | grep -v '\.c$')
# The generic C files that the x86_64 files replace: elaborated and
# compiled as the others, but not in libc.a.
mapfile -t generic < <(musl_replaced "$M")
# The other malloc, src/malloc/oldmalloc/*.c: elaborated and compiled as the
# others, but not in libc.a, which has mallocng's __libc_malloc_impl,
# __libc_free, aligned_alloc and the rest that oldmalloc defines too (musl
# builds one MALLOC_DIR).
mapfile -t unselected < <(musl_unselected "$M")
# musl 1.2.5 for x86_64: 1315 C files and 30 assembly files, 48 generic
# files they replace, and 3 of oldmalloc.
if [ ${#csrc[@]} != 1315 ] || [ ${#ssrc[@]} != 30 ] || [ ${#generic[@]} != 48 ] || [ ${#unselected[@]} != 3 ]; then
  echo "FAIL musl: ${#csrc[@]} C and ${#ssrc[@]} assembly sources, ${#generic[@]} replaced ones and ${#unselected[@]} of oldmalloc (expected 1315, 30, 48 and 3)"; exit 1
fi

# The exclusions: `FILE REASON[,REASON...]` lines (the reasons are defined in
# the file).
mapfile -t excluded < <(awk '!/^#/ && NF == 2 && $1 != "reason" { print $1 }' "$EXCL")
declare -A is_src is_generic is_unsel is_excl
for f in "${csrc[@]}"; do is_src[$f]=1; done
for f in "${generic[@]}"; do is_generic[$f]=1; done
for f in "${unselected[@]}"; do is_unsel[$f]=1; done
for f in "${excluded[@]}"; do
  is_excl[$f]=1
  [ -n "${is_src[$f]:-}${is_generic[$f]:-}${is_unsel[$f]:-}" ] || { echo "FAIL musl: excluded file $f is not a source"; fail=1; }
done
included=(); excl_libc=(); generic_in=(); unsel_in=()
for f in "${csrc[@]}"; do if [ -n "${is_excl[$f]:-}" ]; then excl_libc+=("$f"); else included+=("$f"); fi; done
for f in "${generic[@]}"; do [ -n "${is_excl[$f]:-}" ] || generic_in+=("$f"); done
for f in "${unselected[@]}"; do [ -n "${is_excl[$f]:-}" ] || unsel_in+=("$f"); done
o="$work/musl"
mkdir -p "$o/ref"

# (oldmalloc's objects are made, in $o/src/malloc/oldmalloc, but only
# included's go into libc.a, below.)
units musl "$M" "$o" c99 lib "${flags[@]}" -- "${included[@]}" "${unsel_in[@]}"
musl_ok=$units_ok
units musl-crt "$M" "$o" c99 lib "${flags[@]}" -DCRT -- crt/crt1.c
[ $units_ok = 1 ] || musl_ok=0
units musl-generic "$M" "$o/generic" c99 lib "${flags[@]}" -- "${generic_in[@]}"
[ $units_ok = 1 ] || musl_ok=0

if [ -n "${STAGED_HASHES:-}" ]; then
  staged_hash_excluded musl-excluded "$M" c99 "${flags[@]}" -- "${excluded[@]}"
  staged_finish musl.sh
fi

# excluded FILE FLAGS...: the frontend's diagnostics of an excluded file (for
# excluded.py), and GCC's object of it.
excluded_unit() {
  local f=$1; shift
  local e="$o/excl/${f%.c}"
  mkdir -p "$(dirname "$e")" "$(dirname "$o/ref/${f%.c}")"
  cd "$M" || return 1
  "$BIN" --cc="$GCC" -std=c99 "$@" -w --diagnostics=json "$f" > /dev/null 2> "$e.json"
  echo $? > "$e.rc"
  "$GCC" -O0 -std=c99 $UNIT_GCC_FLAGS "$@" -w -c "$f" -o "$o/ref/${f%.c}.o" 2> "$e.gcc" ||
    { echo "FAIL musl/$f: GCC rejects the original"; head -5 "$e.gcc" | sed 's/^/  /'; return 1; }
}
export -f excluded_unit
export o M
t1=$SECONDS
printf '%s\0' "${excluded[@]}" | xargs -0 -I{} -P "$JOBS" bash -c 'excluded_unit "$@"' _ {} "${flags[@]}" ||
  { echo "FAIL musl: the excluded files"; fail=1; musl_ok=0; }
if python3 -I "$HERE/excluded.py" "$EXCL" "$o/excl" "${excluded[@]}"; then
  echo "ok musl: ${#excluded[@]} excluded files fail with the errors their reasons account for ($((SECONDS - t1)) s)"
else
  fail=1; musl_ok=0
fi

# The assembly files, assembled unchanged (musl's AS_CMD is its CC_CMD), and
# crti.s and crtn.s.
for f in "${ssrc[@]}" crt/x86_64/crti.s crt/x86_64/crtn.s; do
  mkdir -p "$o/asm/$(dirname "$f")"
  (cd "$M" && "$GCC" -std=c99 $UNIT_GCC_FLAGS "${flags[@]}" -c "$f" -o "$o/asm/${f%.s}.o") ||
    { echo "FAIL musl: GCC does not assemble $f"; fail=1; musl_ok=0; }
done

[ $musl_ok = 1 ] || { echo "FAIL musl: no libc.a ($((SECONDS - t0)) s)"; exit 1; }

# The two libraries, and their startup files.
emit="$o/lib-emit"; ref="$o/lib-ref"
mkdir -p "$emit" "$ref"
eobjs=(); robjs=()
for f in "${included[@]}"; do eobjs+=("$o/${f%.c}.o"); robjs+=("$o/ref/${f%.c}.o"); done
for f in "${excl_libc[@]}"; do eobjs+=("$o/ref/${f%.c}.o"); robjs+=("$o/ref/${f%.c}.o"); done
for f in "${ssrc[@]}"; do eobjs+=("$o/asm/${f%.s}.o"); robjs+=("$o/asm/${f%.s}.o"); done
ar rcs "$emit/libc.a" "${eobjs[@]}" && ar rcs "$ref/libc.a" "${robjs[@]}" ||
  { echo "FAIL musl: ar"; exit 1; }
cp "$o/crt/crt1.o" "$emit/crt1.o" && cp "$o/ref/crt/crt1.o" "$ref/crt1.o" &&
  for l in "$emit" "$ref"; do cp "$o/asm/crt/x86_64/crti.o" "$o/asm/crt/x86_64/crtn.o" "$l/"; done ||
  { echo "FAIL musl: the startup files"; exit 1; }
# Both define the same external symbols (each inventory must succeed, and
# not be empty).
syms() { "$NM" -g --defined-only "$1" > "$1.nm" 2> /dev/null && awk 'NF == 3 { print $2, $3 }' "$1.nm" | sort > "$1.syms" && [ -s "$1.syms" ]; }
if ! syms "$emit/libc.a" || ! syms "$ref/libc.a"; then
  echo "FAIL musl: the symbol inventory of a libc.a failed ($NM)"; fail=1
elif ! cmp -s "$emit/libc.a.syms" "$ref/libc.a.syms"; then
  echo "FAIL musl: the two libc.a define different symbols"; fail=1
fi
echo "ok musl: libc.a from ${#included[@]} --emit=c objects, ${#excl_libc[@]} excluded files' GCC objects and ${#ssrc[@]} assembled files ($((SECONDS - t0)) s)"

# The installed headers (musl's install-headers: include/, then bits/ from
# arch/x86_64, arch/generic and the generated ones, in that order of
# precedence).
sys="$work/musl-include"
mkdir -p "$sys/bits"
cp -R "$M/include/." "$sys/" && cp "$M"/arch/generic/bits/*.h "$sys/bits/" &&
  cp "$M"/arch/x86_64/bits/*.h "$sys/bits/" && cp "$gen"/obj/include/bits/*.h "$sys/bits/" ||
  { echo "FAIL musl: installing the headers"; exit 1; }

# libc-test (MIT), a snapshot of its repository: `git archive` of the commit.
# The tar file is cached; its SHA-256 pins it, with the commit.
LTC=f2bac7711bec93467b73bec1465579ea0b8d5071
LTSHA=683625fc910e0cc408a18b9b130fa5ff96bab7ff7bf0414704079ec43ffae4c1
lt_tar="$CACHE/libc-test-$LTC.tar"
if [ ! -f "$lt_tar" ] || ! echo "$LTSHA  $lt_tar" | sha256sum -c --quiet - 2>/dev/null; then
  g=$(mktemp -d "$work/git.XXXXXX")
  git init -q --bare "$g" &&
    backoff "fetching libc-test" timeout 600 git -C "$g" fetch -q https://repo.or.cz/libc-test.git '+refs/heads/*:refs/heads/*' &&
    git -C "$g" -c core.autocrlf=false archive --format=tar --prefix=libc-test/ "$LTC" > "$lt_tar.tmp" &&
    mv "$lt_tar.tmp" "$lt_tar" || { echo "FAIL fetching libc-test $LTC"; exit 1; }
fi
echo "$LTSHA  $lt_tar" | sha256sum -c --quiet - || { echo "FAIL checksum of libc-test-$LTC.tar"; rm -f "$lt_tar"; exit 1; }
ltsrc=$(mktemp -d "$work/src.XXXXXX")
tar xf "$lt_tar" -C "$ltsrc" || { echo "FAIL extracting libc-test"; exit 1; }
LT="$ltsrc/libc-test"
lb="$work/libc-test"
mkdir -p "$lb/common"

# The libc-test Makefile's CFLAGS (with its config.mak.def), against musl's
# headers and GCC's own (as musl-gcc's specs give them).
ltflags=(-std=c99 -D_POSIX_C_SOURCE=200809L -Wall -Wno-unused-function -Wno-missing-braces -Wno-unused
  -Wno-overflow -Wno-unknown-pragmas -fno-builtin -frounding-math -Werror=implicit-function-declaration
  -Werror=implicit-int -Werror=pointer-sign -Werror=pointer-arith -D_FILE_OFFSET_BITS=64
  -nostdinc -isystem "$sys" -isystem "$("$GCC" -print-file-name=include)" "-I$lb/common" "-I$LT/src/common")
# The API test's options.h (the Makefile's rule).
"$GCC" "${ltflags[@]}" -E - < "$LT/src/common/options.h.in" | awk '
  /optiongroups_unistd_end/ {s=1; next}
  !s || !NF || /^#/ {next}
  !a {a=$1; if(NF==1)next}
  {print "#define "a" "$NF; a=""}' > "$lb/common/options.h" || { echo "FAIL libc-test: options.h"; exit 1; }

# lt_cc SRC [FLAGS...]: compiles $LT/src/SRC.c to $lb/SRC.o.
lt_cc() {
  local n=$1; shift
  mkdir -p "$(dirname "$lb/$n")"
  "$GCC" "${ltflags[@]}" "$@" -c "$LT/src/$n.c" -o "$lb/$n.o" 2> "$lb/$n.cc.err" ||
    { echo "FAIL libc-test: GCC does not compile $n.c:"; head -5 "$lb/$n.cc.err" | sed 's/^/  /'; return 1; }
}

# The tests, as libc-test's Makefile has them: every src/DIR/NAME.c, apart
# from the helpers of others (*_dso) and the dynamically linked tests (the
# static flavour, NAME-static.exe, is the one built; the math tests, which
# the Makefile only links dynamically, are linked statically too).
mapfile -t dynamic_only < <(awk '!/^#/ && $2 == "dynamic-only" { print $1 }' "$LTEXCL")
mapfile -t tests < <(cd "$LT/src" && ls functional/*.c regression/*.c math/*.c musl/*.c | sed 's/\.c$//' |
  grep -v '_dso$' | grep -vxF -f <(printf '%s\n' "${dynamic_only[@]}"))
ltok=1
for c in "$LT"/src/common/*.c; do
  n=common/$(basename "$c" .c); lt_cc "$n" || ltok=0
done
rm -f "$lb/common/libtest.a"
ar rcs "$lb/common/libtest.a" $(ls "$lb"/common/*.o | grep -v '/runtest\.o$') || ltok=0
export lb LT
export -f lt_cc
ltflags_s=$(printf '%q ' "${ltflags[@]}")
export ltflags_s
# (Arrays do not cross into the workers.)
lt_cc_w() { eval "ltflags=($ltflags_s)"; lt_cc "$@"; }
export -f lt_cc_w
printf '%s\n' "${tests[@]}" functional/tls_align_dso | xargs -P "$JOBS" -I{} bash -c 'lt_cc_w "$1" $( [ "$1" = musl/pleval ] && echo -w )' _ {} ||
  ltok=0
[ $ltok = 1 ] || { echo "FAIL libc-test: compiling ($((SECONDS - t0)) s)"; exit 1; }
# The API test: each header's file must compile (with the Makefile's
# -pedantic-errors -Werror), apart from those listed as `api-error`, whose
# errors (GCC's, in the C locale) must each contain one of their `expect`
# strings, every one of which must appear: errors of musl's headers, the
# same for both builds. main.exe links the others.
mapfile -t api_errors < <(awk '!/^#/ && $2 == "api-error" { print $1 }' "$LTEXCL")
declare -A api_err
for n in "${api_errors[@]}"; do api_err[$n]=1; done
ls "$LT"/src/api/*.c | sed "s|^$LT/src/||; s/\.c\$//" | LC_ALL=C xargs -P "$JOBS" -I{} bash -c 'lt_cc_w "$1" -pedantic-errors -Werror -Wno-unused -D_XOPEN_SOURCE=700 > /dev/null' _ {}
api=()
for c in "$LT"/src/api/*.c; do
  n=api/$(basename "$c" .c)
  if [ -f "$lb/$n.o" ]; then
    [ -n "${api_err[$n]:-}" ] && { echo "FAIL libc-test: $n is listed as api-error, and compiles"; fail=1; }
    [ $n = api/main ] || api+=("$lb/$n.o")
  elif [ -z "${api_err[$n]:-}" ]; then
    echo "FAIL libc-test: GCC does not compile $n.c:"; grep -m5 'error:' "$lb/$n.cc.err" | sed 's/^/  /'; fail=1
  else
    mapfile -t want < <(lt_expect "$n")
    [ ${#want[@]} -gt 0 ] || { echo "FAIL libc-test: $n has no expect lines"; fail=1; }
    while IFS= read -r line; do
      hit=0; for w in "${want[@]}"; do [[ $line == *"$w"* ]] && hit=1; done
      [ $hit = 1 ] || { echo "FAIL libc-test: $n.c: an error its listing does not account for:"; echo "  $line"; fail=1; }
    done < <(grep 'error:' "$lb/$n.cc.err")
    for w in "${want[@]}"; do
      grep -qF -- "$w" "$lb/$n.cc.err" || { echo "FAIL libc-test: $n.c: no error with \"$w\""; fail=1; }
    done
  fi
done
api+=("$lb/api/main.o")

# lt_link LIBDIR OUT OBJS...: a static program, with musl's startup files and
# GCC's (crtbeginT.o for static programs), libc.a and libgcc.
CRTB=$("$GCC" -print-file-name=crtbeginT.o); CRTE=$("$GCC" -print-file-name=crtend.o)
LIBGCC=$("$GCC" -print-libgcc-file-name); LIBGCC_EH=$("$GCC" -print-file-name=libgcc_eh.a)
lt_link() {
  local l=$1 out=$2; shift 2
  "$GCC" -static -nostdlib -no-pie -o "$out" "$l/crt1.o" "$l/crti.o" "$CRTB" "$@" "$lb/common/libtest.a" \
    -Wl,--start-group "$l/libc.a" "$LIBGCC" "$LIBGCC_EH" -Wl,--end-group "$CRTE" "$l/crtn.o" 2> "$out.ld.err"
}
lt_link "$ref" "$lb/runtest.exe" "$lb/common/runtest.o" || { echo "FAIL libc-test: linking runtest"; cat "$lb/runtest.exe.ld.err"; exit 1; }
for w in emit ref; do
  l=$emit; [ $w = ref ] && l=$ref
  mkdir -p "$lb/$w"
  for n in "${tests[@]}"; do
    mkdir -p "$(dirname "$lb/$w/$n")"
    extra=(); [ "$n" = functional/tls_align ] && extra=("$lb/functional/tls_align_dso.o")
    lt_link "$l" "$lb/$w/$n.exe" "$lb/$n.o" "${extra[@]}" ||
      { echo "FAIL libc-test: linking $n against the $w libc.a:"; head -5 "$lb/$w/$n.exe.ld.err" | sed 's/^/  /'; ltok=0; }
  done
  mkdir -p "$lb/$w/api"
  lt_link "$l" "$lb/$w/api/main.exe" "${api[@]}" ||
    { echo "FAIL libc-test: linking api/main against the $w libc.a:"; head -5 "$lb/$w/api/main.exe.ld.err" | sed 's/^/  /'; ltok=0; }
done
[ $ltok = 1 ] || { echo "FAIL libc-test: linking ($((SECONDS - t0)) s)"; exit 1; }

# lt_run NAME: runs both builds of a test, one after the other, each in a new
# directory, and prints `NAME RESULT-EMIT RESULT-REF` (PASS, or FAIL and
# runtest's reason).
lt_run() {
  local n=$1 w r res=()
  for w in emit ref; do
    local d
    d=$(mktemp -d "$lb/run.XXXXXX")
    (cd "$d" && TMPDIR="$d" timeout -k 10 300 "$lb/runtest.exe" -t 120 "$lb/$w/$n.exe" > "$lb/$w/$n.out" 2>&1)
    r=$?
    if [ $r = 0 ]; then res+=(PASS)
    else res+=("FAIL[$(grep -m1 -o 'FAIL [^ ]* \[.*\]' "$lb/$w/$n.out" | sed 's/^FAIL [^ ]* //; s/ /_/g')$r]"); fi
    chmod -R u+rwx "$d" 2>/dev/null; rm -rf "$d"
  done
  echo "$n ${res[0]} ${res[1]}"
}
export -f lt_run
t1=$SECONDS
printf '%s\n' "${tests[@]}" api/main | sort > "$lb/scheduled"
xargs -P "$JOBS" -I{} bash -c 'lt_run "$1"' _ {} < "$lb/scheduled" > "$lb/results.raw"
xs=$?
sort "$lb/results.raw" > "$lb/results"
[ $xs = 0 ] || { echo "FAIL libc-test: a worker failed (xargs exits with $xs)"; fail=1; }
lt_retry "$lb" lt_run
lt_check "$lb" "$LTEXCL" || fail=1
echo "libc-test: $(wc -l < "$lb/results") tests; both builds pass $lt_np, both fail $lt_nb, they differ on $lt_nf, after re-running $lt_nr ($((SECONDS - t1)) s)"
mapfile -t maybe < <(awk '!/^#/ && $2 == "fails-in-both" { print $1 }' "$LTEXCL")
for n in "${maybe[@]}"; do
  grep -q "^$n PASS PASS$" "$lb/results" && echo "note: libc-test $n is listed as failing in both builds, and passes in both here"
done
[ $fail = 0 ] && echo "ok musl and libc-test: the results agree test by test ($((SECONDS - t0)) s)"
exit $fail
