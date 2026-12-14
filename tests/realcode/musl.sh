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
#    elaborate, with exactly the errors its listed reasons account for
#    (musl-excluded.py), so that no exclusion hides another error.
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
#    builds of a test one after the other, in a new directory. The results
#    must agree test by test; a test that fails in both builds must be
#    listed in libc-test-exclusions.txt, with its reason.
#
# CFRONTEND_REALCODE_JOBS jobs run at a time (lib.sh).
. "$(dirname "$0")/lib.sh"
HERE="$ROOT/tests/realcode"
EXCL="$HERE/musl-exclusions.txt"
LTEXCL="$HERE/libc-test-exclusions.txt"
t0=$SECONDS

fetch musl-1.2.5.tar.gz https://musl.libc.org/releases/musl-1.2.5.tar.gz \
  a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4 || exit 1
src=$(unpack "$CACHE/musl-1.2.5.tar.gz") || { echo "FAIL extracting musl"; exit 1; }
M="$src/musl-1.2.5"
[ -f "$M/Makefile" ] || { echo "FAIL musl: no $M/Makefile"; exit 1; }

# The generated headers (musl's Makefile: obj/include/bits/alltypes.h with
# tools/mkalltypes.sed, whose three substitutions are these; bits/syscall.h;
# and version.h, from VERSION as tools/version.sh does without .git).
gen="$work/musl-gen"
mkdir -p "$gen/obj/include/bits" "$gen/obj/src/internal"
sed -e '/^TYPEDEF/s/TYPEDEF \(.*\) \([^ ]*\);$/#if defined(__NEED_\2) \&\& !defined(__DEFINED_\2)\
typedef \1 \2;\
#define __DEFINED_\2\
#endif\
/' -e '/^STRUCT/s/STRUCT * \([^ ]*\) \(.*\);$/#if defined(__NEED_struct_\1) \&\& !defined(__DEFINED_struct_\1)\
struct \1 \2;\
#define __DEFINED_struct_\1\
#endif\
/' -e '/^UNION/s/UNION * \([^ ]*\) \(.*\);$/#if defined(__NEED_union_\1) \&\& !defined(__DEFINED_union_\1)\
union \1 \2;\
#define __DEFINED_union_\1\
#endif\
/' "$M/arch/x86_64/bits/alltypes.h.in" "$M/include/alltypes.h.in" > "$gen/obj/include/bits/alltypes.h"
{ cat "$M/arch/x86_64/bits/syscall.h.in"; sed -n -e 's/__NR_/SYS_/p' < "$M/arch/x86_64/bits/syscall.h.in"; } \
  > "$gen/obj/include/bits/syscall.h"
[ "$(cat "$M/VERSION")" = 1.2.5 ] || { echo "FAIL musl: VERSION is not 1.2.5"; exit 1; }
printf '#define VERSION "%s"\n' 1.2.5 > "$gen/obj/src/internal/version.h"

# musl's CFLAGS_ALL (its include path, in its order).
flags=(-D_XOPEN_SOURCE=700 -Iarch/x86_64 -Iarch/generic "-I$gen/obj/src/internal" -Isrc/include
       -Isrc/internal "-I$gen/obj/include" -Iinclude)
export UNIT_GCC_FLAGS="-ffreestanding -nostdinc -fno-stack-protector -frounding-math -fexcess-precision=standard -fno-strict-aliasing"
export UNIT_KEEP_DIRS=1

# The Makefile's selection for ARCH=x86_64 (BASE_SRCS, ARCH_SRCS and
# REPLACED_OBJS, for LIBC_OBJS).
sources() {
  (cd "$M" && shopt -s nullglob && {
    local d f r base=() arch=()
    for d in src/*/ src/malloc/mallocng/; do base+=("$d"*.c); arch+=("$d"x86_64/*.[csS]); done
    declare -A repl
    for f in "${arch[@]}"; do r=${f/\/x86_64\//\/}; repl[${r%.*}]=1; done
    for f in "${base[@]}"; do [ -z "${repl[${f%.c}]:-}" ] && echo "$f"; done
    printf '%s\n' "${arch[@]}"
  } | sort)
}
mapfile -t all < <(sources)
mapfile -t csrc < <(printf '%s\n' "${all[@]}" | grep '\.c$')
mapfile -t ssrc < <(printf '%s\n' "${all[@]}" | grep -v '\.c$')
# musl 1.2.5 for x86_64: 1315 C files and 30 assembly files.
if [ ${#csrc[@]} != 1315 ] || [ ${#ssrc[@]} != 30 ]; then
  echo "FAIL musl: ${#csrc[@]} C and ${#ssrc[@]} assembly sources (expected 1315 and 30)"; exit 1
fi

# The exclusions: `FILE REASON[,REASON...]` lines (the reasons are defined in
# the file).
mapfile -t excluded < <(awk '!/^#/ && NF == 2 && $1 != "reason" { print $1 }' "$EXCL")
declare -A is_src
for f in "${csrc[@]}"; do is_src[$f]=1; done
for f in "${excluded[@]}"; do
  [ -n "${is_src[$f]:-}" ] || { echo "FAIL musl: excluded file $f is not a source"; fail=1; }
done
mapfile -t included < <(printf '%s\n' "${csrc[@]}" | grep -vxF -f <(printf '%s\n' "${excluded[@]}"))
o="$work/musl"
mkdir -p "$o/ref"

units musl "$M" "$o" c99 lib "${flags[@]}" -- "${included[@]}"
musl_ok=$units_ok
units musl-crt "$M" "$o" c99 lib "${flags[@]}" -DCRT -- crt/crt1.c
[ $units_ok = 1 ] || musl_ok=0

# excluded FILE FLAGS...: the frontend's diagnostics of an excluded file (for
# musl-excluded.py), and GCC's object of it.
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
if python3 -I "$HERE/musl-excluded.py" "$EXCL" "$o/excl" "${excluded[@]}"; then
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
for f in "${excluded[@]}"; do eobjs+=("$o/ref/${f%.c}.o"); robjs+=("$o/ref/${f%.c}.o"); done
for f in "${ssrc[@]}"; do eobjs+=("$o/asm/${f%.s}.o"); robjs+=("$o/asm/${f%.s}.o"); done
ar rcs "$emit/libc.a" "${eobjs[@]}" && ar rcs "$ref/libc.a" "${robjs[@]}" ||
  { echo "FAIL musl: ar"; exit 1; }
cp "$o/crt/crt1.o" "$emit/crt1.o" && cp "$o/ref/crt/crt1.o" "$ref/crt1.o" &&
  for l in "$emit" "$ref"; do cp "$o/asm/crt/x86_64/crti.o" "$o/asm/crt/x86_64/crtn.o" "$l/"; done ||
  { echo "FAIL musl: the startup files"; exit 1; }
# Both define the same external symbols.
syms() { "$NM" -g --defined-only "$1" 2> /dev/null | awk 'NF == 3 { print $2, $3 }' | sort; }
if ! cmp -s <(syms "$emit/libc.a") <(syms "$ref/libc.a"); then
  echo "FAIL musl: the two libc.a define different symbols"; fail=1
fi
echo "ok musl: libc.a from ${#included[@]} --emit=c objects, ${#excluded[@]} excluded files' GCC objects and ${#ssrc[@]} assembled files ($((SECONDS - t0)) s)"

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
    timeout 600 git -C "$g" fetch -q https://repo.or.cz/libc-test.git '+refs/heads/*:refs/heads/*' &&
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
# errors are those of musl's headers, the same for both builds; main.exe
# links the others.
mapfile -t api_errors < <(awk '!/^#/ && $2 == "api-error" { print $1 }' "$LTEXCL")
declare -A api_err
for n in "${api_errors[@]}"; do api_err[$n]=1; done
ls "$LT"/src/api/*.c | sed "s|^$LT/src/||; s/\.c\$//" | xargs -P "$JOBS" -I{} bash -c 'lt_cc_w "$1" -pedantic-errors -Werror -Wno-unused -D_XOPEN_SOURCE=700 > /dev/null' _ {}
api=()
for c in "$LT"/src/api/*.c; do
  n=api/$(basename "$c" .c)
  if [ -f "$lb/$n.o" ]; then
    [ -n "${api_err[$n]:-}" ] && { echo "FAIL libc-test: $n is listed as api-error, and compiles"; fail=1; }
    [ $n = api/main ] || api+=("$lb/$n.o")
  elif [ -z "${api_err[$n]:-}" ]; then
    echo "FAIL libc-test: GCC does not compile $n.c:"; grep -m5 'error:' "$lb/$n.cc.err" | sed 's/^/  /'; fail=1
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
printf '%s\n' "${tests[@]}" api/main | xargs -P "$JOBS" -I{} bash -c 'lt_run "$1"' _ {} | sort > "$lb/results"
mapfile -t maybe < <(awk '!/^#/ && $2 == "fails-in-both" { print $1 }' "$LTEXCL")
declare -A may_fail
for n in "${maybe[@]}"; do may_fail[$n]=1; done
np=0; nf=0; nb=0
while read -r n a b; do
  if [ "$a" = PASS ] && [ "$b" = PASS ]; then np=$((np + 1))
  elif [ "${a%%[*}" = FAIL ] && [ "${b%%[*}" = FAIL ]; then
    nb=$((nb + 1))
    [ -n "${may_fail[$n]:-}" ] ||
      { echo "FAIL libc-test $n: fails in both builds ($a, $b) and is not listed in $(basename "$LTEXCL")"; fail=1; }
  else
    nf=$((nf + 1)); echo "FAIL libc-test $n: the --emit=c build gives $a, the reference $b"
    sed 's/^/  emit: /' "$lb/emit/$n.out" | head -5; sed 's/^/  ref:  /' "$lb/ref/$n.out" | head -5; fail=1
  fi
done < "$lb/results"
nt=$(wc -l < "$lb/results")
echo "libc-test: $nt tests; both builds pass $np, both fail $nb, they differ on $nf ($((SECONDS - t1)) s)"
for n in "${maybe[@]}"; do
  grep -q "^$n PASS PASS$" "$lb/results" && echo "note: libc-test $n is listed as failing in both builds, and passes in both here"
done
[ $fail = 0 ] && echo "ok musl and libc-test: the results agree test by test ($((SECONDS - t0)) s)"
exit $fail
