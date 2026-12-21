#!/usr/bin/env bash
# Elaborator tests.
#  ok/*.c    elaborate without diagnostics, with the summary (--emit=summary)
#            in ok/*.summary, pass the JSON round trip (--emit=json-roundtrip),
#            and GCC accepts them with -pedantic-errors in the same dialect
#            (with `gcc-since: N` on their first line, only GCC N and later
#            do, so an older GCC is not compared).
#  fail/*.c  fail (exit 1) with the diagnostic named on their first line,
#            `/* expect: ID [-std=STD] [-fpermissive] [gcc=FLAG] [gcc13]
#            [at LINE:COL] [count N] [gcc-c] [ub] */`: at LINE:COL, the diagnostic must be
#            reported there; with count N, exactly N errors are reported (so
#            recovery adds none of its own); -fpermissive (a word of its
#            own, not gcc=-fpermissive, which is GCC's) is passed to
#            lean-cfront. Unless the ID is `unsupported.*`, GCC must also
#            reject the program with -pedantic-errors (and FLAG, for a GCC
#            warning that the frontend treats as an error, such as
#            -Werror=invalid-memory-model), so each one is a genuine
#            constraint violation or invalid use (with gcc-c, when compiling
#            it, for errors GCC reports only then; with gcc13, only GCC 13 and
#            later reject it, so an older GCC is not compared; with ub, the
#            program breaks a requirement outside a Constraints section,
#            whose behaviour is undefined, which the frontend diagnoses
#            and GCC need not, so GCC is not compared).
#  warn/*.c  elaborate (exit 0) without errors but with the warning named on
#            their first line, `/* expect: ID [-std=STD] [-fpermissive] [gcc-c] */`;
#            GCC must accept the program (-pedantic -Wall -Wextra, and
#            -fpermissive with it) and give the same warning, a warning that
#            matches the extended regular expression on their second line,
#            `/* gcc: REGEX */` (not compared for C23 with GCC before 13;
#            with gcc-c, when compiling it, for warnings GCC gives only then).
#  Every C file of the corpus (tests/**/*.c but tests/realcode), with
#            the flags its suite gives it (the dialect its first line names,
#            `-std=` or `/* dialects: STD ... */`; -fpermissive if that
#            line has it, or in tests/permissive; -mlong-double-64 in
#            tests/ldbl64; --elementwise-builtins in tests/elementwise;
#            aarch64-linux, with the cross compiler $AARCH64_CC, default
#            aarch64-linux-gnu-gcc, in tests/aarch64, tests/asm/aarch64-linux
#            and tests/ldbl128, which are skipped, and counted, without
#            one): --emit=locals-check reports no internal.locals (each
#            typed function body declares every automatic object typing
#            made, so lowering lists them all: TypedSource.checkDecls). A
#            file that is rejected (exit 1) is counted apart, and must be
#            in a fail/ directory: every other is checked. Excluded, with
#            the reason for each: tests/parse/ok/c23.c (not a valid
#            translation unit, as tests/layout/run.sh says),
#            tests/elementwise/progs/lean_h.c (needs Lean's headers),
#            tests/embed/fixture (needs its include paths) and
#            tests/aarch64/guest_preload.c (not frontend input: the
#            LD_PRELOAD library that the cross compiler builds for the
#            programs tests/aarch64/runguest.py runs, which needs
#            `__attribute__((constructor))`, which the frontend does not
#            support, docs/AST.md).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
DIR="$ROOT/tests/elab"
fail=0; pass=0
gccstd() { case $1 in c23) echo c2x ;; gnu23) echo gnu2x ;; *) echo "$1" ;; esac; }
# GCC before 13 lacks much of C23 (constexpr, nullptr, fixed enum types), so
# with it the GCC side of the C23 tests is skipped. CI runs GCC 15.
gccmajor=$("$GCC" -dumpversion | cut -d. -f1)
skipped=0
oldc23() { case $1 in c23|gnu23) [ "$gccmajor" -lt 13 ] ;; *) false ;; esac; }
# The standard attributes (`[[name]]`, `[[prefix::name]]`) that FILE uses
# but GCC, in dialect STD, does not support (`__has_c_attribute` is 0): GCC
# ignores those with a warning, which -pedantic-errors makes an error (GCC 13
# and 14 ignore [[unsequenced]] and [[reproducible]]). For such a file only
# the comparison with GCC is skipped; the frontend's results are still
# checked.
gccsk=0
missing_attrs() {
  local a missing=""
  # In the preprocessed text, so not in comments; arguments are dropped.
  for a in $("$GCC" -std="$(gccstd "$2")" -E -P "$1" 2>/dev/null | grep -o '\[\[[^]]*\]\]' \
             | sed 's/^\[\[//; s/\]\]$//; s/([^)]*)//g' | tr ',' '\n' | tr -d ' ' \
             | grep -E '^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)?$' | sort -u); do
    if ! printf '#if !__has_c_attribute(%s)\n#error\n#endif\n' "$a" \
         | "$GCC" -std="$(gccstd "$2")" -fsyntax-only -x c - 2>/dev/null; then
      missing="$missing $a"
    fi
  done
  echo "$missing"
}
for f in "$DIR"/ok/*.c; do
  [ -e "$f" ] || continue
  std=$(head -1 "$f" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  # The frontend preprocesses with GCC too, so an old GCC skips the test.
  if oldc23 "$std"; then skipped=$((skipped+1)); continue; fi
  if ! out=$("$BIN" -std="$std" --emit=summary "$f" 2>&1 >/dev/null) || [ -n "$out" ]; then
    echo "FAIL $(basename "$f") [-std=$std]:"; echo "$out" | head -10; fail=1; continue
  fi
  # The summary (without its first line, which names the file) must match
  # the expected one.
  if ! diff -u "${f%.c}.summary" <("$BIN" -std="$std" --emit=summary "$f" | tail -n +2) > "$DIR/.diff"; then
    echo "FAIL $(basename "$f"): summary differs from $(basename "${f%.c}").summary:"; head -30 "$DIR/.diff"; fail=1; continue
  fi
  if ! out=$("$BIN" -std="$std" --emit=json-roundtrip "$f" 2>&1); then
    echo "FAIL $(basename "$f"): JSON round trip:"; echo "$out" | head -5; fail=1; continue
  fi
  lacks=$(missing_attrs "$f" "$std")
  since=$(head -1 "$f" | sed -n 's|.*gcc-since: \([0-9]*\).*|\1|p')
  if [ -n "$lacks" ]; then
    echo "note $(basename "$f"): GCC $gccmajor lacks the attributes$lacks; not compared with GCC"
    gccsk=$((gccsk+1))
  elif [ -n "$since" ] && [ "$gccmajor" -lt "$since" ]; then
    echo "note $(basename "$f"): GCC $gccmajor rejects it (GCC $since and later accept it); not compared with GCC"
    gccsk=$((gccsk+1))
  elif ! "$GCC" -std="$(gccstd "$std")" -pedantic-errors -fsyntax-only "$f" 2> "$DIR/.gccerr"; then
    echo "FAIL $(basename "$f"): GCC rejects it:"; head -5 "$DIR/.gccerr"; fail=1; continue
  fi
  pass=$((pass+1))
done
for f in "$DIR"/fail/*.c; do
  first=$(head -1 "$f")
  id=$(echo "$first" | sed -n 's|.*expect: \([a-z0-9.-]*\).*|\1|p')
  std=$(echo "$first" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  at=$(echo "$first" | sed -n 's|.* at \([0-9]*:[0-9]*\).*|\1|p')
  count=$(echo "$first" | sed -n 's|.* count \([0-9]*\).*|\1|p')
  gflag=$(echo "$first" | sed -n 's|.*gcc=\([^ ]*\).*|\1|p')
  gcc13=no; case $first in *" gcc13"*) [ "$gccmajor" -lt 13 ] && gcc13=yes ;; esac
  ub=no; case $first in *" ub "*) ub=yes ;; esac
  extra=(); case " $first " in *" -fpermissive "*) extra=(-fpermissive) ;; esac
  out=$("$BIN" -std="$std" "${extra[@]}" --emit=summary "$f" 2>&1); code=$?
  if [ $code -ne 1 ] || ! echo "$out" | grep -qF "[$id]"; then
    echo "FAIL $(basename "$f"): expected [$id] (exit 1), got exit $code:"; echo "$out" | head -5; fail=1; continue
  fi
  if [ -n "$at" ] && ! echo "$out" | grep -F "[$id]" | grep -qF ":$at: "; then
    echo "FAIL $(basename "$f"): expected [$id] at $at:"; echo "$out" | head -5; fail=1; continue
  fi
  if [ -n "$count" ] && [ "$(echo "$out" | grep -c ': error: ')" != "$count" ]; then
    echo "FAIL $(basename "$f"): expected $count errors:"; echo "$out" | head -5; fail=1; continue
  fi
  [ $ub = yes ] && id_kind=ub || id_kind=$id
  case $id_kind in
    unsupported.*|ub) ;;
    # GCC would reject the program for an attribute it lacks, not the
    # constraint violation.
    *) if [ $gcc13 = yes ]; then
         echo "note $(basename "$f"): GCC $gccmajor does not reject it (GCC 13 and later do); not compared with GCC"
         gccsk=$((gccsk+1))
       elif lacks=$(missing_attrs "$f" "$std"); [ -n "$lacks" ]; then
         echo "note $(basename "$f"): GCC $gccmajor lacks the attributes$lacks; not compared with GCC"
         gccsk=$((gccsk+1))
       elif "$GCC" -std="$(gccstd "$std")" -pedantic-errors $gflag -c -o /dev/null "$f" 2>/dev/null; then
         echo "FAIL $(basename "$f"): GCC accepts it, so [$id] is not a constraint violation"; fail=1; continue
       fi ;;
  esac
  pass=$((pass+1))
done
for f in "$DIR"/warn/*.c; do
  first=$(head -1 "$f")
  id=$(echo "$first" | sed -n 's|.*expect: \([a-z0-9.-]*\).*|\1|p')
  std=$(echo "$first" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  extra=(); case " $first " in *" -fpermissive "*) extra=(-fpermissive) ;; esac
  gmode=(-fsyntax-only); case $first in *gcc-c*) gmode=(-c -o /dev/null) ;; esac
  out=$("$BIN" -std="$std" "${extra[@]}" --emit=summary "$f" 2>&1 >/dev/null); code=$?
  if [ $code -ne 0 ] || ! echo "$out" | grep -F "[$id]" | grep -qF ': warning: ' \
     || echo "$out" | grep -qF ': error: '; then
    echo "FAIL $(basename "$f"): expected the warning [$id] (exit 0), got exit $code:"; echo "$out" | head -5; fail=1; continue
  fi
  if oldc23 "$std"; then
    gccsk=$((gccsk+1))
  # -fpermissive too: GCC 14 and later make some warnings errors without it.
  # LC_ALL=C: ASCII quotes in GCC's messages, which the patterns expect.
  elif ! LC_ALL=C "$GCC" -std="$(gccstd "$std")" "${extra[@]}" -pedantic -Wall -Wextra "${gmode[@]}" "$f" 2> "$DIR/.gccerr"; then
    echo "FAIL $(basename "$f"): GCC rejects it:"; head -5 "$DIR/.gccerr"; fail=1; continue
  elif ! gre=$(sed -n '2s|^/\* gcc: \(.*\) \*/$|\1|p' "$f") || [ -z "$gre" ]; then
    echo "FAIL $(basename "$f"): no /* gcc: REGEX */ on its second line"; fail=1; continue
  elif ! grep 'warning:' "$DIR/.gccerr" | grep -qE -- "$gre"; then
    echo "FAIL $(basename "$f"): GCC does not warn about it (no warning matches '$gre'):"
    grep 'warning:' "$DIR/.gccerr" | head -3; fail=1; continue
  fi
  pass=$((pass+1))
done
# The declarations of the automatic objects, over the corpus. Each file
# prints one line: `checked`, `rejected`, `skipped` or a failure.
AARCH64_CC="${AARCH64_CC:-aarch64-linux-gnu-gcc}"
cross=""; command -v "$AARCH64_CC" > /dev/null 2>&1 && cross=$AARCH64_CC
locals_check() {
  local f=$1 first std flags=() code out
  first=$(head -1 "$f")
  std=$(echo "$first" | grep -o -- '-std=[a-z0-9]*' | head -1)
  [ -z "$std" ] && std=$(sed -n 's|^/\* dialects: \([a-z0-9]*\).*\*/$|-std=\1|p' "$f" | head -1)
  case " $first " in *" -fpermissive "*) flags+=(-fpermissive) ;; esac
  case $f in */permissive/*) flags+=(-fpermissive) ;; esac
  case $f in */ldbl64/*) flags+=(-mlong-double-64) ;; esac
  case $f in */elementwise/*) flags+=(--elementwise-builtins) ;; esac
  case $f in */tests/aarch64/*|*/tests/asm/aarch64-linux/*|*/tests/ldbl128/*)
    if [ -z "$cross" ]; then echo skipped; return; fi
    flags+=(--target=aarch64-linux --cc="$cross") ;;
  esac
  out=$(cd "$(dirname "$f")" && timeout 120 "$BIN" ${std:+"$std"} "${flags[@]}" -w --emit=locals-check \
        "$(basename "$f")" 2>&1); code=$?
  if echo "$out" | grep -qF '[internal.locals]'; then
    echo "FAIL locals check ${f#"$ROOT"/}:"; echo "$out" | grep -F '[internal.locals]' | head -3
  elif [ $code = 0 ]; then echo checked
  elif [ $code = 1 ] && case $f in */fail/*) true ;; *) false ;; esac; then echo rejected
  elif [ $code = 1 ]; then
    echo "FAIL locals check ${f#"$ROOT"/}: rejected outside a fail/ directory:"; echo "$out" | grep -F 'error' | head -3
  else
    echo "FAIL locals check ${f#"$ROOT"/}: exit $code:"; echo "$out" | tail -3
  fi
}
export -f locals_check; export BIN ROOT cross
lout=$(find "$ROOT/tests" -name '*.c' -not -path '*/realcode/*' -not -path "$ROOT/tests/embed/fixture/*" \
         -not -path "$ROOT/tests/aarch64/guest_preload.c" -not -path "$ROOT/tests/parse/ok/c23.c" -not -path "$ROOT/tests/elementwise/progs/lean_h.c" | sort |
  xargs -P "${CFRONTEND_JOBS:-8}" -I{} bash -c 'locals_check "$1"' _ {})
lfail=$(echo "$lout" | grep -v '^checked$\|^rejected$\|^skipped$')
lcount() { echo "$lout" | grep -c "^$1\$"; }
if [ -n "$lfail" ]; then echo "$lfail"; fail=1; fi
echo "locals check: $(lcount checked) corpus files checked, $(lcount rejected) rejected (in fail/ directories)$( [ "$(lcount skipped)" -gt 0 ] && echo ", $(lcount skipped) for aarch64-linux skipped (no $AARCH64_CC)")"
rm -f "$DIR/.gccerr" "$DIR/.diff"
echo "$pass elaborator tests passed$( [ $skipped -gt 0 ] && echo " (GCC $gccmajor: $skipped C23 ok tests skipped)")$( [ $gccsk -gt 0 ] && echo " ($gccsk not compared with GCC $gccmajor)")"
exit $fail
