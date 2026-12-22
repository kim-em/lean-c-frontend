#!/usr/bin/env bash
# Regenerate LeanCFrontend/Elab/BuiltinRivals.lean: the library functions
# that GCC declares implicitly (its built-in functions, such as `abs` and
# `strlen`) with an attribute that conflicts with GNU `noreturn`, so that
# GCC ignores `__attribute__((noreturn))` on a declaration of them (#379).
#
# Found by black-box tests of the compiler, in each dialect:
#  - the candidates are the names NAME for which the compiler knows
#    `__builtin_NAME` (the identifiers of that form among the strings of its
#    `cc1`);
#  - `__attribute__((noreturn)) __typeof__(__builtin_NAME) NAME;` declares
#    NAME with the built-in's own type; the compiler warns "ignoring attribute
#    'noreturn' in declaration of a built-in function 'NAME' because it
#    conflicts with attribute 'ATTR'" exactly for the names wanted, and
#    names ATTR;
#  - so does `__attribute__((noreturn)) __typeof__(__builtin_NAME)
#    __builtin_NAME;` for the built-ins' own spellings, which are built-in
#    functions in every dialect (a third pass, as for `abs`);
#  - after such a declaration, `__builtin_has_attribute(NAME, noreturn)`
#    tells the names whose built-in is `noreturn` itself, which the
#    warning leaves `noreturn` (`__builtin_unreachable`);
#  - `struct Zz *NAME(struct Zz);` (a type no built-in has) makes it warn
#    "conflicting types for built-in function 'NAME'; expected 'TYPE'",
#    which gives the built-in's type as GCC spells it.
# The script checks that the ISO dialects' sets grow from C99 to C23, that
# each is part of the GNU dialects' set, which is the same in all of them,
# and that a name has the same attribute and type wherever it is a
# built-in.
#
# usage: scripts/probe-builtin-rivals.sh [CC]   (default gcc14-gcc, the
# reference compiler); writes the Lean file.
set -euo pipefail
export LC_ALL=C
CC="${1:-gcc14-gcc}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/LeanCFrontend/Elab/BuiltinRivals.lean"
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT
CC1="$("$CC" -print-prog-name=cc1)"
strings "$CC1" | grep -oE '^__builtin_[a-z_][a-z0-9_]*$' | sed 's/^__builtin_//' | sort -u > "$W/cands"
awk '{print "__attribute__((noreturn)) __typeof__(__builtin_" $1 ") " $1 ";"}' "$W/cands" > "$W/nr.c"
awk '{print "__attribute__((noreturn)) __typeof__(__builtin_" $1 ") __builtin_" $1 ";"}' "$W/cands" > "$W/nrb.c"
awk '{print "struct Zz *" $1 "(struct Zz);"; print "struct Zz *__builtin_" $1 "(struct Zz);"}' "$W/cands" > "$W/ty.c"
# NAME ATTR, for dialect $1.
# (The compiler fails, on the candidates that are not functions.)
rivals() {
  { LC_ALL=C "$CC" -std="$1" -fsyntax-only "$W/${2:-nr}.c" 2>&1 || true; } \
    | sed -nE "s/.*ignoring attribute 'noreturn' in declaration of a built-in function '([a-z0-9_]+)' because it conflicts with attribute '([a-z_]+)'.*/\1 \2/p" \
    | sort -u
}
# NAME|TYPE, for dialect $1.
types() {
  { LC_ALL=C "$CC" -std="$1" -fsyntax-only "$W/ty.c" 2>&1 || true; } \
    | sed -nE "s/.*conflicting types for built-in function '([a-z0-9_]+)'; expected '([^']*)'.*/\1|\2/p" \
    | sed 's/,  */, /g' | sort -u | sort -t'|' -k1,1
}
for d in c99 c11 c17 c2x gnu99 gnu11 gnu17 gnu2x; do
  rivals $d > "$W/r-$d"
  rivals $d nrb > "$W/rb-$d"
  types $d > "$W/t-$d"
done
for d in c11 c17 c2x gnu99 gnu11 gnu17 gnu2x; do
  cmp -s "$W/rb-c99" "$W/rb-$d" || { echo "the __builtin_ spellings differ in $d" >&2; exit 1; }
done
join -t'|' <(cut -d' ' -f1 "$W/rb-c99") "$W/t-gnu17" > "$W/rbt"
[ "$(wc -l < "$W/rbt")" = "$(wc -l < "$W/rb-c99")" ] || { echo "a __builtin_ type is missing" >&2; exit 1; }
for d in gnu99 gnu11 gnu2x; do
  cmp -s "$W/r-gnu17" "$W/r-$d" || { echo "the GNU dialects differ ($d)" >&2; exit 1; }
done
sub() { [ -z "$(comm -23 <(sort "$1") <(sort "$2"))" ] || { echo "$1 is not part of $2" >&2; exit 1; }; }
sub "$W/r-c99" "$W/r-c11"; sub "$W/r-c11" "$W/r-c17"; sub "$W/r-c17" "$W/r-c2x"; sub "$W/r-c2x" "$W/r-gnu17"
for d in c99 c11 c17 c2x gnu99 gnu11 gnu17 gnu2x; do
  # Each name of the table has one type, the same in every dialect.
  join -t'|' <(cut -d' ' -f1 "$W/r-$d") "$W/t-$d" > "$W/rt-$d"
  [ "$(wc -l < "$W/rt-$d")" = "$(wc -l < "$W/r-$d")" ] || { echo "a type is missing ($d)" >&2; exit 1; }
done
for d in c99 c11 c17 c2x gnu99 gnu11 gnu2x; do sub "$W/rt-$d" "$W/rt-gnu17"; done
# The names of the table whose built-in is `noreturn` itself, in GNU17.
cut -d' ' -f1 "$W/r-gnu17" "$W/rb-c99" > "$W/names"
awk '{ b = ($1 ~ /^__builtin_/) ? $1 : "__builtin_" $1
       print "__attribute__((noreturn)) __typeof__(" b ") " $1 "; _Static_assert(!__builtin_has_attribute(" $1 ", noreturn), \"NORETURN " $1 "\");" }' \
  "$W/names" > "$W/has.c"
{ LC_ALL=C "$CC" -std=gnu17 -fsyntax-only "$W/has.c" 2>&1 || true; } \
  | sed -nE 's/.*error: static assertion failed: "NORETURN ([a-z0-9_]+)".*/\1/p' | sort -u > "$W/nr"
{
  cat <<EOF
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Dialect

/-!
# GCC's built-in functions that conflict with \`noreturn\`

Generated by \`scripts/probe-builtin-rivals.sh\` from $("$CC" --version | head -1 | sed 's/\`//g');
do not edit. The library functions that GCC declares implicitly with an
attribute that conflicts with GNU \`noreturn\` (\`pure\`, \`const\`,
\`malloc\`, \`alloc_size\` or \`warn_unused_result\`), so that GCC ignores
\`__attribute__((noreturn))\` on a declaration of them (docs/AST.md,
*Attributes*; #379).
-/

namespace LeanCFrontend.Elab

/-- \`(name, attribute, type, iso)\`: the built-in function \`name\` (a
library function's name, or a built-in's own \`__builtin_\` spelling), the
attribute it has, its type as GCC spells it, and the first ISO dialect in
which it is a built-in (\`none\`: in the GNU dialects only; it is one in
every GNU dialect). -/
def builtinRivalTable : Array (String × String × String × Option Standard) := #[
EOF
  first=1
  while read -r name attr; do
    iso=none
    for d in c99 c11 c17 c2x; do
      if grep -qx "$name $attr" "$W/r-$d"; then
        case $d in c99) iso="some .c99" ;; c11) iso="some .c11" ;; c17) iso="some .c17" ;; c2x) iso="some .c23" ;; esac
        break
      fi
    done
    ty=$(grep "^$name|" "$W/t-gnu17" | cut -d'|' -f2)
    [ $first = 1 ] || printf ',\n'
    first=0
    printf '  ("%s", "%s", "%s", %s)' "$name" "$attr" "$ty" "$iso"
  done < "$W/r-gnu17"
  while read -r name attr; do
    ty=$(grep "^$name|" "$W/t-gnu17" | cut -d'|' -f2)
    printf ',\n  ("%s", "%s", "%s", some .c99)' "$name" "$attr" "$ty"
  done < "$W/rb-c99"
  printf ']\n\n'
  cat <<EOF
/-- The names of \`builtinRivalTable\` whose built-in function is
\`noreturn\` itself, so that it stays \`noreturn\` when GCC ignores
\`__attribute__((noreturn))\` on a declaration of it. -/
def builtinNoreturnNames : Array String := #[$(sed 's/.*/"&"/' "$W/nr" | paste -sd, | sed 's/,/, /g')]

end LeanCFrontend.Elab
EOF
} > "$OUT"
echo "wrote $OUT: $(wc -l < "$W/r-gnu17") library functions, $(wc -l < "$W/rb-c99") __builtin_ spellings"
