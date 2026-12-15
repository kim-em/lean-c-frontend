#!/usr/bin/env bash
# The fixed adversarial set (PLAN.md, Testing 7). Each input runs through the
# whole pipeline (external preprocessor, lexer, parser) with a time limit.
# Requirements: no crash (exit 0 or 1), the expected outcome (exit 0, or
# exit 1 with the expected diagnostic), and a valid `file:line:col` location
# on every diagnostic. Inputs that parse are then elaborated too, under the
# same requirements, and must elaborate.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
LIMIT="${ROBUSTNESS_TIME_LIMIT:-60}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0

rep() { python3 -c "import sys; sys.stdout.write(sys.argv[1] * int(sys.argv[2]))" "$1" "$2"; }

# check <name> <file> <expected: ok|ID> [time limit in seconds]
check() {
  local name=$1 file=$2 expect=$3 limit=${4:-$LIMIT}
  local t0=$(date +%s)
  timeout "$limit" "$BIN" --emit=parse-roundtrip "$file" > "$WORK/out" 2> "$WORK/err"
  local code=$? t1=$(date +%s)
  local ok=1
  if [ $code -ne 0 ] && [ $code -ne 1 ]; then
    echo "FAIL $name: exit $code (crash or timeout after $((t1-t0))s)"; ok=0
  elif [ "$expect" = ok ] && [ $code -ne 0 ]; then
    echo "FAIL $name: expected success"; head -3 "$WORK/err"; ok=0
  elif [ "$expect" != ok ] && { [ $code -ne 1 ] || ! grep -qF "[$expect]" "$WORK/err"; }; then
    echo "FAIL $name: expected [$expect] and exit 1, got exit $code"; head -3 "$WORK/err"; ok=0
  fi
  if grep -vqE '^[^:]+:[1-9][0-9]*:[1-9][0-9]*: (error|warning|note): ' "$WORK/err"; then
    echo "FAIL $name: diagnostic without a valid location:"; grep -vE '^[^:]+:[1-9][0-9]*:[1-9][0-9]*: ' "$WORK/err" | head -3; ok=0
  fi
  if [ $ok = 1 ] && [ "$expect" = ok ]; then
    local t2=$(date +%s)
    timeout "$LIMIT" "$BIN" -w --emit=summary "$file" > "$WORK/out" 2> "$WORK/err"
    code=$?
    local t3=$(date +%s)
    if [ $code -ne 0 ]; then
      echo "FAIL $name: elaboration exit $code after $((t3-t2))s"; head -3 "$WORK/err"; ok=0
    fi
    t1=$((t1 + t3 - t2))
  fi
  if [ $ok = 1 ]; then pass=$((pass+1)); echo "ok $name ($((t1-t0))s)"; else fail=1; fi
}

# Expressions nested 10,000 deep.
{ printf 'int x = '; rep '(' 10000; printf '1'; rep ')' 10000; printf ';\n'; } > "$WORK/parens.c"
check "parens-10000" "$WORK/parens.c" parse.too-deeply-nested
{ printf 'int x = '; rep '-' 10000; printf '1;\n'; } > "$WORK/unary.c"
check "unary-10000" "$WORK/unary.c" parse.too-deeply-nested
{ printf 'int a; int x = '; rep 'a = ' 10000; printf '1;\n'; } > "$WORK/assign.c"
check "assign-chain-10000" "$WORK/assign.c" parse.too-deeply-nested
{ printf 'int a; int x = a'; rep ' + a' 100000; printf ';\n'; } > "$WORK/sum.c"
check "binary-chain-100000" "$WORK/sum.c" parse.too-deeply-nested
# Nesting within the limit still works.
{ printf 'int x = '; rep '(' 200; printf '1'; rep ')' 200; printf ';\n'; } > "$WORK/parens200.c"
check "parens-200" "$WORK/parens200.c" ok
# Every recursion on depth the input controls is bounded: 1,100 levels
# (just past the limit) of each recursive construct.
D=1100
{ printf 'int f(int); int x = '; rep 'f(' $D; printf '1'; rep ')' $D; printf ';\n'; } > "$WORK/calls.c"
check "nested-calls-$D" "$WORK/calls.c" parse.too-deeply-nested
{ printf 'int a[1]; int x = '; rep 'a[' $D; printf '0'; rep ']' $D; printf ';\n'; } > "$WORK/subscripts.c"
check "nested-subscripts-$D" "$WORK/subscripts.c" parse.too-deeply-nested
{ printf 'int x = '; rep '_Generic(' $D; printf '1'; rep ', default: 1)' $D; printf ';\n'; } > "$WORK/generic.c"
check "nested-generic-$D" "$WORK/generic.c" parse.too-deeply-nested
{ rep '__typeof__(' $D; printf 'int'; rep ')' $D; printf ' x;\n'; } > "$WORK/typeof.c"
check "nested-typeof-$D" "$WORK/typeof.c" parse.too-deeply-nested
{ printf 'int x; '; rep '__typeof__(' $D; printf 'x'; rep ')' $D; printf ' y;\n'; } > "$WORK/typeof-expr.c"
check "nested-typeof-expr-$D" "$WORK/typeof-expr.c" parse.too-deeply-nested
{ rep '_Atomic(' $D; printf 'int'; rep ')' $D; printf ' x;\n'; } > "$WORK/atomic.c"
check "nested-atomic-$D" "$WORK/atomic.c" parse.too-deeply-nested
{ rep 'struct { ' $D; printf 'int a;'; rep ' } m;' $D; printf '\n'; } > "$WORK/structs.c"
check "nested-structs-$D" "$WORK/structs.c" parse.too-deeply-nested
{ printf 'int x = '; rep '{' $D; printf '1'; rep '}' $D; printf ';\n'; } > "$WORK/braces.c"
check "nested-initializer-braces-$D" "$WORK/braces.c" parse.too-deeply-nested
{ printf 'int x = '; rep '(int){' $D; printf '1'; rep '}' $D; printf ';\n'; } > "$WORK/compound-literals.c"
check "nested-compound-literals-$D" "$WORK/compound-literals.c" parse.too-deeply-nested
{ printf 'int a[1] = {'; rep '[sizeof(int[1]){' $D; printf '0'; rep '}] = 0' $D; printf '};\n'; } > "$WORK/designators.c"
check "nested-designators-$D" "$WORK/designators.c" parse.too-deeply-nested
# Operator chains nested in parentheses: the tree's whole depth is bounded.
{ printf 'int a; int x = '; rep '(' 3; printf 'a'; for i in 1 2 3; do rep ' + a' 600; printf ')'; done; printf ';\n'; } > "$WORK/chains.c"
check "nested-binary-chains" "$WORK/chains.c" parse.too-deeply-nested
{ printf 'int x = sizeof('; rep '(int(*)' $D; printf ')0);\n'; } > "$WORK/casts.c"
check "nested-casts-$D" "$WORK/casts.c" parse.too-deeply-nested
{ printf 'int x = '; rep '({' $D; printf '1;'; rep '});' $((D-1)); printf '});\n'; } > "$WORK/stmt-exprs.c"
check "nested-statement-expressions-$D" "$WORK/stmt-exprs.c" parse.too-deeply-nested
{ printf 'int x __attribute__((aligned('; rep 'sizeof(int __attribute__((aligned(' $D; printf '1'; rep '))))' $D; printf ')));\n'; } > "$WORK/attrs.c"
check "nested-attribute-arguments-$D" "$WORK/attrs.c" parse.too-deeply-nested
{ printf 'void f(void) { '; rep 'if (1) ' $D; printf ';}\n'; } > "$WORK/ifs.c"
check "nested-statements-$D" "$WORK/ifs.c" parse.too-deeply-nested
{ printf 'void f(void) { '; rep 'L: ' $D; printf ';}\n'; } > "$WORK/labels.c"
check "nested-labels-$D" "$WORK/labels.c" parse.too-deeply-nested
{ printf 'void f('; rep 'void (*)(' $D; printf 'void'; rep ')' $D; printf ');\n'; } > "$WORK/params.c"
check "nested-parameter-declarators-$D" "$WORK/params.c" parse.too-deeply-nested
# Long flat repetitions are iterated, not recursed.
{ rep '__extension__ ' 100000; printf 'int x;\n'; } > "$WORK/extension.c"
check "extension-100000" "$WORK/extension.c" ok
# A 1 MB string literal.
{ printf 'const char *s = "'; rep 'abcdefgh' 131072; printf '";\n'; } > "$WORK/string.c"
check "string-1MB" "$WORK/string.c" ok
# A 100,000-case switch.
{ printf 'int f(int x) {\n  switch (x) {\n'
  python3 -c "
for i in range(100000): print('  case %d: return %d;' % (i, i % 7))"
  printf '  default: return -1;\n  }\n}\n'; } > "$WORK/switch.c"
check "switch-100000" "$WORK/switch.c" ok
# 10,000 nested blocks.
{ printf 'void f(void) '; rep '{ ' 10000; rep '} ' 10000; printf '\n'; } > "$WORK/blocks.c"
check "blocks-10000" "$WORK/blocks.c" parse.too-deeply-nested
# A long else-if chain.
{ printf 'int f(int x) { '; python3 -c "
print(' else '.join('if (x == %d) return %d;' % (i, i) for i in range(5000)))"; printf ' return 0; }\n'; } > "$WORK/elseif.c"
check "else-if-5000" "$WORK/elseif.c" parse.too-deeply-nested
# Declarators nested 10,000 deep.
{ printf 'int '; rep '(' 10000; printf 'x'; rep ')' 10000; printf ';\n'; } > "$WORK/declarator.c"
check "declarator-10000" "$WORK/declarator.c" parse.too-deeply-nested
{ printf 'int '; rep '*' 10000; printf 'p;\n'; } > "$WORK/pointers.c"
check "pointers-10000" "$WORK/pointers.c" ok
# Very long macro expansions: 10^5 terms, flat and as one expression.
{ printf '#define A1 1,1,1,1,1,1,1,1,1,1\n'
  for i in 2 3 4 5; do printf '#define A%d A%d,A%d,A%d,A%d,A%d,A%d,A%d,A%d,A%d,A%d\n' $i $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)); done
  printf 'int big[] = { A5 };\n'; } > "$WORK/macro-flat.c"
check "macro-100000-flat" "$WORK/macro-flat.c" ok
{ printf '#define B1 x+x+x+x+x+x+x+x+x+x\n'
  for i in 2 3 4 5; do printf '#define B%d B%d+B%d+B%d+B%d+B%d+B%d+B%d+B%d+B%d+B%d\n' $i $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)) $((i-1)); done
  printf 'int x; int y = B5;\n'; } > "$WORK/macro-expr.c"
check "macro-100000-expr" "$WORK/macro-expr.c" parse.too-deeply-nested
# Deep typedef shadowing: 400 nested scopes alternating a typedef and an
# object named T, then 10,000 sequential shadowings.
{ printf 'typedef int T;\nint f(void) {\n'
  for i in $(seq 1 200); do printf '{ T a%d; int T = %d; { typedef long T; T b%d = 1; \n' $i $i $i 2>/dev/null; done
  for i in $(seq 1 200); do printf '} }\n'; done
  printf 'return 0; }\n'
  for i in $(seq 1 10000); do printf 'void g%d(void) { int T = %d; { typedef char T; T c = 0; (void)c; } }\n' $i $i; done
  printf 'T last;\n'; } > "$WORK/typedefs.c"
check "typedef-shadowing" "$WORK/typedefs.c" ok
# 100,000 recoveries in one function: each rolls back only its own bindings
# (in linear time overall, well within the limit).
{ printf 'void f(void) {\n'; python3 -c "
for i in range(100000): print('int a%d; int b%d = ;' % (i, i))"; printf '}\n'; } > "$WORK/recoveries.c"
check "recoveries-100000" "$WORK/recoveries.c" parse.expected-expression 15
# Elaboration in time linear in the input: the same checks through the
# elaborator (--emit=layout), with a time limit far above the linear cost
# and far below the superlinear one.
check_elab() {  # check_elab <name> <file> <time limit in seconds>
  local t0=$(date +%s)
  timeout "$3" "$BIN" --emit=layout "$2" > "$WORK/out" 2> "$WORK/err"
  local code=$? t1=$(date +%s)
  if [ $code -ne 0 ]; then
    echo "FAIL $1: exit $code (an error, or a timeout after $((t1-t0))s)"; head -3 "$WORK/err"; fail=1
  else pass=$((pass+1)); echo "ok $1 ($((t1-t0))s)"; fi
}
# Unions sharing their member types, 40 levels deep (each level holds two
# members of the one below): checking whether a type contains a flexible
# array member once per use rather than once per type is exponential.
{ printf 'union U0 { int x; };\n'
  for i in $(seq 1 40); do printf 'union U%d { union U%d a, b; };\n' $i $((i-1)); done
  printf 'struct S { int n; union U40 u; struct S2 { union U40 v; int flex[]; } *p; };\n'; } > "$WORK/shared-unions.c"
check_elab "shared-unions-40" "$WORK/shared-unions.c" 10
# 128,000 one-bit fields in one run: computing each storage unit by
# rescanning the members is quadratic (about a minute here).
{ printf 'struct B {'; python3 -c "
import sys
sys.stdout.write(' '.join('unsigned f%d : 1;' % i for i in range(128000)))"; printf '};\n'; } > "$WORK/bitfields.c"
check_elab "bitfields-128000" "$WORK/bitfields.c" 15
# A chain of 32,000 typedefs, each a pointer to the one before, named so
# that the deepest sorts first (the checker walks the typedefs in name
# order, so it meets the whole chain with nothing decided yet), elaborated
# and checked (--emit=summary) with a 1 MB stack for Lean's threads:
# deciding the types of the chain must not take a native stack frame per
# level (the review of PR #93).
python3 -c "
n = 32000
print('typedef int *Z%06d;' % (n - 1))
for i in range(n - 2, -1, -1): print('typedef Z%06d *Z%06d;' % (i + 1, i))
print('Z000000 g;')" > "$WORK/typedef-chain-stack.c"
t0=$(date +%s)
LEAN_STACK_SIZE_KB=1024 timeout 30 "$BIN" --emit=summary "$WORK/typedef-chain-stack.c" > "$WORK/out" 2> "$WORK/err"
code=$? t1=$(date +%s)
if [ $code -ne 0 ]; then
  echo "FAIL typedef-chain-stack-32000: exit $code (a crash, an error, or a timeout after $((t1-t0))s)"
  head -3 "$WORK/err"; fail=1
else pass=$((pass+1)); echo "ok typedef-chain-stack-32000 ($((t1-t0))s)"; fi
echo "$pass adversarial inputs passed"
exit $fail
