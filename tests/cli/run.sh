#!/usr/bin/env bash
# Command-line behaviour of lean-cfront. Must-fail cases assert diagnostic
# identifiers, not message text.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
cd "$WORK"
fail=0
pass=0

# expect <name> <expected-exit> <stderr-must-contain|-> <stdout-must-contain|-> -- args...
expect() {
  local name=$1 code=$2 err=$3 out=$4; shift 5
  "$BIN" "$@" > out.txt 2> err.txt
  local got=$?
  local ok=1
  [ "$got" = "$code" ] || ok=0
  if [ "$err" = "" ]; then [ -s err.txt ] && ok=0
  elif [ "$err" != "-" ]; then grep -qF -- "$err" err.txt || ok=0; fi
  if [ "$out" != "-" ]; then grep -qF -- "$out" out.txt || ok=0; fi
  if [ $ok = 1 ]; then pass=$((pass+1)); else
    fail=1; echo "FAIL $name (exit $got)"; sed 's/^/  stderr: /' err.txt; sed 's/^/  stdout: /' out.txt
  fi
}

: > empty.c
printf 'int x;\n' > decl.c
printf '#ifndef FOO\n#error FOO is not defined\n#endif\n' > needfoo.c
printf '#ifdef __GNUC__\n#error predefined macro survives -U\n#endif\n' > nognuc.c
printf '#ifndef FROM_PRE\n#error pre-include missing\n#endif\n' > pre.c
printf '#define FROM_PRE 1\n' > pre.h
mkdir inc && printf '#define FROM_INC 1\n' > inc/h.h
printf '#include "h.h"\n#ifndef FROM_INC\n#error\n#endif\n' > useinc.c
printf '\n\n  #warning careful\n' > warn.c
printf '#include "missing.h"\n' > missing.c
printf '#if __STDC_VERSION__ != 201112L\n#error\n#endif\n' > c11.c
printf '#if !defined __x86_64__ || !defined __LP64__ || __SIZEOF_LONG_DOUBLE__ != 16\n#error\n#endif\n' > target.c
printf '#if !defined __STRICT_ANSI__ || defined linux\n#error\n#endif\n' > strict.c
printf '#!/bin/sh\nexec cc -mx32 "$@"\n' > x32cc; chmod +x x32cc

expect help 0 "" "usage: lean-cfront" -- --help
expect version 0 "" "lean-cfront 0." -- --version
expect empty 0 "" "0 external declarations" -- empty.c
expect empty-json 0 "" '{"format":"cfrontend/ast","version":1,"capabilities":["sizeof-erased-vm","used-externals"],"target":"x86_64-linux",' -- --emit=json empty.c
expect empty-c 0 "" "empty translation unit" -- --emit=c empty.c
expect output-file 0 "" - -- -o result.txt empty.c
grep -q "0 external declarations" result.txt || { fail=1; echo "FAIL output-file content"; }
expect decl-summary 0 "" "object x: int, external linkage, tentative definition" -- decl.c
expect decl-c 0 "" "extern int x;" -- --emit=c decl.c
# The JSON encoding (PLAN.md, Outputs), and reading it back.
expect decl-json 0 "" '"globals":[{"name":"x","symbol":"x","type":3,"linkage":"external","status":"tentative"' -- --emit=json decl.c
expect decl-json-file 0 "" - -- --emit=json -o decl.json decl.c
expect decl-json-roundtrip 0 "" "json round trip ok: " -- --emit=json-roundtrip decl.c
expect decode-json 0 "" "decoded program decl.json: JSON round trip ok" -- --decode-json decl.json
expect decode-json-summary 0 "" "object x: int, external linkage, tentative definition" -- --decode-json decl.json
expect decode-json-emit 0 "" - -- --decode-json --emit=json -o decl2.json decl.json
cmp -s decl.json decl2.json && pass=$((pass+1)) || { fail=1; echo "FAIL decode-json-emit: not byte-identical"; }
cp decl.json self.json; ln -s self.json self-link.json; ln self.json self-hard.json
expect decode-json-same-output 1 "is the same as output file [cli.output-is-input]" - -- --decode-json -o self.json self.json
expect decode-json-same-output-symlink 1 "is the same as output file [cli.output-is-input]" - -- --decode-json -o self-link.json self.json
expect decode-json-same-output-hardlink 1 "is the same as output file [cli.output-is-input]" - -- --decode-json --emit=json -o self-hard.json self.json
cmp -s decl.json self.json && pass=$((pass+1)) || { fail=1; echo "FAIL decode-json-same-output: the input was overwritten"; }
"$BIN" --decode-json --emit=json -o decl3.json - < decl.json && cmp -s decl.json decl3.json \
  && pass=$((pass+1)) || { fail=1; echo "FAIL decode-json-stdin: - does not read standard input"; }
# A composite named only by a typedef's type must exist too.
printf 'typedef struct S { int a; } T;\n' > tdonly.c
"$BIN" --emit=json -o tdonly.json tdonly.c
sed 's/"kind":"composite","id":1,/"kind":"composite","id":99,/' tdonly.json > tdbad.json
expect decode-json-typedef-dangling 1 "composite index 99 is out of range [json.decode]" - -- --decode-json tdbad.json
expect decode-json-c 1 "[cli.conflict]" - -- --decode-json --emit=c decl.json
expect decode-json-none 1 "[cli.input-count]" - -- --decode-json
expect decode-json-missing 1 "[json.read]" - -- --decode-json nonexistent.json
expect decode-json-not-json 1 "[json.parse]" - -- --decode-json decl.c
sed 's/"version":1/"version":7/' decl.json > v7.json
expect decode-json-version 1 "unsupported format version 7; this decoder reads version 1 only [json.version]" - -- --decode-json v7.json
expect decode-json-version-json 1 '"id":"json.version"' - -- --diagnostics=json --decode-json v7.json
# A decoded program is checked (Check.checkWellTyped) unless --no-check.
printf 'int f(int a) { return a; }\n' > ret.c
"$BIN" --emit=json -o ret.json ret.c
sed 's/"kind":"conv","type":3/"kind":"conv","type":0/' ret.json > illtyped.json
expect decode-json-check 1 "[json.check]" - -- --decode-json illtyped.json
expect decode-json-check-json 1 '"id":"json.check"' - -- --diagnostics=json --decode-json illtyped.json
expect decode-json-no-check 0 "" "decoded program illtyped.json: JSON round trip ok" -- --no-check --decode-json illtyped.json
expect time-serialise-json 0 "phase serialise " - -- --time-phases --emit=json -o decl.json decl.c
printf 'struct S { char c; int i; };\n' > layout.c
expect layout-c 0 "" "_Static_assert(__builtin_offsetof(struct S, i) == 4" -- --emit=c layout.c
expect layout 0 "" "member struct S i offset 4" -- --emit=layout layout.c
printf '_Thread_local int t = 1;\n__thread long z;\n_Atomic int a = 2;\n' > tls.c
expect data-tls 0 "" "object t 4 tls-data" -- --emit=data tls.c
expect data-tls-zero 0 "" "object z 8 tls-zero" -- --emit=data tls.c
# An initialized object too large for its defined-bit mask (one byte per
# byte of the object) is refused, not built (#262: 2^62 bytes overflowed the
# runtime's allocation), each kind of initializer on its own, at the
# object's position; one without an initializer needs no mask. (The
# boundary, 2^24 bytes, is checked by tests/perf/run.sh.)
printf 'int x;\nchar d[1L << 62] = "abc";\n' > data-huge-str.c
expect data-huge-str 1 "data-huge-str.c:2:6: error:" - -- --emit=data data-huge-str.c
expect data-huge-str-id 1 "[unsupported.data-size]" - -- --emit=data data-huge-str.c
expect data-huge-str-range 1 '"range":{"start":{"file":"data-huge-str.c","line":2,"col":6}' - -- --diagnostics=json --emit=data data-huge-str.c
printf 'int e[1L << 60] = {};\n' > data-huge-empty.c
expect data-huge-empty 1 "[unsupported.data-size]" - -- --emit=data data-huge-empty.c
printf 'char d[1L << 62];\nchar s[4] = "ab";\n' > data-large.c
expect data-large 0 "" "object d 4611686018427387904 zero" -- --emit=data data-large.c
expect data-small-mask 0 "" "  defined ffffffff" -- --emit=data data-large.c
expect summary-tls 0 "" "object t: int, external linkage, definition, align 4, thread-local" -- tls.c
printf '_Atomic int a;\nint f(void) { return a++; }\n' > atomic.c
expect summary-atomic 0 "" "  atomic operations: fetch-add seq_cst" -- atomic.c
printf 'int x[sizeof(int) == 8 ? 1 : -1];\n' > bad.c
expect elab-error 1 "[decl.array-size-negative]" - -- bad.c

# Jumps past an initialisation are warnings (PLAN.md, Diagnostics), exactly
# for the forward jumps into the object's scope.
cp "$ROOT/tests/cli/jumps.c" jumps.c
cp "$ROOT/tests/cli/overflow.c" overflow.c
# The C17 defect resolutions apply in C11 too (docs/DIALECTS.md).
expect c17-defects-in-c11 0 "" "function g: int (void)" -- -std=c11 "$ROOT/tests/elab/ok/c17-defects.c"
expect c23-true-note 1 "note: 'true' is a keyword in C23" - -- -std=c17 "$ROOT/tests/elab/fail/c23-true-c17.c"
expect overflow-init 0 "overflow.c:3:20: warning: integer overflow in constant expression [const.overflow]" "int4 2147483648" -- --emit=summary overflow.c
expect overflow-shift 0 "overflow.c:4:12: warning: integer overflow" - -- overflow.c
expect overflow-case 0 "overflow.c:5:36: warning: integer overflow" - -- overflow.c
expect overflow-complex 0 "overflow.c:6:38: warning: integer overflow in constant expression" - -- overflow.c
expect jump-goto 0 "jumps.c:4:3: warning: jump to label 'L' skips the initialization of 'a' [stmt.jump-past-init]" - -- jumps.c
expect jump-block 0 "jumps.c:13:3: warning: jump to label 'M' skips the initialization of 'c'" - -- jumps.c
expect jump-switch 0 "jumps.c:9:3: warning: switch jumps into the scope of 'b'" - -- jumps.c
[ "$(grep -c 'stmt.jump-past-init' err.txt)" = 3 ] || { fail=1; echo "FAIL jump-count: expected exactly 3 warnings"; cat err.txt; }
# A goto that leaves variable length arrays is checked too, at its own
# position (lowering frees the arrays).
cp "$ROOT/tests/cli/jumps_vla.c" jumps_vla.c
expect jump-vla 0 "jumps_vla.c:4:32: warning: jump to label 'L' skips the initialization of 'x' [stmt.jump-past-init]" - -- jumps_vla.c
expect jump-vla-next 0 "jumps_vla.c:5:12: warning: jump to label 'M' skips the initialization of 'y'" - -- jumps_vla.c
# (After a goto in a statement expression, which the check does not read.)
expect jump-vla-stmt-expr 0 "jumps_vla.c:15:32: warning: jump to label 'L' skips the initialization of 'x'" - -- jumps_vla.c
[ "$(grep -c 'stmt.jump-past-init' err.txt)" = 4 ] || { fail=1; echo "FAIL jump-vla-count: expected exactly 4 warnings"; cat err.txt; }
# The end of `main` returns 0 only when its definition returns `int`
# (C11 5.1.2.2.3), whatever the other declarations say.
printf 'enum E { Neg = -1 };\nint main(void);\nenum E main(void) {}\n' > main_enum.c
printf 'int main(void) {}\n' > main_int.c
expect main-return-int 0 "" '"kind":"ret"' -- --emit=json main_int.c
expect main-return-enum 0 "" '"name":"main"' -- --emit=json main_enum.c
grep -qF '"kind":"ret"' out.txt && { fail=1; echo "FAIL main-return-enum: a return in the body of enum E main"; }
expect decl-parse 0 "" "int x;" -- --emit=parse decl.c
# Phase timing (PLAN.md, Testing 11), used by tests/perf.
for ph in lex parse elaborate serialise; do
  expect "time-$ph" 0 "phase $ph " "object x: int" -- --time-phases decl.c
done
expect time-sizes 0 "sizes: " - -- --time-phases decl.c
expect calibrate 0 "phase calibrate " "calibration 1000: " -- --calibrate=1000
expect calibrate-bad 1 "invalid calibration size in '--calibrate=x' [cli.bad-value]" - -- --calibrate=x
expect decl-roundtrip 0 "" "round trip ok: 1 external" -- --emit=parse-roundtrip decl.c
expect no-input 1 "expected exactly one input file [cli.input-count]" - --
expect two-inputs 1 "expected exactly one input file [cli.input-count]" - -- empty.c decl.c
expect unknown-option 1 "unknown option '--frobnicate' [cli.unknown-option]" - -- --frobnicate empty.c
expect bad-std 1 "unknown dialect 'c89' [cli.bad-value]" - -- -std=c89 empty.c
expect bad-target 1 "unknown target 'vax' [cli.bad-value]" - -- --target=vax empty.c
expect missing-arg 1 "needs an argument [cli.missing-argument]" - -- empty.c -o
expect need-define 1 "[cpp.error]" - -- needfoo.c
expect error-location 1 "needfoo.c:2:2: error:" - -- needfoo.c
expect define 0 "" - -- -DFOO needfoo.c
expect define-value 0 "" - -- -DFOO=3 needfoo.c
expect define-separate 0 "" - -- -D FOO needfoo.c
expect undef-order 1 "[cpp.error]" - -- -DFOO -UFOO needfoo.c
expect undef-predefined 0 "" - -- -U__GNUC__ nognuc.c
expect pre-include 0 "" - -- -include pre.h pre.c
expect include-dir 0 "" - -- -Iinc useinc.c
expect include-dir-separate 0 "" - -- -I inc useinc.c
expect include-missing 1 "[cpp.error]" - -- --cpp=external missing.c
expect warning 0 "warn.c:3:4: warning:" - -- warn.c
expect warning-suppressed 0 "" - -- -w warn.c
# -w suppresses a warning together with its notes (GCC follows the
# redefinition warning with a note), but keeps the notes of an error: the
# host's diagnostics, so with --cpp=external.
expect redefinition-warning 0 "[cpp.warning]" - -- --cpp=external -DFOO=1 -DFOO=2 empty.c
expect redefinition-suppressed 0 "" - -- --cpp=external -w -DFOO=1 -DFOO=2 empty.c
printf '#define F(a, b) a\nF(1)\n' > argc.c
expect error-note 1 "[cpp.note]" - -- --cpp=external argc.c
expect error-note-kept 1 "[cpp.note]" - -- --cpp=external -w argc.c
grep -qF "[cpp.error]" err.txt || { fail=1; echo "FAIL error-note-kept: no error"; }
expect bad-max-size 1 "invalid size 'lots' [cli.bad-value]" - -- --max-preprocessed-size=lots empty.c
expect max-size 1 "[cpp.output-limit]" - -- --cpp=external --max-preprocessed-size=10 empty.c
expect max-size-ok 0 "" - -- --cpp=external --max-preprocessed-size=100000 empty.c
expect max-size-internal 1 "[cpp.output-limit]" - -- --cpp=internal --max-preprocessed-size=10 decl.c
expect max-size-internal-ok 0 "" - -- --cpp=internal --max-preprocessed-size=100000 decl.c
# offsetof's subscripts are bounds-checked (#336) whichever preprocessor
# expands the macro (both give `__builtin_offsetof`); one past the end is
# within bounds.
printf '#include <stddef.h>\nstruct s { int a[2]; };\nunsigned long o = offsetof(struct s, a[%s]);\n' 7 > offsetof-past.c
printf '#include <stddef.h>\nstruct s { int a[2]; };\nunsigned long o = offsetof(struct s, a[%s]);\n' 2 > offsetof-end.c
for cpp in internal external; do
  expect offsetof-past-$cpp 1 "[expr.offsetof-bounds]" - -- --cpp=$cpp offsetof-past.c
  expect offsetof-end-$cpp 0 "" "unsigned long o = 8UL;" -- --cpp=$cpp --emit=c offsetof-end.c
done
# `#pragma STDC FENV_ACCESS` out of place, and `FENV_ROUND` other than to
# nearest or dynamic, are rejected with both preprocessors (both pass
# pragmas through, keeping their positions); the other STDC pragmas, and
# FENV_ACCESS where C allows it, are accepted (#49).
for cpp in internal external; do
  for t in "pragma-fenv-access-placement.c 4 gnu17 pragma.fenv-access-placement" \
      "pragma-fenv-access-statement.c 1 gnu17 pragma.fenv-access-placement" \
      "pragma-fenv-round.c 5 c23 unsupported.pragma" "pragma-fenv-round-c17.c 1 gnu17 unsupported.pragma"; do
    read -r pf pn ps pid <<< "$t"
    "$BIN" --cpp=$cpp -std=$ps "$ROOT/tests/elab/fail/$pf" > out.txt 2> err.txt; code=$?
    n=$(grep -c ": error: .*\[$pid\]" err.txt)
    if [ $code = 1 ] && [ "$n" = "$pn" ] && [ "$(grep -c ': error: ' err.txt)" = "$pn" ]; then pass=$((pass+1))
    else fail=1; echo "FAIL $pf [--cpp=$cpp]: exit $code, $n of $pn errors"; head -5 err.txt; fi
  done
  expect "pragma-stdc-$cpp" 0 "" - -- --cpp=$cpp -std=c23 "$ROOT/tests/elab/ok/pragma-stdc.c"
  expect "pragma-fenv-access-$cpp" 0 "" - -- --cpp=$cpp "$ROOT/tests/elab/ok/pragma-fenv-access.c"
done
# Bytes that are not UTF-8 (lean-c-frontend#264) are refused where they reach
# the preprocessed text, with both preprocessors and at the same line (the
# first such byte of each output line), in the main file and in a header;
# they are accepted in comments, skipped groups and tokens that do not reach
# the output. The external preprocessor's output is located by its line
# markers.
printf '#include "nu8.h"\nint x;\n\nconst char s[] = "\351\377"; int a\351;\n' > nu8.c
printf '/* \351 */\n\nint y = sizeof "x\377";\n' > nu8.h
# A #line file name is output text (in a line marker).
printf 'int a;\n#line 10 "x\351.c"\nint b;\n' > nu8-line.c
# A #warning with such a byte puts it on the host's standard error; the
# output is still checked.
printf '#warning w\351\nconst char *s = "\377";\n' > nu8-warn.c
# At most 100 errors, the last with a note.
for i in $(seq 150); do printf '"\351"\n'; done > nu8-many.c
# nu8 NAME CODE ERRORS PATTERN... -- ARGS: exit CODE, ERRORS errors, and for
# each PATTERN (an extended regular expression for `file:line:col`) an
# error there with the identifier unsupported.non-utf8, on the same line.
nu8() {
  local name=$1 code=$2 n=$3; shift 3
  local pats=()
  while [ "$1" != "--" ]; do pats+=("$1"); shift; done; shift
  "$BIN" "$@" > out.txt 2> err.txt; local got=$? ok=1
  [ "$got" = "$code" ] || ok=0
  [ "$(grep -c ': error: ' err.txt)" = "$n" ] || ok=0
  local p
  for p in "${pats[@]}"; do
    grep -qE "^$p: error: the byte 0x[0-9A-F]+ is not UTF-8: .*\[unsupported\.non-utf8\]\$" err.txt || ok=0
  done
  if [ $ok = 1 ]; then pass=$((pass+1)); else
    fail=1; echo "FAIL $name (exit $got)"; head -5 err.txt | sed 's/^/  stderr: /'; fi
}
for cpp in internal external; do
  nu8 "non-utf8-$cpp" 1 2 'nu8\.h:3:18' 'nu8\.c:4:19' -- --cpp=$cpp nu8.c
  "$BIN" --cpp=$cpp --diagnostics=json nu8.c > out.txt 2> err.txt
  if grep -F '"id":"unsupported.non-utf8","severity":"error"' err.txt \
     | grep -qF '"range":{"start":{"file":"nu8.h","line":3,"col":18},"end":{"file":"nu8.h","line":3,"col":18}}'
  then pass=$((pass+1)); else fail=1; echo "FAIL non-utf8-json-$cpp"; head -3 err.txt; fi
  nu8 "non-utf8-line-$cpp" 1 1 'nu8-line\.c:2:[0-9]+' -- --cpp=$cpp nu8-line.c
  nu8 "non-utf8-stderr-$cpp" 1 1 'nu8-warn\.c:2:18' -- --cpp=$cpp nu8-warn.c
  nu8 "non-utf8-limit-$cpp" 1 100 'nu8-many\.c:1:2' 'nu8-many\.c:100:2' -- --cpp=$cpp nu8-many.c
  grep -qF 'note: further lines with bytes that are not UTF-8 are not reported (at most 100)' err.txt \
    && pass=$((pass+1)) || { fail=1; echo "FAIL non-utf8-limit-note-$cpp"; }
  expect "non-utf8-comments-$cpp" 0 "" - -- --cpp=$cpp "$ROOT/tests/elab/ok/non-utf8-comments.c"
  expect "non-utf8-not-output-$cpp" 0 "" - -- --cpp=$cpp "$ROOT/tests/elab/ok/non-utf8-not-output.c"
  nu8 "non-utf8-in-header-$cpp" 1 1 '.*/non-utf8-header\.h:3:20' -- --cpp=$cpp \
    "$ROOT/tests/elab/fail/non-utf8-header.c"
done
# The escapes of a #line file name are decoded as GCC does, so both
# preprocessors give the same name in diagnostics and positions
# (lean-c-frontend#345): hexadecimal with any number of digits and octal.
# GCC writes a newline in the name as `\n` in its line markers, and prints
# the name over two lines in its diagnostics, which keep their location.
printf '#line 5 "d\\x41\\x0042\\103.c"\n#warning w\nint e = 1/0;\n' > le-hex.c
printf '#line 5 "a\\n.c"\n#warning w\n' > le-nl.c
printf '#line 5 "a\\x.c"\nint x;\n' > le-bad.c
printf '#line 5 "a\364\217\276\200.c"\n#warning w\nint e = 1/0;\n' > le-pua.c
printf '#line 5 "\\0.c"\n#warning w\n' > le-empty.c
for cpp in internal external; do
  expect "line-escapes-warning-$cpp" 1 "dABC.c:5:2: warning: #warning w" - -- --cpp=$cpp le-hex.c
  expect "line-escapes-error-$cpp" 1 "dABC.c:6:10: error: division by zero" - -- --cpp=$cpp le-hex.c
  expect "line-escapes-newline-$cpp" 0 '"range":{"start":{"file":"a\n.c","line":5,"col":2}' - -- \
    --cpp=$cpp --diagnostics=json le-nl.c
  # GCC 11 and 14 write `\x used ...`; GCC 15 quotes it, `'\x' used ...`.
  expect "line-escapes-no-hex-digit-$cpp" 1 'used with no following hex digits' - -- --cpp=$cpp le-bad.c
  # A character U+10FF80 in the source is itself, not a byte (the
  # built-in preprocessor's spelling of bytes that are not UTF-8).
  expect "line-escapes-private-use-$cpp" 1 "$(printf 'a\364\217\276\200.c'):5:2: warning: #warning w" - -- \
    --cpp=$cpp le-pua.c
  expect "line-escapes-empty-name-$cpp" 0 '"range":{"start":{"file":"","line":5,"col":2}' - -- \
    --cpp=$cpp --diagnostics=json le-empty.c
done
expect diag-json 1 '"id":"cpp.error"' - -- --diagnostics=json needfoo.c
expect diag-json-loc 1 '"line":2' - -- --diagnostics=json needfoo.c
expect diag-json-format 1 '{"format":"cfrontend/diagnostic","version":1,"id":"cpp.error","severity":"error",' - -- --diagnostics=json needfoo.c
expect diag-json-range 1 '"range":{"start":{"file":"needfoo.c","line":2,"col":2},"end":{"file":"needfoo.c","line":2,"col":2}}' - -- --cpp=external --diagnostics=json needfoo.c
expect diag-json-range-internal 1 '"range":{"start":{"file":"needfoo.c","line":2,"col":2},"end":{"file":"needfoo.c","line":2,"col":6}}' - -- --cpp=internal --diagnostics=json needfoo.c
expect diag-json-chain 1 '"notes":[],"expansion":[]}' - -- --diagnostics=json needfoo.c
expect std-c11 0 "" - -- -std=c11 c11.c
# C99 (#45): __STDC_VERSION__ 199901L, no __STDC_UTF_16__ in c99 (GCC
# defines it in gnu99), C11 keywords and features only as GCC accepts them.
printf '#if __STDC_VERSION__ != 199901L || defined __STDC_UTF_16__ || !defined __STRICT_ANSI__\n#error\n#endif\n' > c99.c
printf '#if __STDC_VERSION__ != 199901L || !defined __STDC_UTF_16__ || defined __STRICT_ANSI__\n#error\n#endif\n' > gnu99.c
cat > c99-c11.c <<'EOF'
_Static_assert(1, "C11");
_Noreturn void f(void);
_Alignas(8) int x;
int y = _Alignof(int) + _Generic(1, int: 1);
_Atomic int a;
_Thread_local int t;
EOF
printf 'struct S { struct { int m; }; };\ntypedef int T; typedef int T;\n' > c99-c11b.c
printf 'const void *s = u"x";\n' > c99-u.c
for cpp in internal external; do
  expect "std-c99-$cpp" 0 "" - -- --cpp=$cpp -std=c99 c99.c
  expect "std-c9x-$cpp" 0 "" - -- --cpp=$cpp -std=c9x c99.c
  expect "std-gnu99-$cpp" 0 "" - -- --cpp=$cpp -std=gnu99 gnu99.c
  # gnu99 accepts the C11 keywords and features silently, as GCC does
  # without -pedantic.
  expect "gnu99-c11-$cpp" 0 "" - -- --cpp=$cpp -std=gnu99 c99-c11.c
  expect "gnu99-c11b-$cpp" 0 "" - -- --cpp=$cpp -std=gnu99 c99-c11b.c
  expect "c99-c11-$cpp" 1 "[dialect.c11-keyword]" - -- --cpp=$cpp -std=c99 c99-c11.c
  # GCC reads the C11 prefix as an identifier in c99.
  expect "c99-u-$cpp" 1 "[parse.expected]" - -- --cpp=$cpp -std=c99 c99-u.c
  expect "gnu99-u-$cpp" 0 "" - -- --cpp=$cpp -std=gnu99 c99-u.c
done
"$BIN" -std=c99 c99-c11b.c > out.txt 2> err.txt
for id in dialect.c11-anonymous-member dialect.c11-typedef-redefinition; do
  grep -qF "[$id]" err.txt && pass=$((pass+1)) || { fail=1; echo "FAIL c99-c11b: no [$id]"; }
done
"$BIN" -std=c99 c99-c11.c > out.txt 2> err.txt
[ "$(grep -c '\[dialect.c11-keyword\]' err.txt)" = 7 ] && pass=$((pass+1)) || { fail=1; echo "FAIL c99-c11: not 7 [dialect.c11-keyword]"; cat err.txt; }
# The --emit=c output of a c99 program puts its C11 constructs (the layout
# assertions, anonymous members, _Thread_local, _Atomic) after
# __extension__, so it elaborates again in c99.
printf 'struct S { int a; __extension__ union { int b; float c; }; };\n__extension__ _Thread_local int t;\n__extension__ _Atomic int g;\nstruct S s;\nint main(void) { return s.a + t + g; }\n' > c99-ext.c
expect c99-ext 0 "" - -- -std=c99 c99-ext.c
expect c99-ext-emit 0 "" - -- -std=c99 --emit=c -o c99-ext-out.c c99-ext.c
grep -qF "__extension__ _Static_assert(" c99-ext-out.c && pass=$((pass+1)) || { fail=1; echo "FAIL c99-ext-emit: no __extension__ _Static_assert"; }
expect c99-ext-reelab 0 "" - -- -std=c99 c99-ext-out.c
# Every _Atomic the c99 output spells is under __extension__: casts,
# compound literals, va_arg and the typedef of an aligned parameter.
cat > c99-atomic.c <<'EOF'
#include <stdarg.h>
__extension__ typedef _Atomic(int) A;
__extension__ typedef _Atomic(int) AT __attribute__((aligned(16)));
void *p;
int f(void) { return *(A *)(void *)p; }
int g(AT x) { return x + (int)sizeof((A *)p); }
int h(int n, ...) { va_list ap; va_start(ap, n); A *q = va_arg(ap, A *); va_end(ap); return q == 0; }
int k(void) { A *const *r = (A *const[]){ 0, 0 }; return r[1] == 0; }
int main(void) { static A v; p = &v; return f() + g(1) + h(1, (A *)0) + k(); }
EOF
expect c99-atomic 0 "" - -- -std=c99 c99-atomic.c
expect c99-atomic-emit 0 "" - -- -std=c99 --emit=c -o c99-atomic-out.c c99-atomic.c
expect c99-atomic-reelab 0 "" - -- -std=c99 c99-atomic-out.c
if command -v "${GCC:-gcc}" > /dev/null; then
  "${GCC:-gcc}" -std=c99 -pedantic-errors -fsyntax-only c99-atomic-out.c && pass=$((pass+1)) ||
    { fail=1; echo "FAIL c99-atomic-gcc: GCC -std=c99 -pedantic-errors rejects the output"; }
fi
# ... and so does the output of a program with file-scope asm, whose
# declarations are printed in source order (fileScopeOrder).
cat > c99-atomic-asm.c <<'EOF'
__extension__ typedef _Atomic(int) A;
typedef int I __attribute__((aligned(16)));
__asm__ (".globl lcf_marker\nlcf_marker:");
__extension__ A ga __attribute__((section(".data.lcf")));
I gi;
void *p;
int f(I x) { return *(A *)(void *)p + x + (int)sizeof gi; }
__asm__ ("");
int main(void) { p = &ga; return f(0) == 4 ? 0 : 1; }
EOF
expect c99-atomic-asm 0 "" - -- -std=c99 c99-atomic-asm.c
expect c99-atomic-asm-emit 0 "" - -- -std=c99 --emit=c -o c99-atomic-asm-out.c c99-atomic-asm.c
expect c99-atomic-asm-reelab 0 "" - -- -std=c99 c99-atomic-asm-out.c
if command -v "${GCC:-gcc}" > /dev/null; then
  "${GCC:-gcc}" -std=c99 -pedantic-errors -fsyntax-only c99-atomic-asm-out.c && pass=$((pass+1)) ||
    { fail=1; echo "FAIL c99-atomic-asm-gcc: GCC -std=c99 -pedantic-errors rejects the output"; }
fi
# gnu99 reads u"x" as one literal with both preprocessors, a Clang host
# included (which reads it so only from gnu11, so it preprocesses gnu99
# as gnu11; the frontend defines every macro).
printf '#define u\nint main(void) { return sizeof(u"x"); }\n' > gnu99-u-macro.c
for cpp in internal external; do
  expect "gnu99-u-macro-$cpp" 4 "" "observation 1: exit 4" -- --cpp=$cpp -std=gnu99 --run gnu99-u-macro.c
  if command -v clang > /dev/null; then
    expect "gnu99-u-macro-clang-$cpp" 4 "" "observation 1: exit 4" -- --cpp=$cpp --cc=clang -std=gnu99 --run gnu99-u-macro.c
  fi
done
# typeof_unqual keeps the alignment of an aligned array typedef when no
# qualifier is removed (C23).
printf 'typedef int A[4] __attribute__((aligned(32)));\ntypedef const int CA[4] __attribute__((aligned(32)));\n_Static_assert(_Alignof(typeof_unqual(A)) == 32, "");\n_Static_assert(_Alignof(typeof_unqual(CA)) == 4, "");\n' > typeof-unqual-align.c
expect typeof-unqual-align 0 "" - -- -std=c23 typeof-unqual-align.c
expect target-macros 0 "" - -- target.c
expect strict-macros 0 "" - -- -std=c17 strict.c
expect cpp-internal 0 "" - -- --cpp=internal empty.c
expect cpp-internal-error 1 "[cpp.error]" - -- --cpp=internal needfoo.c
grep -q '^needfoo.c:2:2: error: .*\[cpp.error\]$' err.txt || { fail=1; echo "FAIL cpp-internal-error-location"; cat err.txt; }
expect cpp-internal-define 0 "" - -- --cpp=internal -DFOO needfoo.c
# With the built-in preprocessor, diagnostics after parsing and elaboration
# have exact columns (y is in column 26 of the source, not of the expanded
# text) and the expansion chain of a token produced by a macro as notes.
printf '#define L (1+2+3+4+5+6+7+8+9+10)\n#define U undeclared_x\nint f(void) { return L + y; }\nint g(void) { return U; }\n' > prov.c
expect cpp-internal-exact-column 1 "prov.c:3:26: error: " - -- --cpp=internal prov.c
grep -q "^prov.c:4:22: note: in expansion of macro 'U'" err.txt || { fail=1; echo "FAIL cpp-internal-expansion-note"; cat err.txt; }
# JSON diagnostics carry the notes (the expansion chain) and the end of the range.
printf '#define cat(a, b) a ## b\n#define outer cat(+=, -)\nouter\n' > paste.c
expect cpp-internal-json-notes 1 '"notes":[{"message":"in an argument of macro '"'"'cat'"'"'"' - -- --cpp=internal --diagnostics=json paste.c
grep -q '"end":{"file":"paste.c","line":' err.txt || { fail=1; echo "FAIL cpp-internal-json-end"; cat err.txt; }
grep -q "in expansion of macro 'outer'\",\"range\":{\"start\":{\"file\":\"paste.c\",\"line\":3,\"col\":1}" err.txt || { fail=1; echo "FAIL cpp-internal-json-chain"; cat err.txt; }
grep -q '"expansion":\[{"macro":"cat","range":{"start":{"file":"paste.c","line":2,"col":15},[^]]*},{"macro":"outer","range":{"start":{"file":"paste.c","line":3,"col":1}' err.txt || { fail=1; echo "FAIL cpp-internal-json-expansion"; cat err.txt; }
# A lexing error in a macro's expansion has the macro's column and its
# expansion chain, and is the only error: the rejected constant is still an
# operand (#583).
printf '#define BAD   08\n#define WRAP BAD\nint n =  WRAP;\n' > badnum.c
expect cpp-internal-json-lex-chain 1 '"id":"lex.bad-number"' - -- --cpp=internal --diagnostics=json badnum.c
grep -q '"id":"lex.bad-number",.*"range":{"start":{"file":"badnum.c","line":3,"col":10}.*"expansion":\[{"macro":"BAD","range":{"start":{"file":"badnum.c","line":2,"col":14},[^]]*},{"macro":"WRAP","range":{"start":{"file":"badnum.c","line":3,"col":10}' err.txt || { fail=1; echo "FAIL cpp-internal-json-lex-chain-expansion"; cat err.txt; }
[ "$(grep -c '"severity":"error"' err.txt)" = 1 ] || { fail=1; echo "FAIL cpp-internal-json-lex-chain-alone"; cat err.txt; }
expect cpp-internal-undef 0 "" - -- --cpp=internal -U__GNUC__ nognuc.c
expect cpp-internal-pre-include 0 "" - -- --cpp=internal -include pre.h pre.c
expect cpp-internal-include-dir 0 "" - -- --cpp=internal -Iinc useinc.c
expect cpp-internal-include-missing 1 "[cpp.include-not-found]" - -- --cpp=internal missing.c
expect cpp-internal-file-missing 1 "[cpp.file-not-found]" - -- --cpp=internal nonexistent.c
expect cpp-internal-warning 0 "warn.c:3:4: warning:" - -- --cpp=internal warn.c
expect cpp-internal-c11 0 "" - -- --cpp=internal -std=c11 c11.c
expect cpp-internal-target 0 "" - -- --cpp=internal target.c
expect cpp-internal-strict 0 "" - -- --cpp=internal -std=c17 strict.c
expect cpp-internal-E 0 "" '# 1 "decl.c"' -- --cpp=internal -E decl.c
expect cpp-internal-print-env 0 "" "system-include-dir:" -- --cpp=internal --print-cpp-env
expect cpp-internal-print-command 0 "" "-undef -nostdinc" -- --cpp=internal --print-cpp-command empty.c
expect bad-cc 1 "cannot run" - -- --cc=/nonexistent/cc empty.c
expect print-cpp-command 0 "" "-undef -nostdinc" -- --print-cpp-command -Iinc -DX=1 empty.c
expect print-cpp-command-user 0 "" "-I inc -DX=1 -U__lean_cfront_no_libc_builtins -U__lean_cfront_no_alloca -U__lean_cfront_no_atomics -U__lean_cfront_elementwise_builtins -include " -- --print-cpp-command -Iinc -DX=1 empty.c
expect print-cpp-command-elementwise 0 "" "-U__lean_cfront_elementwise_builtins -U__lean_cfront_no_libc_builtins -U__lean_cfront_no_alloca -U__lean_cfront_no_atomics -U__lean_cfront_elementwise_builtins -D__lean_cfront_elementwise_builtins -include " -- --elementwise-builtins --print-cpp-command -U__lean_cfront_elementwise_builtins empty.c
expect print-cpp-command-no-atomics 0 "" "-U__lean_cfront_no_libc_builtins -U__lean_cfront_no_alloca -U__lean_cfront_no_atomics -D__lean_cfront_no_atomics -U__lean_cfront_elementwise_builtins -include " -- --reject=atomics --print-cpp-command empty.c
expect print-cpp-command-no-alloca 0 "" "-U__lean_cfront_no_libc_builtins -U__lean_cfront_no_alloca -D__lean_cfront_no_alloca -U__lean_cfront_no_atomics -U__lean_cfront_elementwise_builtins -include " -- --reject=alloca --print-cpp-command empty.c
expect print-cpp-command-features 0 "" "/__lean_cfront_features.h empty.c" -- --print-cpp-command -Iinc -DX=1 empty.c
# The minimal <math.h> (#296): its macro, in both preprocessors, a -D on
# the external command line with the option and none without it, and the
# usage line.
printf '#ifndef __LEAN_C_FRONTEND_MINIMAL_MATH__\n#error no\n#endif\n' > needmm.c
printf '#ifdef __LEAN_C_FRONTEND_MINIMAL_MATH__\n#error yes\n#endif\n' > nomm.c
expect minimal-math-internal 0 "" - -- --cpp=internal --minimal-math needmm.c
expect minimal-math-external 0 "" - -- --cpp=external --minimal-math needmm.c
expect minimal-math-off 0 "" - -- nomm.c
expect minimal-math-off-external 0 "" - -- --cpp=external nomm.c
expect print-cpp-command-minimal-math 0 "" "-D__LEAN_C_FRONTEND_MINIMAL_MATH__=1" -- --minimal-math --print-cpp-command empty.c
if "$BIN" --print-cpp-command empty.c | grep -q MINIMAL_MATH; then
  fail=1; echo "FAIL print-cpp-command-no-minimal-math: the macro without the option"
else pass=$((pass+1)); fi
expect help-minimal-math 0 "" "--minimal-math" -- --help
# The option serves the minimal math.h (which defines __lean_cfront_min),
# in both preprocessors, and without it the full one (__lean_cfront_cmp),
# even with the macro defined by -D.
printf '#include <math.h>\n#ifndef __lean_cfront_min\n#error full\n#endif\n' > mmhdr.c
printf '#include <math.h>\n#if defined __lean_cfront_min || !defined __lean_cfront_cmp\n#error minimal\n#endif\n' > fullhdr.c
expect minimal-math-header-internal 0 "" - -- --cpp=internal --minimal-math mmhdr.c
expect minimal-math-header-external 0 "" - -- --cpp=external --minimal-math mmhdr.c
expect full-math-header-internal 0 "" - -- --cpp=internal fullhdr.c
expect full-math-header-external 0 "" - -- --cpp=external fullhdr.c
expect full-math-header-macro 0 "" - -- --cpp=external -D__LEAN_C_FRONTEND_MINIMAL_MATH__=1 fullhdr.c
expect print-cpp-command-env 0 "" "env -u LANG -u LANGUAGE -u CPATH -u C_INCLUDE_PATH" -- --print-cpp-command empty.c
expect print-cpp-env 0 "" "system-include-dir:" -- --print-cpp-env

# C23: __STDC_VERSION__ is 202311L, with no diagnostics, whatever the host
# compiler's own value for -std=c2x is.
printf '#if __STDC_VERSION__ != 202311L\n#error wrong __STDC_VERSION__\n#endif\n' > c23.c
expect std-c23 0 "" - -- -std=c23 c23.c
expect std-gnu23 0 "" - -- -std=gnu23 c23.c
expect std-c2x 0 "" - -- -std=c2x c23.c

# #embed belongs to the built-in preprocessor (PLAN.md): with
# --cpp=external, the host's __STDC_EMBED_* macros (GCC 15 keeps them under
# -undef) are undefined, with no warning, in every dialect. The built-in
# preprocessor defines them where it has #embed (C23 and the GNU dialects).
printf '#if defined __STDC_EMBED_FOUND__ || defined __STDC_EMBED_NOT_FOUND__ || defined __STDC_EMBED_EMPTY__\n#error host-only embed macro\n#endif\n' > embed.c
for s in c11 gnu17 c23 gnu23; do
  expect "no-host-embed-$s" 0 "" - -- --cpp=external -std=$s embed.c
done
expect user-embed-define 1 "[cpp.error]" - -- --cpp=external -D__STDC_EMBED_FOUND__=1 embed.c
printf '#if __STDC_EMBED_NOT_FOUND__ != 0 || __STDC_EMBED_FOUND__ != 1 || __STDC_EMBED_EMPTY__ != 2\n#error\n#endif\n' > embed-int.c
for s in gnu17 c23 gnu23; do
  expect "internal-embed-$s" 0 "" - -- --cpp=internal -std=$s embed-int.c
done
expect internal-no-embed-c11 0 "" - -- --cpp=internal -std=c11 embed.c

# -E writes the preprocessed text.
printf '#define V 42\nint v = V;\n' > pp.c
expect preprocess 0 "" "int v = 42;" -- -E pp.c

# -o names the input: refused, as GCC does, through a symbolic or a hard
# link too, and the source is left alone. -o - is standard output, and a
# file named - is left alone.
printf '#define V 42\nint v = V;\n' > keep.c
cp keep.c keep.orig; ln -s keep.c keep-sym.c; ln keep.c keep-hard.c
for o in keep.c ./keep.c keep-sym.c keep-hard.c; do
  expect "output-is-input-$o" 1 "is the same as output file [cli.output-is-input]" - -- -E -o "$o" keep.c
  cmp -s keep.c keep.orig || { fail=1; echo "FAIL output-is-input-$o: the source was overwritten"; cp keep.orig keep.c; }
done
expect output-is-input-run 1 "is the same as output file [cli.output-is-input]" - -- -o keep.c keep.c
cmp -s keep.c keep.orig || { fail=1; echo "FAIL output-is-input-run: the source was overwritten"; }
printf 'precious\n' > ./-
expect output-stdout 0 "" "int v = 42;" -- -E -o - pp.c
expect output-stdout-run 0 "" "0 external declarations" -- -o - empty.c
printf 'int main(void) { return 0; }\n' > main0.c
expect output-stdout-interp 0 "" "observation 1: exit 0" -- --run -o - main0.c
[ "$(cat ./-)" = precious ] || { fail=1; echo "FAIL output-stdout: wrote the file named -"; }
rm ./-
expect output-other 0 "" - -- -E -o pp.i pp.c
grep -q "int v = 42;" pp.i || { fail=1; echo "FAIL output-other: pp.i"; }

# A `#` produced by macro expansion, followed by a number, is not a line
# marker (GCC writes it as " # 123 foo"), so the translation unit is not empty.
printf '#define H #\nH 123 foo\n' > hash.c
expect hash-not-marker 1 "[parse.expected-declaration]" - -- hash.c
# A C23 keyword used before C23 gets a note saying so.
printf 'bool b = 1;\n' > c23kw.c
expect c23-keyword-note 1 "note: 'bool' is a keyword in C23" - -- -std=c17 --emit=parse c23kw.c
printf 'int x; typeof_unqual(x) y;\n' > c23kw2.c
expect c23-keyword-note-back 1 "note: 'typeof_unqual' is a keyword in C23" - -- -std=gnu17 --emit=parse c23kw2.c
expect c23-keyword-accepted 0 "" "_Bool b = 1;" -- -std=c23 --emit=parse c23kw.c

# The tests from here to the end that pass --cpp=external deliberately
# exercise the external preprocessor: how the host is run (its driver, its
# environment, the limits on its output) and how its diagnostics are parsed.
# The others run with the default, the built-in preprocessor.

# Diagnostic parsing: only header lines are diagnostics.
printf '#warning Note: error: example\n' > notee.c
expect warning-words 0 "notee.c:1:2: warning:" - -- --cpp=external notee.c
grep -qF "[cpp.error]" err.txt && { fail=1; echo "FAIL warning-words: an error was reported"; }
[ "$(grep -c '\[cpp\.' err.txt)" = 1 ] || { fail=1; echo "FAIL warning-words: not exactly one diagnostic"; cat err.txt; }
printf '\n#error colon\n' > 'we: ird.c'
expect colon-in-name 1 "we: ird.c:2:2: error:" - -- --cpp=external 'we: ird.c'
expect colon-in-name-json 1 '"file":"we: ird.c","line":2,"col":2' - -- --cpp=external --diagnostics=json 'we: ird.c'

# Standard input.
printf '#error x\n' | "$BIN" - > out.txt 2> err.txt; got=$?
if [ $got = 1 ] && grep -qF "<stdin>:1:2: error:" err.txt && grep -qF "[cpp.error]" err.txt; then
  pass=$((pass+1)); else fail=1; echo "FAIL stdin-error (exit $got)"; cat err.txt; fi
printf '#define A 1\n' | "$BIN" - > out.txt 2> err.txt; got=$?
if [ $got = 0 ] && [ ! -s err.txt ] && grep -qF "translation unit <stdin>: 0" out.txt; then
  pass=$((pass+1)); else fail=1; echo "FAIL stdin-empty (exit $got)"; cat err.txt out.txt; fi

# Operands that the host driver would otherwise misread.
# GCC reads `@at.c` as a response file when `at.c` exists; here `at.c`
# names the empty file, so a misread input would succeed.
printf '#error at-file\n' > '@at.c'
printf 'empty.c\n' > at.c
expect at-file 1 "@at.c:1:2: error:" - -- --cpp=external '@at.c'
mkdir '@inc' && printf '#define FROM_INC 1\n' > '@inc/h.h'
expect at-include-dir 0 "" - -- --cpp=external -I '@inc' useinc.c
expect empty-include-dir 0 "" - -- --cpp=external -I '' empty.c
expect empty-include-dir-file 1 "[cpp.error]" - -- --cpp=external -I '' needfoo.c

# The host ABI is checked, not just the triple.
expect abi-x32 1 "does not use the x86_64-linux ABI" - -- --cc=./x32cc empty.c
printf '#!/bin/sh\nexec cc -funsigned-char "$@"\n' > ucc; chmod +x ucc
expect abi-unsigned-char 1 "__CHAR_UNSIGNED__" - -- --cc=./ucc empty.c

# The environment of the host compiler: C locale, no LANG/LANGUAGE and no
# include-path variables. The host runs several times, some at once, so the
# wrapper writes one file per run (lean-c-frontend#67: appends to one file
# interleaved under load). A large variable makes each environment longer
# than one write, so appends to a shared file would interleave every time.
mkdir cc-env
printf '#!/bin/sh\nf=$(mktemp "%s/cc-env/run.XXXXXX") || exit 1\nenv > "$f"\nexec cc "$@"\n' "$WORK" > envcc
chmod +x envcc
LCF_ENV_PAD=$(head -c 100000 /dev/zero | tr '\0' x) \
LC_ALL=de_DE.UTF-8 LANG=de_DE.UTF-8 LANGUAGE=de CPATH=/x C_INCLUDE_PATH=/y \
  CPLUS_INCLUDE_PATH=/z OBJC_INCLUDE_PATH=/w "$BIN" --cpp=external --cc=./envcc needfoo.c > /dev/null 2>&1
runs=$(find cc-env -type f | wc -l)
# Each run's file has exactly one `LC_ALL=C` line and none of the removed
# variables.
bad=0
for f in cc-env/*; do
  [ "$(grep -c '^LC_ALL=C$' "$f")" = 1 ] && [ "$(grep -c '^LC_ALL=' "$f")" = 1 ] || bad=$((bad+1))
  grep -qE '^(LANG|LANGUAGE|CPATH|C_INCLUDE_PATH|CPLUS_INCLUDE_PATH|OBJC_INCLUDE_PATH)=' "$f" && bad=$((bad+1))
done
if [ "$runs" -ge 5 ] && [ $bad = 0 ]; then
  pass=$((pass+1)); else fail=1; echo "FAIL host environment ($runs runs, $bad bad)"; cat cc-env/* | grep -E '^(LC_|LANG|CPATH|C_INC|CPLUS|OBJC)'; fi
# Under a German locale the host's messages are still parsed.
if locale -a 2>/dev/null | grep -qiE '^de_DE\.utf-?8$'; then
  LC_ALL=de_DE.UTF-8 LANG=de_DE.UTF-8 LANGUAGE=de "$BIN" --cpp=external needfoo.c > out.txt 2> err.txt; got=$?
  if [ $got = 1 ] && grep -qF "needfoo.c:2:2: error: #error FOO is not defined [cpp.error]" err.txt; then
    pass=$((pass+1)); else fail=1; echo "FAIL german-locale (exit $got)"; cat err.txt; fi
else
  echo "skipped german-locale check: locale de_DE.UTF-8 is not installed"
fi

# CPATH and C_INCLUDE_PATH, with GCC's semantics: CPATH directories are
# searched as -I directories after the user's -I, C_INCLUDE_PATH directories
# as system directories before the host's own.
mkdir cp ii cip
printf '#define WHERE 1\n' > cp/w.h
printf '#define WHERE 2\n' > ii/w.h
printf '#define WHERE 3\n' > cip/w.h
printf '#define FROM_CIP 1\n' > cip/stddef.h
printf '#define IN_CWD 1\n' > cwd.h
mk() { printf '#include <w.h>\n#if WHERE != %s\n#error wrong w.h\n#endif\n' "$1" > "w$1.c"; }
mk 1; mk 2; mk 3
expect cpath-none 1 "[cpp.include-not-found]" - -- w1.c
CPATH=$WORK/cp expect cpath-used 0 "" - -- w1.c
CPATH=$WORK/cp expect cpath-after-I 0 "" - -- -I ii w2.c
CPATH=$WORK/cp C_INCLUDE_PATH=$WORK/cip expect cpath-before-cip 0 "" - -- w1.c
C_INCLUDE_PATH=$WORK/cip expect cip-used 0 "" - -- w3.c
printf '#include <stddef.h>\n#ifndef FROM_CIP\n#error not from C_INCLUDE_PATH\n#endif\n' > cipsys.c
C_INCLUDE_PATH=$WORK/cip expect cip-before-system 0 "" - -- cipsys.c
printf '#include <cwd.h>\n#ifndef IN_CWD\n#error\n#endif\n' > cwd.c
CPATH=":/nonexistent" expect cpath-empty-element 0 "" - -- cwd.c
expect cpath-unset 1 "[cpp.include-not-found]" - -- cwd.c
CPATH=$WORK/cp expect cpath-printed 0 "" "-I ii -I $WORK/cp" -- --print-cpp-command -I ii w1.c
C_INCLUDE_PATH=$WORK/cip expect cip-printed 0 "" "-isystem $WORK/cip -isystem" -- --print-cpp-command w1.c
# const.overflow is reported in system headers too (lean-c-frontend#20);
# other warnings there are not.
mkdir -p "$WORK/ovf"
printf 'static int ovf_h = 2147483647 + 1;\n' > "$WORK/ovf/ovf.h"
printf '#include <ovf.h>\nint use(void) { return ovf_h; }\n' > ovfsys.c
C_INCLUDE_PATH=$WORK/ovf expect const-overflow-system-header 0 "ovf.h:1:" - -- ovfsys.c
grep -q "\[const.overflow\]" err.txt || { fail=1; echo "FAIL const-overflow-system-header-id"; cat err.txt; }
printf 'int;\n' > "$WORK/ovf/quiet.h"
printf '#include <quiet.h>\nint q(void) { return 0; }\n' > quietsys.c
C_INCLUDE_PATH=$WORK/ovf expect other-warnings-quiet-in-system-header 0 "" - -- quietsys.c
printf 'int;\n' > quietuser.c
expect other-warning-outside-system-header 0 "quietuser.c:1:" - -- quietuser.c

# Clang as the host compiler, when one is installed.
CLANG=""
for c in clang clang-22 clang-21 clang-20 clang-19 clang-18 clang-17 clang-16 clang-15 clang-14; do
  if command -v "$c" > /dev/null 2>&1; then CLANG=$c; break; fi
done
if [ -n "$CLANG" ]; then
  # Clang writes a byte that is not UTF-8 in a marker's name in octal
  # (`"f\351.c"`): refused as with GCC (lean-c-frontend#345).
  printf '#line 5 "f\\xE9.c"\nint x;\n' > le-clang.c
  expect clang-line-escape-not-utf8 1 "le-clang.c:1:6: error: the byte 0xE9 is not UTF-8" - -- \
    --cpp=external --cc="$CLANG" le-clang.c
  for std in c11 c17 c23 gnu11 gnu17 gnu23; do
    expect "clang-empty-$std" 0 "" "0 external declarations" -- --cpp=external --cc="$CLANG" -std=$std empty.c
  done
  expect clang-c23 0 "" - -- --cpp=external --cc="$CLANG" -std=c23 c23.c
  expect clang-target 0 "" - -- --cpp=external --cc="$CLANG" target.c
  expect clang-error 1 "needfoo.c:2:2: error:" - -- --cpp=external --cc="$CLANG" needfoo.c
  expect clang-warning 0 "notee.c:1:2: warning:" - -- --cpp=external --cc="$CLANG" notee.c
  expect clang-env 0 "" "family: clang" -- --cc="$CLANG" --print-cpp-env
else
  echo "skipped clang checks: no clang installed"
fi

# Driver diagnostics are recognised before any location: GCC reports an -I
# operand that is a regular file as `cc1: warning: NAME: not a directory`
# and succeeds, whatever NAME looks like.
: > 'not-a-dir:3: error: huh'
expect driver-warning 0 "[cpp.warning]" - -- --cpp=external -I 'not-a-dir:3: error: huh' empty.c
grep -qF "[cpp.error]" err.txt && { fail=1; echo "FAIL driver-warning: reported as an error"; }

# A diagnostic with an empty message (Clang's bare #error) and a file name
# that starts with a space both keep their location.
printf '#error\n' > bare.c
expect bare-error 1 "bare.c:1:2: error:" - -- --cpp=external bare.c
printf '\n#error leading\n' > ' leading.c'
expect leading-space 1 " leading.c:2:2: error: #error leading [cpp.error]" - -- --cpp=external ' leading.c'
grep -qF -e "[cpp.failed]" -e "[cpp.output]" err.txt && { fail=1; echo "FAIL leading-space: not located"; cat err.txt; }
if [ -n "$CLANG" ]; then
  expect clang-bare-error 1 "bare.c:1:2: error:  [cpp.error]" - -- --cpp=external --cc="$CLANG" bare.c
  grep -qF -e "[cpp.failed]" -e "[cpp.output]" err.txt && { fail=1; echo "FAIL clang-bare-error: not located"; cat err.txt; }
fi

# Output of the host preprocessor that is not a diagnostic is kept whole, as
# a warning; a failure without an error is reported as one.
printf '#!/bin/sh\nfor a; do case $a in *odd.c) echo "something odd" >&2; exec cc "$@";; *failing.c) echo "something odd" >&2; exit 3;; esac; done\nexec cc "$@"\n' > oddcc; chmod +x oddcc
printf 'int x;\n' > odd.c; cp odd.c failing.c
expect unrecognised-host-output 0 "lean-cfront: warning: something odd [cpp.output]" - -- --cpp=external --cc=./oddcc odd.c
expect host-failure-without-error 1 "[cpp.failed]" - -- --cpp=external --cc=./oddcc failing.c

# A host crash after a located error is still reported as a failure of the
# tool (lean-c-frontend#237): GCC prints a located notice without a severity
# word, or exits with status 4.
printf '#!/bin/sh\nfor a; do case $a in *crash.c) printf "crash.c:1:2: error: #error boom\\n    1 | #error boom\\n      |  ^~~~~\\ncrash.c:3: confused by earlier errors, bailing out\\n" >&2; exit 1;; *ice4.c) printf "ice4.c:1:2: error: #error boom\\n" >&2; exit 4;; esac; done\nexec cc "$@"\n' > crashcc; chmod +x crashcc
printf '#error boom\n' > crash.c; cp crash.c ice4.c
expect host-crash-after-error 1 "[cpp.failed]" - -- --cpp=external --cc=./crashcc crash.c
# The crash line is quoted (the payload, apart from the identifier).
grep -qF "crash.c:3: confused by earlier errors, bailing out" err.txt || { fail=1; echo "FAIL host-crash-after-error: crash line not quoted"; cat err.txt; }
grep -qF "crash.c:1:2: error: #error boom [cpp.error]" err.txt || { fail=1; echo "FAIL host-crash-after-error: source error lost"; cat err.txt; }
expect host-ice-status-after-error 1 "[cpp.failed]" - -- --cpp=external --cc=./crashcc ice4.c
grep -qF "[cpp.error]" err.txt || { fail=1; echo "FAIL host-ice-status-after-error: source error lost"; cat err.txt; }
# A host that dies by a signal after a located error, with no crash notice.
printf '#!/bin/sh\nfor a; do case $a in *sig.c) printf "sig.c:1:2: error: #error boom\\n" >&2; kill -SEGV $$;; esac; done\nexec cc "$@"\n' > sigcc; chmod +x sigcc
cp crash.c sig.c
expect host-signal-after-error 1 "[cpp.failed]" - -- --cpp=external --cc=./sigcc sig.c
grep -qF "[cpp.error]" err.txt || { fail=1; echo "FAIL host-signal-after-error: source error lost"; cat err.txt; }
# A located crash marker inside an ordinary #error message is no crash.
printf '#error detail.c:1: internal compiler error: not a crash\n' > detail.c
expect error-mentioning-a-crash 1 "[cpp.error]" - -- --cpp=external detail.c
grep -qF "[cpp.failed]" err.txt && { fail=1; echo "FAIL error-mentioning-a-crash: reported as a crash"; cat err.txt; }
expect host-error-is-no-crash 1 "[cpp.error]" - -- --cpp=external needfoo.c
grep -qF "[cpp.failed]" err.txt && { fail=1; echo "FAIL host-error-is-no-crash: reported as a crash"; cat err.txt; }

# A file name that looks like a line of a source excerpt keeps the location
# of a diagnostic in it: the line markers name the file.
printf '#error hello\n' > '  27 | warn.c'
expect excerpt-like-file-name 1 "  27 | warn.c:1:2: error: #error hello [cpp.error]" - -- --cpp=external '  27 | warn.c'
grep -qF -e "[cpp.failed]" -e "[cpp.output]" err.txt && { fail=1; echo "FAIL excerpt-like-file-name: not located"; cat err.txt; }

# A file name that starts with a severity word keeps the location of a
# diagnostic in it.
printf '#line 20 "warning: generated.c"\n#error x\n' > sevname.c
expect severity-file-name 1 "warning: generated.c:20:2: error: #error x [cpp.error]" - -- --cpp=external sevname.c
grep -qF -e "[cpp.failed]" -e "[cpp.warning]" err.txt && { fail=1; echo "FAIL severity-file-name: not located"; cat err.txt; }
if [ -n "$CLANG" ]; then
  expect clang-severity-file-name 1 "warning: generated.c:20:2: error: x [cpp.error]" - -- --cpp=external --cc="$CLANG" sevname.c
fi

# A presumed file name that looks like a driver prefix keeps the location
# and the severity of a diagnostic in it: GCC succeeds with a warning here.
printf '#line 20 "cc: error: generated.c"\n#warning x\n' > drvname.c
expect driver-like-file-name 0 "cc: error: generated.c:20:2: warning: #warning x" - -- --cpp=external drvname.c
grep -qF "[cpp.warning]" err.txt && ! grep -qF "[cpp.error]" err.txt ||
  { fail=1; echo "FAIL driver-like-file-name: not a located warning"; cat err.txt; }
if [ -n "$CLANG" ]; then
  expect clang-driver-like-file-name 0 "cc: error: generated.c:20:2: warning: x" - -- --cpp=external --cc="$CLANG" drvname.c
  grep -qF "[cpp.error]" err.txt && { fail=1; echo "FAIL clang-driver-like-file-name: an error"; cat err.txt; }
fi

# A CPATH entry `-` is the directory named `-` (not GCC's obsolete -I-,
# which would also stop "..." includes from searching the file's directory).
mkdir -- -  sub && printf '#define FROM_DASH 1\n' > -/dash.h && printf '#define FROM_SUB 1\n' > sub/q.h
printf '#include <dash.h>\n#include "q.h"\n#if !FROM_DASH || !FROM_SUB\n#error\n#endif\n' > sub/dash.c
CPATH=- expect cpath-dash 0 "" - -- sub/dash.c
CPATH=- expect cpath-dash-printed 0 "" "-I ./-" -- --print-cpp-command sub/dash.c

# The x87 long double format is checked, not just its size.
printf '#!/bin/sh\nexec cc -mlong-double-128 "$@"\n' > ld128cc; chmod +x ld128cc
expect abi-long-double-128 1 "__LDBL_MANT_DIG__" - -- --cc=./ld128cc empty.c

# Probe and target failures honour --diagnostics=json.
json_only() {  # every stderr line is a JSON object
  [ -s err.txt ] && ! grep -qv '^{.*}$' err.txt || { fail=1; echo "FAIL $1: stderr is not JSON"; cat err.txt; }
}
expect probe-json 1 '"id":"cpp.probe"' - -- --diagnostics=json --cc=/nonexistent/cc empty.c
json_only probe-json
expect target-json 1 '"id":"cpp.target"' - -- --diagnostics=json --cc=./x32cc empty.c
json_only target-json
expect probe-text 1 "lean-cfront: error: cannot run '/nonexistent/cc'" - -- --cc=/nonexistent/cc empty.c

# A compiler path containing `=`: the printed command still replays.
printf '#!/bin/sh\nexec cc "$@"\n' > 'cc=local'; chmod +x 'cc=local'
expect cc-with-equals 1 "FOO is not defined" - -- --cpp=external --cc=./cc=local needfoo.c
cmd=$("$BIN" --cc=./cc=local --print-cpp-command -DFOO needfoo.c)
if (eval "$cmd") > replay.txt 2> replay-err.txt && grep -q '^# 1 "needfoo.c"' replay.txt; then
  pass=$((pass+1)); else fail=1; echo "FAIL cc-with-equals replay"; head -5 replay-err.txt; fi

# The frontend's own <tgmath.h> is used, and is in --print-cpp-env. Its
# line markers name it as in <cfrontend-include> (#290), not by the
# directory it is cached in.
printf '#include <tgmath.h>\n' > tg.c
expect tgmath 0 "" - -- -E tg.c
expect tgmath-env 0 "" "frontend-include-dir: " -- --print-cpp-env
own=$(sed -n 's/^frontend-include-dir: //p' out.txt)
vown='<cfrontend-include>'
expect tgmath-own 0 "" "# 1 \"$vown/tgmath.h\"" -- -E tg.c
grep -qF "$own" out.txt && { fail=1; echo "FAIL tgmath-own: the output names $own"; } || pass=$((pass+1))

# Another name for that directory in C_INCLUDE_PATH or CPATH (#288): a
# symbolic link to it, before or after its own name, a spelling with `..`,
# and its real path when its own name goes through a symbolic link. Both
# preprocessors still find the bundled headers there, before the host's
# headers of the same names, under the directory's own name (and so by
# their presumed names, in <cfrontend-include>), so the file
# table of --emit=json is the same as without the entry; the printed
# command does not have the entry, and the printed environment has it as
# written (each run filters it).
ln -s "$own" ownlink
printf '#include <math.h>\ndouble sq(double x) { return sqrt(x); }\n' > sq.c
for cpp in internal external; do
  "$BIN" --cpp=$cpp --emit=json sq.c > sq-$cpp.json 2>&1
  grep -qF "\"$vown/math.h\"" sq-$cpp.json || { fail=1; echo "FAIL own-alias $cpp: no $vown/math.h in the file table"; }
  for v in "C_INCLUDE_PATH=$WORK/ownlink" "C_INCLUDE_PATH=$own:$WORK/ownlink" \
      "C_INCLUDE_PATH=$WORK/ownlink:$own" "C_INCLUDE_PATH=$WORK/inc/../ownlink" \
      "C_INCLUDE_PATH=$WORK/ownlink/../$(basename "$own")" "CPATH=$WORK/ownlink" \
      "C_INCLUDE_PATH=$WORK/cip:$WORK/ownlink"; do
    env "$v" "$BIN" --cpp=$cpp -E tg.c > out.txt 2> err.txt
    if grep -qF "# 1 \"$vown/tgmath.h\"" out.txt && ! grep -q ownlink out.txt && [ ! -s err.txt ]; then
      pass=$((pass+1)); else fail=1; echo "FAIL own-alias $cpp $v"; head -3 err.txt; grep '^# ' out.txt | head -3; fi
    env "$v" "$BIN" --cpp=$cpp --emit=json sq.c > sq-alias.json 2>&1
    cmp -s sq-$cpp.json sq-alias.json && pass=$((pass+1)) || { fail=1; echo "FAIL own-alias-json $cpp $v"; }
  done
done
C_INCLUDE_PATH=$WORK/ownlink CPATH=$WORK/ownlink "$BIN" --print-cpp-command tg.c > out.txt 2>&1
grep -q ownlink out.txt && { fail=1; echo "FAIL own-alias --print-cpp-command"; cat out.txt; } || pass=$((pass+1))
C_INCLUDE_PATH=$WORK/ownlink CPATH=$WORK/ownlink "$BIN" --print-cpp-env tg.c > out.txt 2>&1
if grep -qx "c-include-path-dir: $WORK/ownlink" out.txt && grep -qx "cpath-dir: $WORK/ownlink" out.txt; then
  pass=$((pass+1)); else fail=1; echo "FAIL own-alias --print-cpp-env"; cat out.txt; fi
# A directory of the variables that starts with `=` (or `$SYSROOT`) is
# that path, as GCC reads the variables, not one under the sysroot, with
# either preprocessor and a host compiler that has a sysroot; a link so
# spelled to the frontend's directory is dropped.
mkdir -p "eqd/=/inc" eqd/sr/inc
printf '#define WHERE 7\n' > "eqd/=/inc/w.h"
printf '#define WHERE 8\n' > eqd/sr/inc/w.h
ln -s "$own" "eqd/=/own"
printf '#!/bin/sh\nexec cc --sysroot=%s "$@"\n' "$WORK/eqd/sr" > eqd/srcc; chmod +x eqd/srcc
printf '#include <w.h>\n#if WHERE != 7\n#error wrong w.h\n#endif\n' > eqd/w7.c
printf '#include <float.h>\n' > eqd/fl.c
for cpp in internal external; do
  (cd eqd && C_INCLUDE_PATH='=/inc' "$BIN" --cpp=$cpp --cc=./srcc w7.c > ../out.txt 2> ../err.txt)
  [ $? = 0 ] && [ ! -s err.txt ] && pass=$((pass+1)) || { fail=1; echo "FAIL eq-literal $cpp"; cat err.txt; }
  (cd eqd && C_INCLUDE_PATH='=/own' "$BIN" --cpp=$cpp --cc=./srcc -E fl.c > ../out.txt 2> ../err.txt)
  grep -qF "# 1 \"$vown/float.h\"" out.txt && ! grep -q '=/own' out.txt && pass=$((pass+1)) ||
    { fail=1; echo "FAIL eq-own $cpp"; cat err.txt; grep '^# ' out.txt | head -3; }
done
(cd eqd && C_INCLUDE_PATH='=/inc' "$BIN" --cc=./srcc --print-cpp-command w7.c > ../out.txt 2>&1)
grep -qF -- "-isystem ./=/inc" out.txt && pass=$((pass+1)) || { fail=1; echo "FAIL eq-printed"; cat out.txt; }
mkdir xdgreal && ln -s xdgreal xdglink
XDG_CACHE_HOME=$WORK/xdglink "$BIN" --print-cpp-env > out.txt 2>&1
linked=$(sed -n 's/^frontend-include-dir: //p' out.txt)
real=$WORK/xdgreal/${linked#"$WORK/xdglink/"}
for cpp in internal external; do
  XDG_CACHE_HOME=$WORK/xdglink C_INCLUDE_PATH=$real "$BIN" --cpp=$cpp -E tg.c > out.txt 2> err.txt
  if [ -n "$linked" ] && [ "$linked" != "$real" ] && grep -qF "# 1 \"$vown/tgmath.h\"" out.txt &&
      ! grep -q xdgreal out.txt && ! grep -q xdglink out.txt; then
    pass=$((pass+1)); else fail=1; echo "FAIL own-real-path $cpp ($linked, $real)"; head -3 err.txt; fi
done

# No output depends on where the frontend's headers are cached (#290):
# under $XDG_CACHE_HOME, or $HOME/.cache, of different lengths, the AST,
# the typed source tree, the preprocessed text, the C output and the
# diagnostics are byte for byte the same with both preprocessors, and
# name none of those directories, also one with a quote, a backslash, `.`
# and repeated slashes, which GCC escapes and may normalize. (Positions count bytes of their own
# file's text, #402, so the length of a header's path moves none.) Each
# run must succeed with output, and the diagnostics of a unit with an
# error in one of the frontend's headers name it as presumed. The error is
# on a line of the frontend's <math.h> that every host reaches, whatever
# its compiler's headers declare (#486): a redeclaration of one of the
# header's own functions, at the function's name, before any macro on the
# line, so that both preprocessors give the same column. (C23's nullptr_t
# in <stddef.h> would not do: GCC 13 and later declare it in their own
# <stddef.h>, and the frontend's declaration is then skipped.)
mkdir -p cache-a "cache-dir-of-another-length" home-a "home-of-another-length" 'cache-q"x\y'
printf '#include <float.h>\n#include <stdarg.h>\n#include <stddef.h>\n#include <math.h>\n' > cachepath.c
printf 'float m = FLT_MAX;\nint f(int n, ...) { va_list ap; va_start(ap, n); int r = va_arg(ap, int);\n' >> cachepath.c
printf '  va_end(ap); return r + (int)sizeof(max_align_t) + isnan(1.0); }\n' >> cachepath.c
printf 'int __lean_cfront_fpclassifyf;\n#include <math.h>\n' > cachediag.c
for cpp in internal external; do
  for mode in --emit=json --emit=typed-json -E --emit=c diag diag-json; do
    k=0; codes=""
    for setting in "XDG_CACHE_HOME=$WORK/cache-a" "XDG_CACHE_HOME=$WORK/cache-dir-of-another-length" \
        "HOME=$WORK/home-a" "HOME=$WORK/home-of-another-length" \
        "XDG_CACHE_HOME=$WORK/./cache-q\"x\\y//"; do
      case $mode in
        diag) args=(-std=c23 cachediag.c); want=1 ;;
        diag-json) args=(-std=c23 --diagnostics=json cachediag.c); want=1 ;;
        *) args=($mode --diagnostics=json cachepath.c); want=0 ;;
      esac
      if [ "${setting%%=*}" = HOME ]; then
        env -u XDG_CACHE_HOME "$setting" "$BIN" --cpp=$cpp "${args[@]}" > cp-$k.txt 2>&1
      else
        env "$setting" "$BIN" --cpp=$cpp "${args[@]}" > cp-$k.txt 2>&1
      fi
      codes="$codes$?"
      k=$((k+1))
    done
    case $mode in
      --emit=json) needle="\"$vown/math.h\"" ;;
      --emit=typed-json) needle='"format":"cfrontend/typed-source"' ;;
      -E) needle="# 1 \"$vown/math.h\"" ;;
      --emit=c) needle='int f(int n, ...)' ;;
      diag) needle="$vown/math.h:52:19: error: '__lean_cfront_fpclassifyf' redeclared as a different kind of symbol [decl.redeclared]" ;;
      diag-json) needle="\"file\":\"$vown/math.h\",\"line\":52,\"col\":19" ;;
    esac
    if [ "$codes" = "$want$want$want$want$want" ] && [ -s cp-0.txt ] &&
        cmp -s cp-0.txt cp-1.txt && cmp -s cp-0.txt cp-2.txt && cmp -s cp-0.txt cp-3.txt &&
        cmp -s cp-0.txt cp-4.txt &&
        ! grep -qE 'cache-a|cache-dir-of|home-a|home-of|cache-q' cp-0.txt cp-1.txt cp-2.txt cp-3.txt cp-4.txt &&
        grep -qF "$needle" cp-0.txt; then
      pass=$((pass+1))
    else
      fail=1; echo "FAIL cache-path-independent $cpp $mode (exit statuses $codes)"
      diff cp-0.txt cp-1.txt | head -5; diff cp-0.txt cp-3.txt | head -5; diff cp-0.txt cp-4.txt | head -5
      grep -cF "$needle" cp-0.txt
    fi
  done
done

# The main file's positions are the same after a large header and a small
# one (#402), with both preprocessors: the same text, with a #define of
# seven lines (six line splices), which one unit's preprocessed text gives
# as blank lines and another's as a line marker, then declarations. Every
# position of m.c in the AST (file, line, column and offset) is compared.
mkdir -p mld-s mld-l
for d in s l; do
  if [ $d = s ]; then printf '#include <stdint.h>\n'; else printf '#include <stdlib.h>\n'; fi > mld-$d/m.c
  printf '#define SWAP(a, b) \\\n  do { \\\n    int t = (a); \\\n    (a) = (b); \\\n    (b) = t; \\\n  } while (0) \\\n  /* end */\n' >> mld-$d/m.c
  printf 'int after1;\nstatic void sw(int *p, int *q) { SWAP(*p, *q); }\nint after2 = 3;\n' >> mld-$d/m.c
  printf 'int use(int x, int y) { sw(&x, &y); return x - y + after1 + after2; }\n' >> mld-$d/m.c
done
mldpos() {  # mldpos JSON: every position of m.c in the document, in order
  python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1])); f = d["files"]; out = []
def walk(x):
    if isinstance(x, list):
        if len(x) == 4 and all(type(v) is int for v in x) and 0 <= x[0] < len(f) and f[x[0]] == "m.c":
            out.append(x[1:]); return
        for v in x: walk(v)
    elif isinstance(x, dict):
        for v in x.values(): walk(v)
walk({k: v for k, v in d.items() if k not in ("files", "sections", "types")})
print(len(out), out)' "$1"
}
for cpp in internal external; do
  (cd mld-s && "$BIN" --cpp=$cpp --emit=json m.c > ../mld-s.json) && (cd mld-l && "$BIN" --cpp=$cpp --emit=json m.c > ../mld-l.json)
  ps=$(mldpos mld-s.json); pl=$(mldpos mld-l.json)
  if [ -n "$ps" ] && [ "${ps%% *}" -ge 20 ] && [ "$ps" = "$pl" ]; then pass=$((pass+1)); else
    fail=1; echo "FAIL multi-line-define-positions $cpp"; echo "  $ps" | cut -c1-300; echo "  $pl" | cut -c1-300; fi
done

# The host's diagnostics are bounded (16 MiB by default), with -w too: a
# flood of warnings stops the host preprocessor with cpp.diagnostic-limit,
# however small the preprocessed text.
line=$(printf 'x%.0s' $(seq 1000))
for i in $(seq 2000); do printf '#warning %s\n' "$line"; done > flood.h
for i in $(seq 10); do printf '#include "flood.h"\n'; done > flood.c
expect diagnostic-limit 1 "[cpp.diagnostic-limit]" - -- --cpp=external flood.c
expect diagnostic-limit-w 1 "[cpp.diagnostic-limit]" - -- --cpp=external -w flood.c
printf '#include "flood.h"\n' > flood1.c
expect diagnostic-below-limit 0 "[cpp.warning]" - -- --cpp=external flood1.c

# A long diagnostic line is parsed in linear time: a 1 MB warning with
# a hundred thousand `: ` separators, with and without -w, well within 20 s
# (a quadratic parse took about two seconds for 300 KB).
{ printf '#warning '; for i in $(seq 100000); do printf 'x:1: error: '; done; echo; } > longdiag.c
start=$SECONDS
expect long-diagnostic 0 "[cpp.warning]" - -- --cpp=external longdiag.c
expect long-diagnostic-w 0 "" - -- --cpp=external -w longdiag.c
[ $((SECONDS - start)) -le 20 ] || { fail=1; echo "FAIL long-diagnostic: took $((SECONDS - start)) s"; }

# Many diagnostics in many presumed files cost time linear in their number:
# 40,000 warnings, each after a #line naming a new file, well within 10 s
# (indexing the file names for every diagnostic took about 20 s).
for i in $(seq 40000); do printf '#line 1 "f%d.c"\n#warning w\n' "$i"; done > manyfiles.c
start=$SECONDS
expect many-files-w 0 "" - -- --cpp=external -w manyfiles.c
expect many-files 0 "f40000.c:1:2: warning: #warning w" - -- --cpp=external manyfiles.c
[ $((SECONDS - start)) -le 10 ] || { fail=1; echo "FAIL many-files: took $((SECONDS - start)) s"; }

# A long line costs memory in proportion to its length: the frontend's own
# peak resident size (VmHWM, sampled while it runs) for a 16 MiB string
# literal, with a warning so that the diagnostics are located, stays below
# 200 MB with -E, and below 400 MB without, where the literal is also
# lexed, parsed (one shared element per source byte; about 130 MB) and its
# declaration elaborated, which turns the literal into its code units (one
# array element per unit, about 130 MB more; the array is allocated once,
# not grown, which had cost about 250 MB more). Decoding every line as a
# list of characters took over 400 MB, and allocating an element for each
# byte of the literal over 800 MB.
{ printf '#warning big\nconst char *s = "'; head -c 16777216 /dev/zero | tr '\0' a; printf '";\n'; } > big.c
for mode in -E run; do
  args=(big.c); want=0
  [ $mode = -E ] && args=(-E big.c)
  limit=200000; [ $mode = run ] && limit=400000
  "$BIN" "${args[@]}" > /dev/null 2> big-err.txt & pid=$!
  hwm=0
  while kill -0 $pid 2> /dev/null; do
    v=$(awk '/^VmHWM:/ { print $2 }' /proc/$pid/status 2> /dev/null) && [ -n "$v" ] && hwm=$v
    sleep 0.01
  done
  wait $pid; got=$?
  if [ $got = $want ] && grep -qF "big.c:1:2: warning: #warning big" big-err.txt && [ "$hwm" -gt 0 ] &&
      [ "$hwm" -lt "$limit" ]; then
    pass=$((pass+1)); else fail=1; echo "FAIL long-line memory $mode (exit $got, peak $hwm kB)"; cat big-err.txt; fi
done

# The printed command is exactly the one that --cpp=external runs: running it
# gives the same diagnostics as the frontend.
cmd=$("$BIN" --print-cpp-command needfoo.c)
if eval "$cmd" > /dev/null 2> direct.txt; then fail=1; echo "FAIL printed command succeeded"; fi
grep -q "FOO is not defined" direct.txt || { fail=1; echo "FAIL printed command output"; }

# The interpreter (docs/INTERP.md): outcomes and exit statuses.
printf 'int main(void) { return 7; }\n' > seven.c
expect run-exit 7 "" "observation 1: exit 7" -- --run seven.c
expect run-emit-run 7 "" "run: 1 observation from 1 run (complete)" -- --emit=run seven.c
printf 'int main(void) { int x = 2147483647; return x + 1; }\n' > ovf.c
expect run-ub 122 "" "observation 1: ub signed-overflow ovf.c:1:47" -- --run ovf.c
printf 'int f(int n) { return f(n + 1) + 1; }\nint main(void) { return f(0); }\n' > inf.c
expect run-depth 124 "" "out-of-fuel -- call depth limit of 50 reached" -- --run --max-depth 50 inf.c
printf 'int main(void) { for (;;) ; }\n' > spin.c
expect run-fuel 124 "" "out-of-fuel -- step budget of 1000 exhausted" -- --run --fuel 1000 spin.c
# A direct call of free costs the steps of any other call (the read of its
# argument and the conversion to void *, docs/INTERP.md, Pointers to dead
# objects): 22 steps for these two, one more than 21.
printf '#include <stdlib.h>\nint main(void) { int *p = 0; free(p); _Atomic(void *) q = 0; free(q); return 0; }\n' > freefuel.c
expect run-free-fuel 0 "" "observation 1: exit 0" -- --run --fuel 22 freefuel.c
expect run-free-fuel-short 124 "" "step budget of 21 exhausted" -- --run --fuel 21 freefuel.c
# A pointer comparison beside a call that frees none of what it points to:
# no choice of order (docs/INTERP.md, Pointers to dead objects), so one
# run, not one choice per iteration.
printf '#include <stdlib.h>\nstruct N { struct N *next; int v; };\nstatic int val(struct N *n) { return n->v; }\nint main(void) {\n  struct N *h = 0;\n  for (int i = 0; i < 50; i++) { struct N *n = malloc(sizeof *n); n->v = i; n->next = h; h = n; }\n  int s = 0;\n  for (struct N *p = h; p != 0; p = p->next) s += (p != 0) + val(p);\n  return s == 1275 ? 0 : 1;\n}\n' > heapcmp.c
expect run-ptr-use-no-choice 0 "" "run: 1 observation from 1 run (complete)" -- --run heapcmp.c
# Two units linked on a 1 MB stack, the main thread's own
# (LEAN_MAIN_USE_THREAD=0): a structure with a pointer to a structure
# defined after it, and a member of a prototype of 120000 parameters of
# the same pointer type, compared before that structure is (`Link.crossCompat`),
# whose pairs make a left spine 120000 deep, which the link must follow
# without a native stack frame per level (`Link.PairTree.addM`). On the
# first commit of #640 (the Codex review of #636): "Stack overflow
# detected", at 30000 parameters already.
python3 -I -c "
import sys
s = 'struct S { struct A *p; void (*m)(' + ', '.join(['struct A *'] * 120000) + '); };\nstruct A { int v; };\n'
open('wide-a.c', 'w').write(s + 'struct S s;\nint main(void) { return s.m != 0; }\n')
open('wide-b.c', 'w').write('struct X { char c; };\n' + s + 'extern struct S s;\nstruct S *ps = &s;\n')"
(ulimit -s 1024; LEAN_MAIN_USE_THREAD=0 timeout 120 "$BIN" --run wide-a.c wide-b.c > out.txt 2> err.txt); got=$?
if [ "$got" = 0 ] && grep -qF "observation 1: exit 0" out.txt; then pass=$((pass+1)); else
  fail=1; echo "FAIL link-wide-prototype-stack (exit $got)"; head -3 err.txt
fi
printf 'int getchar(void);\nint main(void) { return getchar(); }\n' > getc.c
expect run-unsupported 123 "" "unsupported external-call getc.c:2:32" -- --run getc.c
printf '#include <stdlib.h>\nint main(void) { abort(); }\n' > abrt.c
expect run-abort 125 "" "observation 1: abort" -- --run abrt.c
printf '#include <stdio.h>\nint f(void) { putchar(102); return 0; }\nint g(void) { putchar(103); return 0; }\nint main(void) { return f() + g(); }\n' > order.c
expect run-orders 121 "" "run: 2 observations from 2 runs (complete)" -- --run order.c
expect run-seed 0 "" "run: 1 observation from 1 run (seed 5)" -- --run --seed 5 order.c
expect run-bad-number 1 "needs a number [cli.bad-value]" - -- --run --fuel x seven.c
# Several translation units, linked (docs/INTERP.md, *Several translation
# units*): shared external objects and functions, each unit's own internal
# ones, a weak definition overridden; two strong definitions are an error.
printf 'int shared = 5;\nstatic int own = 1;\nint get_a(void) { return own; }\n__attribute__((weak)) int pick(void) { return 1; }\n' > tu_a.c
printf 'extern int shared;\nstatic int own = 20;\nint get_a(void);\nint pick(void) { return 300; }\nint main(void) { return shared + own + get_a() + pick(); }\n' > tu_b.c
printf 'int shared = 6;\n' > tu_dup.c
expect run-linked 70 "" "observation 1: exit 70" -- --run tu_a.c tu_b.c
expect run-linked-reversed 70 "" "observation 1: exit 70" -- --run tu_b.c tu_a.c
expect run-link-duplicate 1 "[link.error]" - -- --run tu_a.c tu_b.c tu_dup.c
expect run-link-one-file 1 "exactly one input file [cli.input-count]" - -- --emit=c tu_a.c tu_b.c
# One namespace for objects and functions: a strong definition of each is
# a duplicate.
printf 'int clash = 4;\n' > tu_obj.c
printf 'int clash(void) { return 1; }\nint main(void) { return 0; }\n' > tu_fn.c
expect run-link-object-function 1 "multiple definition of 'clash'" - -- --run tu_obj.c tu_fn.c
expect run-link-function-object 1 "multiple definition of 'clash'" - -- --run tu_fn.c tu_obj.c
# A structure `may_alias` in one unit and defined without it in another
# (#480): the linked entry is one, so not supported; an incomplete
# declaration of it does not count.
printf 'struct S { long a; };\nlong get(void *p) { return ((struct S *)p)->a; }\n' > tu_plain.c
printf 'struct __attribute__((may_alias)) S { long a; };\nlong get(void *);\nint main(void) { double d = 0; return (int)get(&d); }\n' > tu_ma.c
printf 'struct __attribute__((may_alias)) S { long a; };\nlong get2(void *p) { return ((struct S *)p)->a; }\nint main(void) { double d = 0; return (int)get2(&d); }\n' > tu_ma2.c
printf 'struct S;\nstruct S *none(void) { return 0; }\n' > tu_inc.c
expect run-link-may-alias 1 "'may_alias' in one unit and not in another" - -- --run tu_plain.c tu_ma.c
expect run-link-may-alias-incomplete 0 "" "observation 1: exit 0" -- --run tu_ma2.c tu_inc.c
# With a forward declaration in a third unit (#474): equal definitions with
# and without the attribute are still one entry, refused; different ones
# are two types, and the forward declaration's entry (linkedForward) is
# compatible with each without the attribute of either.
printf 'struct __attribute__((may_alias)) S { int a, b; };\nstruct S *none(void);\nint main(void) { double d = 0; return ((struct S *)&d)->a + (none() != 0); }\n' > tu_ma3.c
expect run-link-may-alias-forward 1 "'may_alias' in one unit and not in another" - -- --run tu_plain.c tu_inc.c tu_ma.c
expect run-link-may-alias-forward-two 0 "" "observation 1: exit 0" -- --run tu_plain.c tu_inc.c tu_ma3.c
# A use (C11 6.9p5) of an undefined external that folding drops from the
# AST is an undefined reference, alone and linked, in every dialect (GCC
# links it; docs/AST.md, *Used external identifiers*); with a definition,
# or as C23's exempt controlling expression, the program runs.
printf 'extern int missing;\nint x = 0 && &missing;\nint main(void) { return x; }\n' > use_fold.c
printf 'extern int missing;\nint main(void) { return _Generic(missing, int: 0); }\n' > use_generic.c
printf 'int missing = 1;\n' > use_def.c
for std in c11 c17 gnu11 gnu17 c23 gnu23; do
  expect run-use-folded-$std 1 "undefined reference to 'missing'" - -- -std=$std --run use_fold.c
done
expect run-use-folded-linked 1 "undefined reference to 'missing'" - -- --run use_fold.c tu_obj.c
expect run-use-folded-defined 0 "" "observation 1: exit 0" -- --run use_fold.c use_def.c
expect run-use-generic-c17 1 "undefined reference to 'missing'" - -- -std=c17 --run use_generic.c
expect run-use-generic-c23 0 "" "observation 1: exit 0" -- -std=c23 --run use_generic.c
# --erase-enums (docs/AST.md, *Erasing enumerated types*): the erased
# program, checked, for --emit=json, --emit=data and --run, linked units
# included; an enumerated type with underlying type bool stays, so that
# `e += p` still converts the pointer by testing it.
printf 'enum E { A, B = 7 };\nenum E get(void);\nint main(void) { enum E e = get(); return e; }\n' > ee_a.c
printf 'enum E { A, B = 7 };\nenum E get(void) { return B; }\n' > ee_b.c
printf 'enum E : _Bool { F, T };\nint x;\nint main(void) { enum E e = F; e += &x; return e; }\n' > ee_bool.c
expect erase-enums-json 0 "" '{"format":"cfrontend/ast"' -- --emit=json --erase-enums ee_b.c
expect erase-enums-linked 7 "" "observation 1: exit 7" -- --run --erase-enums ee_a.c ee_b.c
expect erase-enums-bool-json 0 - '{"format":"cfrontend/ast"' -- -std=gnu23 -fpermissive -w --emit=json --erase-enums ee_bool.c
expect erase-enums-bool-run 1 - "observation 1: exit 1" -- -std=gnu23 -fpermissive -w --run --erase-enums ee_bool.c
expect erase-enums-bool-linked 1 - "observation 1: exit 1" -- -std=gnu23 -fpermissive -w --run --erase-enums ee_bool.c tu_a.c
expect erase-enums-emit-c 1 "--erase-enums applies to --emit=json, --emit=json-roundtrip, --emit=data and --run only [cli.conflict]" - -- --emit=c --erase-enums ee_b.c
# The JSON outputs of several units (#585): the linked program, written,
# read back by --decode-json (and its checker) to the same bytes, and its
# round trip, with --erase-enums too; a link error is reported as for --run.
expect json-linked 0 "" - -- --emit=json -o linked.json tu_a.c tu_b.c
expect json-linked-decode 0 "" - -- --decode-json --emit=json -o linked2.json linked.json
cmp -s linked.json linked2.json && pass=$((pass+1)) || { fail=1; echo "FAIL json-linked-decode: not byte-identical"; }
grep -qF '"symbol":"own@1"' linked.json && pass=$((pass+1)) || { fail=1; echo "FAIL json-linked: not the linked program"; }
expect json-roundtrip-linked 0 "" "json round trip ok: " -- --emit=json-roundtrip tu_a.c tu_b.c
expect json-roundtrip-linked-erase 0 "" "json round trip ok: " -- --emit=json-roundtrip --erase-enums ee_a.c ee_b.c
expect json-roundtrip-erase 0 "" "json round trip ok: " -- --emit=json-roundtrip --erase-enums ee_b.c
expect json-link-duplicate 1 "[link.error]" - -- --emit=json tu_a.c tu_b.c tu_dup.c
# A linked program that is not well typed, as common symbols of one name
# and different types make it (C11 6.2.7p2; the ELF linker merges them):
# --run runs it, the JSON outputs refuse it (PLAN.md, Outputs: the decoded
# program passes the checker), but with --no-check.
printf 'int cs[2] __attribute__((common));\nint get(void);\nint main(void) { cs[1] = 4; return get(); }\n' > cs_a.c
printf 'int cs[6] __attribute__((common));\nint get(void) { return cs[1] + 1; }\n' > cs_b.c
expect run-linked-common-types 5 "" "observation 1: exit 5" -- --run cs_a.c cs_b.c
expect json-linked-incompatible 1 "[link.incompatible]" - -- --emit=json cs_a.c cs_b.c
expect json-roundtrip-linked-incompatible 1 "[link.incompatible]" - -- --emit=json-roundtrip cs_a.c cs_b.c
expect json-roundtrip-linked-erase-incompatible 1 "[link.incompatible]" - -- --emit=json-roundtrip --erase-enums cs_a.c cs_b.c
expect json-linked-incompatible-no-check 0 "" "json round trip ok: " -- --no-check --emit=json-roundtrip cs_a.c cs_b.c
# The output may not be any of the inputs (by name, symbolic or hard link).
cp tu_a.c tu_out.c; cp tu_a.c tu_out.orig; ln -s tu_out.c tu_out-sym.c; ln tu_out.c tu_out-hard.c
for o in tu_out.c tu_out-sym.c tu_out-hard.c; do
  expect "run-linked-output-is-input-$o" 1 "is the same as output file [cli.output-is-input]" - -- --run -o "$o" tu_b.c tu_out.c
  cmp -s tu_out.c tu_out.orig || { fail=1; echo "FAIL run-linked-output-is-input-$o: an input was overwritten"; cp tu_out.orig tu_out.c; }
done
# --time-phases times each unit's phases, the link and the run.
expect run-linked-time-phases 70 "phase link" "observation 1: exit 70" -- --time-phases --run tu_a.c tu_b.c
grep -c '^phase elaborate ' err.txt | grep -qx 2 && grep -q '^phase run ' err.txt && pass=$((pass+1)) ||
  { fail=1; echo "FAIL run-linked-time-phases: not every phase timed"; cat err.txt; }
# C23 forward declarations of an enumeration with a fixed underlying type,
# completed in the other unit, in both orders.
printf 'enum E : int;\nenum E get(void);\nint main(void) { enum E e = get(); return (int)e + (int)sizeof e; }\n' > tu_efwd.c
printf 'enum E : int { A = 5, B };\nenum E get(void) { return B; }\n' > tu_edef.c
expect run-linked-enum-fixed 10 "" "observation 1: exit 10" -- -std=c23 --run tu_efwd.c tu_edef.c
expect run-linked-enum-fixed-reversed 10 "" "observation 1: exit 10" -- -std=c23 --run tu_edef.c tu_efwd.c
# Compatibility across units is not transitive (#580): a struct S compatible
# with two others that are not compatible with each other
# (Composite.linkedCompatible), in each of the six orders of the units, run
# and, with --erase-enums, checked (tests/interp/multi/tag_nontransitive_calls).
NT="$ROOT/tests/interp/multi/tag_nontransitive_calls"
for o in "a b c" "a c b" "b a c" "b c a" "c a b" "c b a"; do
  read -r x y z <<< "$o"
  expect "run-linked-nontransitive-$x$y$z" 9 "" "observation 1: exit 9" -- --run "$NT/$x.c" "$NT/$y.c" "$NT/$z.c"
  expect "run-linked-nontransitive-$x$y$z-erased" 9 "" "observation 1: exit 9" -- --run --erase-enums "$NT/$x.c" "$NT/$y.c" "$NT/$z.c"
done

# -fpermissive (#45): a character array initialised from a longer string
# literal keeps the literal's first elements, with a warning, as GCC does;
# an old-style parameter that is named but not declared is an int, with a
# warning (GCC 13 warns in every dialect, GCC 14 and later need
# -fpermissive). Both are errors otherwise. The --emit=c output of such a
# program compiles with GCC, behaves the same (output and exit status), and
# elaborates again without a diagnostic.
cat > permissive.c <<'EOF'
extern int printf(const char *, ...);
char g[2] = "abc";
struct S { char a[3]; int x; } s = { "hello", 7 };
int f(a, b) char b; { return a + b; }
int main(void) {
  char l[4] = "abcdefg";
  char z[1] = "xy";
  printf("%c%c %c%c%c %d %c%c%c%c %c %d\n", g[0], g[1], s.a[0], s.a[1], s.a[2], s.x,
         l[0], l[1], l[2], l[3], z[0], f(40, 2));
  return 3;
}
EOF
expect permissive-off 1 "[init.string-too-long]" - -- permissive.c
expect permissive-knr-off 1 "[decl.implicit-int]" - -- permissive.c
expect permissive-strings 0 "warning: initializer-string for array is too long (truncated to 2 elements) [init.string-too-long]" - -- -fpermissive permissive.c
expect permissive-knr 0 "warning: type of 'a' defaults to 'int' [decl.implicit-int]" - -- -fpermissive permissive.c
expect permissive-run 3 - 'ab hel 7 abcd x 42' -- -fpermissive --run permissive.c
# The other implicit-int forms (no type specifier at all), likewise.
printf 'static x = 3;\nconst y = 4;\nf(void) { return x + y; }\nint main(void) { register z = 1; return f() + z; }\n' > implicit-int.c
expect implicit-int-off 1 "[decl.implicit-int]" - -- implicit-int.c
expect implicit-int-permissive 8 "warning: type specifier missing" "observation 1: exit 8" -- -fpermissive --run implicit-int.c
expect permissive-emit 0 - - -- -fpermissive -w --emit=c -o permissive-out.c permissive.c
expect permissive-reelab 0 "" - -- permissive-out.c
if command -v "${GCC:-gcc}" > /dev/null; then
  # GCC 14 and later need -fpermissive for the implicit int (older ones
  # ignore it for C).
  ok=0
  if "${GCC:-gcc}" -w -fpermissive permissive.c -o permissive-orig 2> /dev/null \
      && "${GCC:-gcc}" -w permissive-out.c -o permissive-emitted; then
    o1=$(./permissive-orig); s1=$?
    o2=$(./permissive-emitted); s2=$?
    want='ab hel 7 abcd x 42'
    [ "$o1" = "$want" ] && [ $s1 = 3 ] && [ "$o2" = "$want" ] && [ $s2 = 3 ] && ok=1
  fi
  if [ $ok = 1 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL permissive round trip: GCC's results differ (output and exit status)"; fi
fi
# C23 with -fpermissive (#425): an implicit declaration gives h the type
# int () without a prototype, as GCC 14 does, which C23 has no declarator
# for (`int h();` is `int h(void)` there). The --emit=c output makes the
# implicit declaration itself, in a `sizeof` at file scope, and names the
# type by a typedef of its `__typeof__`: elaborating it gives the same
# declarations (--emit=decls), it is a fixed point,
# and GCC compiles it in C23 with -fpermissive, the program behaving as
# the original. In
# permissive-c23-later.c the only function type without a prototype is
# that of `__typeof__ (h)`, h being declared later with a prototype, and the
# output's implicit declaration is of another function whose type is
# compatible with int (); in C17 the output keeps `int h();`.
printf 'int k(void) { return h(1, 2) + h(3); }\nint m(void) { h(1); __typeof__(h) *p = h; return p(1, 2) + p(); }\n' > permissive-c23.c
cat > permissive-c23-later.c <<'EOF'
extern int printf(const char *, ...);
int k(void) { (void)sizeof h(1, 2); __typeof__(h) *p = h; static __typeof__(h) *const q[2] = { h, h }; return p(20, 3) + q[1](33, 9); }
int h(int a, int b) { return a - b; }
int main(void) { int r = k(); printf("%d\n", r); return r; }
EOF
for c23 in permissive-c23 permissive-c23-later; do
  expect "$c23-emit" 0 - - -- -std=c23 -fpermissive -w --emit=c -o "$c23-out.c" "$c23.c"
  expect "$c23-typedef" 0 - ") __lcf_noproto;" -- -std=c23 -fpermissive -w --emit=c "$c23.c"
  expect "$c23-decls-orig" 0 - - -- -std=c23 -fpermissive -w --emit=decls -o "$c23-orig.decls" "$c23.c"
  expect "$c23-decls-out" 0 - - -- -std=c23 -fpermissive -w --emit=decls -o "$c23-out.decls" "$c23-out.c"
  expect "$c23-emit-again" 0 - - -- -std=c23 -fpermissive -w --emit=c -o "$c23-out2.c" "$c23-out.c"
  if cmp -s "$c23-orig.decls" "$c23-out.decls" && grep -q 'unprototyped fn() -> int' "$c23-out.decls"; then
    pass=$((pass+1))
  else fail=1; echo "FAIL $c23 round trip: the declarations differ"; diff "$c23-orig.decls" "$c23-out.decls" | head -10; fi
  # (The first line names the input file. In permissive-c23-later.c the
  # references to h in k have the type int () there, which is not the
  # output's type of h, with its prototype: they are printed through a cast
  # to it, `((__lcf_noproto *)h)`, as in C17 `((int (*)())h)`, #438.)
  if cmp -s <(tail -n +2 "$c23-out.c") <(tail -n +2 "$c23-out2.c"); then pass=$((pass+1))
  else fail=1; echo "FAIL $c23 round trip: not a fixed point"; diff "$c23-out.c" "$c23-out2.c" | head -10; fi
done
expect permissive-c23-run 41 - "observation 1: exit 41" -- -std=c23 -fpermissive -w --run permissive-c23-later.c
expect permissive-c17-keeps-parens 0 - "int h();" -- -std=c17 -fpermissive -w --emit=c permissive-c23.c
if command -v "${GCC:-gcc}" > /dev/null && [ "$("${GCC:-gcc}" -dumpversion | cut -d. -f1)" -ge 14 ]; then
  ok=0
  if "${GCC:-gcc}" -std=c2x -fpermissive -w -c permissive-c23-out.c -o permissive-c23-out.o 2> /dev/null \
      && "${GCC:-gcc}" -std=c2x -fpermissive -w permissive-c23-later.c -o permissive-c23-orig 2> /dev/null \
      && "${GCC:-gcc}" -std=c2x -fpermissive -w permissive-c23-later-out.c -o permissive-c23-emitted 2> /dev/null; then
    o1=$(./permissive-c23-orig); s1=$?
    o2=$(./permissive-c23-emitted); s2=$?
    [ "$o1" = 41 ] && [ $s1 = 41 ] && [ "$o2" = 41 ] && [ $s2 = 41 ] && ok=1
  fi
  if [ $ok = 1 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL permissive C23 round trip: GCC rejects the output, or its results differ"; fi
fi
# The witness of the typedef (#425 review): not a function GCC knows as a
# built-in (`__builtin_clz ()` would call the built-in); and when a member
# of a composite printed before the functions needs the typedef, the
# implicitly declared function's declaration comes with it, so the output
# is a fixed point. Without any function that can be the witness (h has an
# `__asm__` label, s is static), the output implicitly declares one of its
# own: it compiles and behaves as the original.
printf 'int __builtin_clz(unsigned);\nint k(void) { (void)sizeof h(1); __typeof__(h) *p = 0; return p != 0; }\nint h(int a) { return a; }\n' > permissive-c23-builtin.c
printf 'static void f(void) { (void)sizeof h(1); struct T { __typeof__(h) *fp; } t = { 0 }; (void)t; }\nvoid g(void) { f(); }\n' > permissive-c23-member.c
for c23 in permissive-c23-builtin permissive-c23-member; do
  expect "$c23-emit" 0 - - -- -std=c23 -fpermissive -w --emit=c -o "$c23-out.c" "$c23.c"
  expect "$c23-decls-orig" 0 - - -- -std=c23 -fpermissive -w --emit=decls -o "$c23-orig.decls" "$c23.c"
  expect "$c23-decls-out" 0 - - -- -std=c23 -fpermissive -w --emit=decls -o "$c23-out.decls" "$c23-out.c"
  expect "$c23-emit-again" 0 - - -- -std=c23 -fpermissive -w --emit=c -o "$c23-out2.c" "$c23-out.c"
  if cmp -s "$c23-orig.decls" "$c23-out.decls" && ! grep -q '__builtin_clz ()' "$c23-out.c" \
      && cmp -s <(tail -n +2 "$c23-out.c") <(tail -n +2 "$c23-out2.c"); then pass=$((pass+1))
  else fail=1; echo "FAIL $c23 round trip: declarations, witness or fixed point"; diff "$c23-out.c" "$c23-out2.c" | head -10; fi
done
cat > permissive-c23-own.c <<'EOF'
extern int printf(const char *, ...);
static int r;
static void s(void) { (void)sizeof h(1); __typeof__(h) *p = h; r = p(41); }
int h(int a) __asm__("hh");
int h(int a) { return a + 1; }
int main(void) { s(); printf("%d\n", r); return 0; }
EOF
expect permissive-c23-own-emit 0 - - -- -std=c23 -fpermissive -w --emit=c -o permissive-c23-own-out.c permissive-c23-own.c
expect permissive-c23-own-reelab 0 - "observation 1: exit 0" -- -std=c23 -fpermissive -w --run permissive-c23-own-out.c
if grep -q '^_Static_assert (sizeof (__lcf_noproto_fn ())' permissive-c23-own-out.c; then pass=$((pass+1))
else fail=1; echo "FAIL permissive-c23-own: the output does not declare its own witness"; fi
if command -v "${GCC:-gcc}" > /dev/null && [ "$("${GCC:-gcc}" -dumpversion | cut -d. -f1)" -ge 14 ]; then
  for c23 in permissive-c23-builtin permissive-c23-member; do
    if "${GCC:-gcc}" -std=c2x -fpermissive -w -c "$c23-out.c" -o "$c23-out.o" 2> /dev/null; then pass=$((pass+1))
    else fail=1; echo "FAIL $c23: GCC rejects the output"; fi
  done
  if "${GCC:-gcc}" -std=c2x -fpermissive -w permissive-c23-own-out.c -o permissive-c23-own-emitted 2> /dev/null \
      && [ "$(./permissive-c23-own-emitted)" = 42 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL permissive-c23-own: GCC rejects the output, or it does not print 42"; fi
fi
# -fpermissive (#78): an integer from a pointer without a cast is the
# pointer converted as by a cast, with a warning (GCC 14 and later need
# -fpermissive; older ones warn), and an escape out of range for its code
# unit keeps the unit's low bits, with a warning, as GCC does, also in #if
# (with either preprocessor, a warning in every mode). Both are errors in the
# elaborator otherwise. The --emit=c output spells the conversions as casts,
# so it compiles without -fpermissive (and with -Werror=int-conversion), and
# behaves as GCC's compilation of the original.
cat > permissive2.c <<'EOF'
extern int printf(const char *, ...);
#define NULL ((void *)0)
typedef int wchar_t;
typedef unsigned short char16_t;
typedef unsigned int char32_t;
int t[2] = {NULL, NULL};
static int g;
long gl = &g;
static int h(int x) { return x; }
static int r(void) { return NULL; }
static long rl(int *p) { return p; }
int nz = &*(int *)0;
__int128 big = (void *)-1;
int ca = '\x1234', cb = '\777', cc = '\x180', cd = 'a\x162';
int wa = L'\x123456789', wb = L'\x1ffffffff';
int ua = u'\x12345';
unsigned Ua = U'\x1ffffffff';
char s[] = "\x1234\777";
char16_t s16[] = u"\x12345";
char32_t s32[] = U"\x123456789";
wchar_t sw[] = L"\x1ffffffff";
int arr[10];
long xs[3] = {1, 2, 3};
int k;
struct S { long b : 40; unsigned c : 3; } ss[2];
struct __attribute__((packed)) P { char c; long x; } pk[2] = {{0, 1}, {0, 2}};
_Bool flag;
unsigned char uc = 3;
_Atomic long at = 1;
long ys[3] = {0, 2, 3};
long *qp = &ys[2];
static int idx(void) { return k++; }
static int *pick(void) { qp = &ys[1]; return arr; }
#if '\x1234' == 0x34 && '\x180' < 0 && u'\x12345' == 0x2345 && L'\x1ffffffff' == -1
int ifs = 1;
#else
int ifs = 0;
#endif
int main(void) {
  char *p = "x";
  int a = NULL;
  long b; b = p;
  unsigned char c = &g;
  int d = h(NULL);
  printf("%d %d %d %d %d %d %d %d %d %d %d %d\n", t[0], t[1], gl == (long)&g, r(), rl(&g) == (long)&g,
         a, b == (long)p, c == (unsigned char)(long)&g, d, ifs, nz, big == -1);
  printf("%x %x %x %x %x %x %x %x\n", (unsigned)ca, (unsigned)cb, (unsigned)cc, (unsigned)cd,
         (unsigned)wa, (unsigned)wb, (unsigned)ua, Ua);
  printf("%x %x %d %x %x %x %x\n", (unsigned char)s[0], (unsigned char)s[1], (int)sizeof s,
         (unsigned)s16[0], (unsigned)s16[1], (unsigned)s32[0], (unsigned)sw[0]);
  /* An integer += a pointer (#91): the pointer plus the integer, scaled,
     converted to the integer's type, in one read-modify-write: the left
     operand is evaluated once (idx() is called once each, and *qp is read
     and written through the same qp, whichever value pick() leaves), a
     packed member keeps its alignment, and an atomic one is atomic. */
  long x = 2;
  x += arr;
  long y = 1;
  y += (char *)arr;
  xs[idx()] += arr;
  ss[idx()].c += arr + 1;
  ss[0].b = 5;
  ss[0].b += arr;
  flag += arr;
  uc += arr;
  at += arr;
  int i = 0;
  pk[i++].x += arr;
  long z = 4;
  long v = (z += arr);
  *qp += pick();
  printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %ld\n", k, x == (long)(arr + 2), y == (long)arr + 1,
         xs[0] == (long)(arr + 1), ss[1].c == ((unsigned long)(arr + 1) & 7),
         ss[0].b == (long)((unsigned long)(arr + 5) << 24) >> 24, flag,
         uc == (unsigned char)(unsigned long)(arr + 3), at == (long)(arr + 1),
         pk[0].x == (long)(arr + 1), i, v == (long)(arr + 4) && z == v,
         (ys[2] == (long)(arr + 3)) + (ys[1] == (long)(arr + 2)), xs[1]);
  return 5;
}
EOF
want2='0 0 1 0 1 0 1 1 0 1 0 1
34 ffffffff ffffff80 6162 23456789 ffffffff 2345 ffffffff
34 ff 3 2345 0 23456789 ffffffff
2 1 1 1 1 1 1 1 1 1 1 1 1 2'
expect permissive2-off 1 "[conv.pointer-to-int]" - -- permissive2.c
expect permissive2-escape-off 1 "[const.escape-out-of-range]" - -- permissive2.c
expect permissive2-if-escape 1 "warning: escape sequence out of range for the character constant's type [cpp.if-escape]" - -- permissive2.c
expect permissive2-ptr 0 "warning: initialization makes an integer from a pointer without a cast [conv.pointer-to-int]" - -- -fpermissive permissive2.c
expect permissive2-escape 0 "warning: escape sequence out of range for the character constant's type (truncated) [const.escape-out-of-range]" - -- -fpermissive permissive2.c
# The severity and identifier of `x += p`, not the wording.
printf 'long f(int *p) { long x = 1; x += p; return x; }\n' > compound-off.c
expect permissive2-compound-off 1 "[conv.pointer-to-int]" - -- compound-off.c
grep -qE '^compound-off\.c:1:32: error: .*\[conv\.pointer-to-int\]$' err.txt \
  || { fail=1; echo "FAIL permissive2-compound-off: not an error [conv.pointer-to-int] at 1:32"; cat err.txt; }
expect permissive2-compound-on 0 "[conv.pointer-to-int]" - -- -fpermissive compound-off.c
grep -qE '^compound-off\.c:1:32: warning: .*\[conv\.pointer-to-int\]$' err.txt \
  || { fail=1; echo "FAIL permissive2-compound-on: not a warning [conv.pointer-to-int] at 1:32"; cat err.txt; }
# `xs[i++] += g()`: the operands are unsequenced, so g() may see i before
# or after the increment (two observations); `xs[i++] += arr + i` reads i
# unsequenced with its modification, which is undefined.
cat > compound-order.c <<'EOF'
extern int printf(const char *, ...);
int arr[10];
long xs[3];
int i;
static int *g(void) { return arr + i; }
int main(void) {
  xs[i++] += g();
  printf("%d\n", xs[0] == (long)arr);
  return 0;
}
EOF
# A left operand whose type is that of a wide bit-field (IntKind.bits),
# and such a bit-field: the conversion back is at that width.
cat > compound-bits.c <<'EOF'
extern int printf(const char *, ...);
int arr[10];
struct S { long b : 40; unsigned long u : 50; } s = {3, 2};
int main(void) {
  __typeof__(s.b + 0) v = 1;
  v += arr;
  __typeof__(s.u + 0) w = s.u;
  w += arr;
  s.u += arr;
  printf("%d %d %d %d\n", (int)sizeof v, v == (__typeof__(v))(long)(arr + 1), w == (__typeof__(w))(unsigned long)(arr + 2),
         s.u == (__typeof__(s.u + 0))(unsigned long)(arr + 2));
  return 0;
}
EOF
expect permissive2-compound-bits 0 - "8 1 1 1" -- -fpermissive -w --run compound-bits.c
if "${GCC:-gcc}" -w -fpermissive compound-bits.c -o compound-bits 2> /dev/null && [ "$(./compound-bits)" = "8 1 1 1" ]; then
  pass=$((pass+1)); else fail=1; echo "FAIL permissive2-compound-bits: GCC's result differs"; fi
expect permissive2-compound-orders 121 - "run: 2 observations" -- -fpermissive -w --run compound-order.c
printf 'int arr[10];\nlong xs[3];\nint main(void) { int i = 0; xs[i++] += arr + i; return 0; }\n' > compound-unseq.c
expect permissive2-compound-unseq 122 - "ub unsequenced" -- -fpermissive -w --run compound-unseq.c
expect permissive2-string 0 "warning: escape sequence out of range for the string's element type (truncated) [const.escape-out-of-range]" - -- -fpermissive permissive2.c
# The whole of the program's stdout, with each preprocessor; the external
# one is GCC (Clang's preprocessor rejects the out-of-range escapes in #if).
for c in internal external; do
  expect "permissive2-run-$c" 5 - "observation 1: exit 5" -- --cpp=$c --cc="${GCC:-gcc}" -w -fpermissive --run permissive2.c
  got2=$(sed -n '/^stdout [0-9]*$/,$p' out.txt | tail -n +2)
  if [ "$got2" = "$want2" ]; then pass=$((pass+1))
  else fail=1; echo "FAIL permissive2-stdout-$c:"; sed 's/^/  stdout: /' out.txt; fi
done
expect permissive2-emit 0 - - -- -fpermissive -w --emit=c -o permissive2-out.c permissive2.c
# The output prints `x += p` as written (with GCC's -Wint-conversion
# disabled), so it elaborates again with -fpermissive, and its only
# diagnostics are those warnings.
expect permissive2-reelab 0 "[conv.pointer-to-int]" - -- -fpermissive permissive2-out.c
grep -v '\[conv\.pointer-to-int\]$' err.txt | grep -q . \
  && { fail=1; echo "FAIL permissive2-reelab: other diagnostics"; cat err.txt; }
if command -v "${GCC:-gcc}" > /dev/null; then
  ok=0
  if "${GCC:-gcc}" -w -fpermissive permissive2.c -o permissive2-orig 2> /dev/null \
      && "${GCC:-gcc}" -Werror=int-conversion permissive2-out.c -o permissive2-emitted 2> /dev/null; then
    o1=$(./permissive2-orig); s1=$?
    o2=$(./permissive2-emitted); s2=$?
    [ "$o1" = "$want2" ] && [ $s1 = 5 ] && [ "$o2" = "$want2" ] && [ $s2 = 5 ] && ok=1
  fi
  if [ $ok = 1 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL permissive2 round trip: GCC's results differ (output and exit status)"; fi
fi
# An opaque structure bound to the definition its declarations connect it
# to, whatever the order of the units (tests/emitc/multi/opaque_choice).
OC="$ROOT/tests/emitc/multi/opaque_choice"
for ord in "a_other b_main c_impl" "c_impl b_main a_other" "b_main a_other c_impl" "b_main c_impl a_other"; do
  files=(); for u in $ord; do files+=("$OC/$u.c"); done
  expect "run-linked-opaque-$ord" 15 "" "observation 1: exit 15" -- --run "${files[@]}"
done

# Zero-initialised external definitions stay strong definitions in the
# --emit=c output (an initialiser, not a tentative definition, which is a
# common symbol under -fcommon, and which an alias cannot target there),
# in every dialect; internal ones may be printed without an initialiser.
cat > zero-defs.c <<'ZEOF'
int wide[2] = L"";
extern int wide_alias[2] __attribute__((alias("wide")));
unsigned u = 0;
double d = 0;
long *p = 0;
struct zs { int a; } z = {0};
static unsigned su;
unsigned *zf(void) { static unsigned k; return &k + su; }
ZEOF
for std in gnu17 c99 c11; do
  ok=0
  if "$BIN" -std=$std -w --emit=c zero-defs.c -o zero-defs-$std.c 2> err.txt &&
      "$BIN" -std=$std --emit=c zero-defs-$std.c -o zero-defs-$std.2.c 2>> err.txt && [ ! -s err.txt ] &&
      cmp -s zero-defs-$std.c zero-defs-$std.2.c &&
      "${GCC:-gcc}" -std=gnu17 -fcommon -c zero-defs-$std.c -o zero-defs.o 2>> err.txt; then
    syms=$("${NM:-nm}" zero-defs.o | awk '$3 ~ /^(wide|wide_alias|u|d|p|z)$/ { print $2 }' | sort | tr -d '\n')
    # Six strong definitions, none common (C).
    [ ${#syms} = 6 ] && [ "${syms//[BD]/}" = "" ] && ok=1
  fi
  if [ $ok = 1 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL zero-initialised external definitions ($std): not strong definitions under -fcommon"; cat err.txt; fi
done

# -fcommon (#419; docs/INTERFACE.md, *Tentative definitions*): two units
# that each define `int n;` link, as with GCC's -fcommon, and are a
# duplicate definition without it, as with GCC's default -fno-common.
printf 'int n;\nint get(void);\nint main(void) { n = 7; return get(); }\n' > fc-a.c
printf 'int n;\nint get(void) { return n; }\n' > fc-b.c
expect "-fcommon: two tentative definitions of n link" 7 "" "observation 1: exit 7" -- -fcommon --run fc-a.c fc-b.c
expect "-fno-common: two tentative definitions of n do not link" 1 "[link.error]" - -- --run fc-a.c fc-b.c
expect "-fno-common after -fcommon" 1 "[link.error]" - -- -fcommon -fno-common --run fc-a.c fc-b.c
# `retain` and `noinit`, which GCC's -fcommon gives a section of their own
# (an ordinary definition), are not supported with -fcommon (#419 review),
# and are still ignored, with a warning, without it.
printf 'int r __attribute__((retain));\n' > fc-retain.c
printf 'extern int r __attribute__((noinit));\nint r;\n' > fc-noinit.c
expect "-fcommon: retain on an object" 1 "[unsupported.attribute]" - -- -fcommon fc-retain.c
expect "-fcommon: noinit on an object" 1 "[unsupported.attribute]" - -- -fcommon fc-noinit.c
expect "-fno-common: retain ignored" 0 "[attr.ignored]" - -- fc-retain.c
# An alias of a tentative definition: an error with -fcommon, as GCC's
# assembler gives, unless the definition has nocommon.
printf 'int x;\nextern int y __attribute__((alias("x")));\n' > fc-alias.c
printf 'int x __attribute__((nocommon));\nextern int y __attribute__((alias("x")));\n' > fc-alias-nc.c
expect "-fcommon: an alias of a common symbol" 1 "[decl.alias-common]" - -- -fcommon fc-alias.c
expect "-fcommon: an alias of a nocommon definition" 0 "" - -- -fcommon fc-alias-nc.c
expect "-fno-common: an alias of a tentative definition" 0 "" - -- fc-alias.c
if command -v "${GCC:-gcc}" > /dev/null; then
  if "${GCC:-gcc}" -fcommon fc-a.c fc-b.c -o fc-ab 2> err.txt && { ./fc-ab; [ $? = 7 ]; } &&
      ! "${GCC:-gcc}" -fno-common fc-a.c fc-b.c -o fc-ab2 2> /dev/null; then pass=$((pass+1))
  else fail=1; echo "FAIL -fcommon: GCC does not link the two units with -fcommon only"; cat err.txt; fi
  # The --emit=c output under -fcommon has the frontend's common symbols
  # (and `nocommon` on the others it records), so compiled by GCC with
  # -fcommon or without it, it has the symbols, of the same types, that
  # GCC's -fcommon gives the original (tests/staticdata/fcommon.c, which
  # tests/staticdata/run.sh compares in full); and it is a fixed point.
  # (The global symbols: GCC names block-scope statics as it likes.)
  fcsyms() { "${NM:-nm}" "$1" | awk 'NF == 3 && $2 ~ /^[A-Z]$/ { print $2, $3 }' | sort; }
  FC="$ROOT/tests/staticdata/fcommon.c"
  ok=0
  if "$BIN" -w -fcommon --emit=c "$FC" -o fc-out.c 2> err.txt &&
      "$BIN" -w -fcommon --emit=c fc-out.c -o fc-out2.c 2>> err.txt && cmp -s fc-out.c fc-out2.c &&
      "${GCC:-gcc}" -std=gnu17 -w -fcommon -c "$FC" -o fc-orig.o 2>> err.txt &&
      "${GCC:-gcc}" -std=gnu17 -w -fcommon -c fc-out.c -o fc-out-c.o 2>> err.txt &&
      "${GCC:-gcc}" -std=gnu17 -w -fno-common -c fc-out.c -o fc-out-nc.o 2>> err.txt; then
    fcsyms fc-orig.o > fc-orig.syms; fcsyms fc-out-c.o > fc-out-c.syms; fcsyms fc-out-nc.o > fc-out-nc.syms
    grep -q '^C plain$' fc-orig.syms && grep -q '^B nocommon_one$' fc-orig.syms &&
      cmp -s fc-orig.syms fc-out-c.syms && cmp -s fc-orig.syms fc-out-nc.syms && ok=1
  fi
  if [ $ok = 1 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL -fcommon --emit=c: the symbols differ from GCC -fcommon's"; cat err.txt
    diff fc-orig.syms fc-out-c.syms | head -5; diff fc-orig.syms fc-out-nc.syms | head -5; fi
  # Without -fcommon, `nocommon` is printed too, so that GCC's -fcommon
  # leaves the definition strong, and a plain tentative definition is not
  # given `common`.
  printf 'int m __attribute__((nocommon));\nint p;\n' > fc-nc.c
  ok=0
  if "$BIN" --emit=c fc-nc.c -o fc-nc-out.c 2> err.txt && grep -q 'int m __attribute__((nocommon));' fc-nc-out.c &&
      ! grep -q 'common))' <(grep -v nocommon fc-nc-out.c) &&
      "${GCC:-gcc}" -std=gnu17 -fcommon -c fc-nc-out.c -o fc-nc.o 2>> err.txt; then
    [ "$(fcsyms fc-nc.o | tr '\n' ' ')" = "B m C p " ] && ok=1
  fi
  if [ $ok = 1 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL nocommon --emit=c: not printed, or not kept by GCC -fcommon"; cat err.txt; cat fc-nc-out.c; fi
fi

# --empty-params-as-void (#430, #460; docs/INTERFACE.md, *Empty parameter
# lists*): it only refuses. A function definition with an empty identifier
# list keeps its C17 type, without a prototype, and a call with arguments
# whose callee designates it (`f(1)`, `(f)(1)`, `(&f)(1)`, `(*f)(1)`),
# before or after the definition, is expr.call-args; a call through a
# pointer object is not. Advertised by the capability
# empty-ident-list-as-void (--capabilities).
expect "--capabilities" 0 "" "empty-ident-list-as-void" -- --capabilities
cat > ep-quake.c <<'EOF2'
typedef struct surf_s { struct surf_s *next; int spanstate; } surf_t;
surf_t surfaces[4];
void R_CleanupSpan ()
{
	surf_t	*surf;
	surf = surfaces[1].next;
	do { surf->spanstate = 0; surf = surf->next; } while (surf != &surfaces[1]);
}
void R_ScanEdges (void) { R_CleanupSpan (); }
static int drawn;
void R_SetupAndDrawSprite ()
{
	drawn++;
}
void R_DrawSprite (void) { R_SetupAndDrawSprite (); }
int main (void) { surfaces[1].next = &surfaces[1]; R_ScanEdges (); R_DrawSprite (); return drawn + 6; }
EOF2
# The type-sensitive constructs (#460): `void ()` is compatible with
# `void (int)` (C17 6.7.6.3p15), so these return what they return without
# the option, as GCC's -std=c17 -pedantic builds return (checked below).
printf 'void f() {}\nint main(void) { return _Generic(&f, void (*)(int): 1, default: 0); }\n' > ep-generic.c
printf 'void f() {}\nint main(void) { return __builtin_types_compatible_p(__typeof__(f), void (int)) + 2 * __builtin_types_compatible_p(__typeof__(&f), void (*)(int)); }\n' > ep-btc.c
printf 'void f() {}\nvoid g(int x) { (void)x; }\nint c;\nint main(void) { return _Generic(c ? f : g, void (*)(int): 1, default: 0) + 2 * _Generic(c ? &f : (void (*)())0, void (*)(void): 1, default: 0); }\n' > ep-cond.c
printf 'void f() {}\nvoid g(void) { f(1); (f)(2); (&f)(3); (*f)(4); }\n' > ep-args.c
printf 'void f();\nvoid g(void) { f(1); (f)(2); (&f)(3); (*f)(4); }\nvoid f() {}\n' > ep-args-before.c
printf 'void f();\nvoid g(void) { f(1, 2); }\n' > ep-decl.c
printf 'void f();\nvoid h(void) { f(); }\nvoid f() {}\nvoid g(void) { f(); }\nvoid f();\n' > ep-around.c
printf 'void f() {}\nvoid (*p)() = f;\nvoid h(void) { p(1); void (*q)() = &f; q(2, 3); (*q)(4); }\nint main(void) { return 5; }\n' > ep-ptr.c
expect "--empty-params-as-void: R_CleanupSpan keeps ()" 0 "" "function R_CleanupSpan: void ()," -- --empty-params-as-void ep-quake.c
expect "--empty-params-as-void: --run" 7 "" "observation 1: exit 7" -- --empty-params-as-void --run ep-quake.c
expect "--empty-params-as-void: _Generic" 1 "" "observation 1: exit 1" -- --empty-params-as-void --run ep-generic.c
expect "--empty-params-as-void: __builtin_types_compatible_p" 3 "" "observation 1: exit 3" -- --empty-params-as-void --run ep-btc.c
expect "--empty-params-as-void: ?: composite" 3 "" "observation 1: exit 3" -- --empty-params-as-void --run ep-cond.c
expect "--empty-params-as-void: a call through a pointer object" 5 "" "observation 1: exit 5" -- --empty-params-as-void --run ep-ptr.c
expect "--empty-params-as-void: calls with arguments after the definition" 1 "[expr.call-args]" - -- --empty-params-as-void ep-args.c
if [ "$(grep -c 'expr.call-args' err.txt)" = 4 ] && grep -q '^ep-args.c:2:43: .*\[expr.call-args\]' err.txt; then pass=$((pass+1))
else fail=1; echo "FAIL --empty-params-as-void: not four calls refused after the definition"; cat err.txt; fi
expect "--empty-params-as-void: calls with arguments before the definition" 1 "[expr.call-args]" - -- --empty-params-as-void ep-args-before.c
if [ "$(grep -c 'expr.call-args' err.txt)" = 4 ] && grep -q '^ep-args-before.c:2:17: .*\[expr.call-args\]' err.txt; then pass=$((pass+1))
else fail=1; echo "FAIL --empty-params-as-void: not four calls refused before the definition"; cat err.txt; fi
expect "--empty-params-as-void off: calls with arguments" 0 "" "function f: void ()," -- ep-args.c
expect "--empty-params-as-void off: calls with arguments before" 0 "" "function f: void ()," -- ep-args-before.c
expect "--empty-params-as-void: a declaration keeps ()" 0 "" "function f: void (), external linkage, no definition" -- --empty-params-as-void ep-decl.c
# Without calls with arguments, the output is byte-identical to that without
# the option, in every dialect (in C23 `()` is `(void)` either way, where
# the calls with arguments of ep-cond.c, ep-ptr.c and ep-decl.c are errors).
ok=1
for f in ep-quake.c ep-generic.c ep-btc.c ep-cond.c ep-around.c ep-ptr.c ep-decl.c; do
  stds="c17 gnu17"
  case $f in ep-cond.c|ep-ptr.c|ep-decl.c) ;; *) stds="$stds c23 gnu23" ;; esac
  for std in $stds; do
    for emit in json c; do
      "$BIN" -std=$std --emit=$emit "$f" > ep-off.out 2> err.txt &&
        "$BIN" -std=$std --empty-params-as-void --emit=$emit "$f" > ep-on.out 2>> err.txt &&
        cmp -s ep-off.out ep-on.out || { ok=0; echo "  differs: $f -std=$std --emit=$emit"; }
    done
  done
done
if [ $ok = 1 ]; then pass=$((pass+1)); else fail=1; echo "FAIL --empty-params-as-void changes a program"; cat err.txt; fi
if command -v "${GCC:-gcc}" > /dev/null; then
  # GCC's -std=c17 -pedantic agrees (#460).
  ok=1
  for x in generic:1 btc:3 cond:3 ptr:5; do
    "${GCC:-gcc}" -std=c17 -pedantic -o ep-gcc.bin "ep-${x%%:*}.c" 2>> err.txt || ok=0
    ./ep-gcc.bin; [ $? = "${x##*:}" ] || { ok=0; echo "  GCC: ep-${x%%:*}.c"; }
  done
  if [ $ok = 1 ]; then pass=$((pass+1)); else fail=1; echo "FAIL --empty-params-as-void: GCC disagrees"; cat err.txt; fi
fi
# The references between an earlier `void f();` and a `(void)` definition
# have the `()` type, and --emit=c, which declares f with its prototype
# before them, prints them through a cast to it (#438): the output
# elaborates, GCC accepts it, and it is a fixed point. (With a `()`
# definition and --empty-params-as-void, the calls with arguments are
# refused, #460: ep-args-before.c above.)
printf 'void f();\nvoid (*gp)() = f;\nvoid h(void) { f(3); (&f)(4); void (*p)() = f; p(5); }\nvoid f(void) {}\nvoid g(void) { f(); }\n' > ep-refs.c
ok=0
if "$BIN" --emit=c ep-refs.c -o ep-refs-out.c 2> err.txt &&
    "$BIN" --emit=c ep-refs-out.c -o ep-refs-out2.c 2>> err.txt && cmp -s ep-refs-out.c ep-refs-out2.c &&
    grep -q '((void (\*)())f)(3);' ep-refs-out.c && grep -q 'p = ((void (\*)())f);' ep-refs-out.c; then ok=1; fi
if [ $ok = 1 ] && command -v "${GCC:-gcc}" > /dev/null; then
  "${GCC:-gcc}" -std=gnu17 -pedantic-errors -fsyntax-only ep-refs-out.c 2>> err.txt || ok=0
fi
if [ $ok = 1 ]; then pass=$((pass+1)); else fail=1; echo "FAIL --empty-params-as-void --emit=c: references before the definition"; cat err.txt; cat ep-refs-out.c; fi
# Codex review of #445/#438: --emit=decls leaves out only the conversions of
# a function to a pointer type that adds nothing to its own (their
# composite is the function's type): casts of `int (*f(void))[]` to `[3]`
# and to `[4]` set different strides and are listed apart. And a reference
# whose type has `_Atomic(int (*)[*])`, which GCC does not take in a cast,
# is printed without one: the output compiles with -Werror.
printf 'int (*f(void))[];\nint *a(void) { return *(((void)0, (int (*(*)(void))[3])f)() + 1); }\n' > rf-3.c
printf 'int (*f(void))[];\nint *a(void) { return *(((void)0, (int (*(*)(void))[4])f)() + 1); }\n' > rf-4.c
printf 'void f(int n, _Atomic(int (*)[n]) *);\nvoid g(void) { (void)&f; }\nvoid f(int n, _Atomic(int (*)[3]) *p) {}\n' > rf-atomic.c
ok=0
if "$BIN" --emit=decls rf-3.c > rf-3.decls 2> err.txt && "$BIN" --emit=decls rf-4.c > rf-4.decls 2>> err.txt &&
    ! cmp -s rf-3.decls rf-4.decls &&
    "$BIN" -std=c17 --emit=c rf-atomic.c -o rf-atomic-out.c 2>> err.txt &&
    "$BIN" -std=c17 --emit=c rf-atomic-out.c -o rf-atomic-out2.c 2>> err.txt && cmp -s rf-atomic-out.c rf-atomic-out2.c; then ok=1; fi
if [ $ok = 1 ] && command -v "${GCC:-gcc}" > /dev/null; then
  "${GCC:-gcc}" -std=gnu17 -Werror -fsyntax-only rf-atomic-out.c 2>> err.txt || ok=0
fi
if [ $ok = 1 ]; then pass=$((pass+1)); else fail=1; echo "FAIL --emit=c/--emit=decls: conversions of function references"; cat err.txt; fi

# `#pragma STDC FENV_ACCESS ON` through --emit=c (docs/AST.md, *The
# floating-point environment*): with constant operands, which GCC folds even
# with -frounding-math, the output (its constants read from volatile
# objects, each definition compiled with rounding-math and without
# optimisation) computes what the interpreter does, at -O2 as at -O0, in
# every rounding mode; and it is a fixed point.
cat > fenv.c <<'FEOF'
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
static double third(void) { return 1.0 / 3.0; }
static float narrow(void) { return (float)0.1 + (float)-0.1 + (float)0.1; }
static double big(void) { return (double)9007199254740993LL + (double)(9007199254740992LL + 3); }
/* A discarded operation, and one GCC could fold away, still raise. */
static int discarded(void) {
  volatile double a = 1.0, b = 3.0;
  feclearexcept(FE_ALL_EXCEPT);
  a / b;
  int r = fetestexcept(FE_INEXACT) != 0;
  feclearexcept(FE_ALL_EXCEPT);
  r += (int)(a / b) * 0;
  return r + 2 * (fetestexcept(FE_INEXACT) != 0);
}
static double zero(void) { return 1.0 - 1.0; }
static double inf(void) { return __builtin_inf() - 1.0; }
#pragma STDC FENV_ACCESS OFF
static double mixed(double a) {
  double t = a * 2.0;
  {
#pragma STDC FENV_ACCESS ON
    t = t / 3.0;
  }
  return t + ({ _Pragma("STDC FENV_ACCESS ON") a / 7.0; });
}
int main(void) {
  int modes[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
  for (int i = 0; i < 4; i++) {
    fesetround(modes[i]);
    double t = third(), b = big(), z = zero(), f = inf();
    float n = narrow();
    fesetround(FE_TONEAREST);
    printf("%a %a %a %a %a\n", t, (double)n, b, z, f);
  }
  feclearexcept(FE_ALL_EXCEPT);
  double q = third();
  printf("%d %a %a\n", fetestexcept(FE_INEXACT) != 0, q, mixed(1.0));
  int d = discarded();
  printf("%d\n", d);
  return d;
}
FEOF
if command -v "${GCC:-gcc}" > /dev/null; then
  ok=0
  # (The exit status and the stdout of the one observation, both compared.)
  # (`--run` exits with the program's status, 3.)
  "$BIN" -w --run fenv.c > fenv-run.txt 2> err.txt; rs=$?
  if [ $rs = 3 ] && grep -q '^observation 1: exit 3$' fenv-run.txt &&
      ! grep -q '^observation 2:' fenv-run.txt &&
      "$BIN" -w --emit=c fenv.c -o fenv-out.c 2>> err.txt && "$BIN" --emit=c fenv-out.c -o fenv-out2.c 2>> err.txt &&
      [ ! -s err.txt ] && cmp -s fenv-out.c fenv-out2.c; then
    want=$(sed -n '/^stdout [0-9]*$/,$p' fenv-run.txt | tail -n +2)
    ok=1
    for o in -O0 -O2; do
      if ! "${GCC:-gcc}" $o -w fenv-out.c -o fenv-emitted -lm 2>> err.txt; then ok=0; continue; fi
      got=$(./fenv-emitted); st=$?
      if [ "$got" != "$want" ] || [ $st != 3 ]; then ok=0; echo "the output at $o exits $st, prints: $got" >> err.txt; fi
    done
  fi
  if [ $ok = 1 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL FENV_ACCESS through --emit=c"; cat err.txt; fi
fi

# A pragma's U+0001 characters (its text is printed as it is) survive the
# --emit=c round trip of a program with generated type names (#258), whose
# placeholders are delimited by U+0001: the output keeps them, elaborates to
# the same declarations and bodies, and is a fixed point.
{ printf 'typedef int T0;\n'
  for i in 1 2 3 4 5 6 7 8 9 10 11; do printf 'typedef T%d (*T%d)(T%d);\n' $((i - 1)) $i $((i - 1)); done
  printf 'T11 g;\nvoid f(void) {\n#pragma foo "a\001b\001c"\n}\n#pragma bar "x\001y"\n'; } > ctl-pragma.c
ok=1; : > err.txt
"$BIN" -w --emit=c ctl-pragma.c > ctl-out.c 2>> err.txt || ok=0
grep -q '__lcf_t1' ctl-out.c || { ok=0; echo "no generated type names" >> err.txt; }
[ "$(grep -c "$(printf '\001')" ctl-out.c)" = 2 ] || { ok=0; echo "the U+0001 lines are not kept" >> err.txt; }
"$BIN" -w --emit=decls ctl-pragma.c > ctl-a.txt 2>> err.txt || ok=0
"$BIN" -w --emit=decls ctl-out.c > ctl-b.txt 2>> err.txt || ok=0
cmp -s ctl-a.txt ctl-b.txt || { ok=0; echo "--emit=decls differs after the round trip" >> err.txt; }
"$BIN" -w --emit=c ctl-out.c 2>> err.txt | cmp -s - ctl-out.c || { ok=0; echo "not a fixed point" >> err.txt; }
if [ $ok = 1 ]; then pass=$((pass+1))
else fail=1; echo "FAIL pragma U+0001 with generated type names"; cat -v err.txt; fi

# The noreturn GCC applies (#379): in each file of tests/cli/noreturn, the
# functions nr_* and those its `noreturn:` line names are noreturn in the
# summary, and nr_* and those its `returning:` line names are not; GCC
# agrees (`__builtin_has_attribute`), from GCC 14, the reference compiler
# (before it, GCC lacks some of the attributes' rules and C23 forms; the
# comparison is skipped, and said so).
nrmajor=$("${GCC:-gcc}" -dumpversion | cut -d. -f1)
[ "$nrmajor" -ge 14 ] || echo "noreturn: not compared with GCC $nrmajor (before 14)"
for nf in "$ROOT"/tests/cli/noreturn/*.c; do
  std=$(sed -n '1s|.*-std=\([a-z0-9]*\).*|\1|p' "$nf")
  ok=1; : > err.txt
  "$BIN" -std="$std" -w --emit=summary "$nf" > nr-out.txt 2>> err.txt || ok=0
  nrs="$(grep -oE '\bnr_[a-z0-9_]+\b' "$nf" | sort -u) $(sed -n 's|^/\* noreturn:\(.*\)\*/$|\1|p' "$nf")"
  rts="$(grep -oE '\brt_[a-z0-9_]+\b' "$nf" | sort -u) $(sed -n 's|^/\* returning:\(.*\)\*/$|\1|p' "$nf")"
  cp "$nf" nr-gcc.c
  for n in $nrs; do
    grep -qE "^function $n: .*, noreturn\$" nr-out.txt || { ok=0; echo "$n is not noreturn" >> err.txt; }
    printf '_Static_assert(__builtin_has_attribute(%s, noreturn), "%s");\n' "$n" "$n" >> nr-gcc.c
  done
  for n in $rts; do
    grep -qE "^function $n: " nr-out.txt && ! grep -qE "^function $n: .*, noreturn\$" nr-out.txt \
      || { ok=0; echo "$n is noreturn, or not declared" >> err.txt; }
    printf '_Static_assert(!__builtin_has_attribute(%s, noreturn), "%s");\n' "$n" "$n" >> nr-gcc.c
  done
  gstd=$std; case $std in c23) gstd=c2x ;; gnu23) gstd=gnu2x ;; esac
  if [ "$nrmajor" -ge 14 ]; then
    "${GCC:-gcc}" -std="$gstd" -w -fsyntax-only nr-gcc.c 2>> err.txt || { ok=0; echo "GCC disagrees" >> err.txt; }
  fi
  if [ $ok = 1 ]; then pass=$((pass+1))
  else fail=1; echo "FAIL noreturn $(basename "$nf")"; cat err.txt; fi
done

# Warning options (#473; docs/INTERFACE.md, *Warning options*): -Werror=NAME,
# -Wno-error=NAME, -WNAME and -Wno-NAME, processed in order as GCC 14
# processes them (black-box tests of gcc14-gcc; the exit statuses below,
# but those of the refusals, are GCC 14's for the same programs and
# options), for the warning names
# --warning-names lists; GCC's other names are refused
# (option.unsupported-warning), names GCC does not know are errors as in GCC
# (option.unknown-warning).
# wexpect <name> <exit> <stderr: "" none, ID one of whose diagnostics, or -> <file> options...
wexpect() {
  local name=$1 code=$2 err=$3 file=$4; shift 4
  expect "warning options: $name" "$code" "$err" - -- "$@" "$file"
}
printf 'int *p = 5;\n' > w-ic.c
printf 'int *q; long n = 0; void f(void) { n = q; }\n' > w-ic2.c
printf 'int g(void) { return h(); }\n' > w-ifd.c
printf 'static x = 1;\n' > w-ii.c
printf 'int *p; double *d; void f(void) { d = p; }\n' > w-ipt.c
printf 'void f(unsigned char *);\nvoid g(char *p) { unsigned char *q = p; f(p); }\n' > w-ps.c
printf 'int *p; unsigned *q; void f(void) { q = p; }\n' > w-ps2.c
cat > w-dep.c <<'EOF2'
typedef int T __attribute__((deprecated("use int")));
struct __attribute__((deprecated)) S { int a; int b __attribute__((deprecated)); };
enum { OLD __attribute__((deprecated)) = 1, NEW };
__attribute__((deprecated)) int v;
int f(void) __attribute__((deprecated));
T t;
int g(struct S *s) { return v + f() + s->b + OLD + (int)sizeof v; }
EOF2
# The default errors, with and without -fpermissive, and the order of the
# options: -Werror=NAME enables NAME, -Wno-NAME keeps the classification,
# the last of -Werror=NAME and -Wno-error=NAME wins, either overrides
# -fpermissive in any order.
wexpect "int-conversion" 1 "[conv.int-to-pointer]" w-ic.c
wexpect "pointer to long" 1 "[conv.pointer-to-int]" w-ic2.c
wexpect "-fpermissive" 0 "warning: " w-ic.c -fpermissive
wexpect "-fpermissive -Werror=" 1 "error: " w-ic.c -fpermissive -Werror=int-conversion
wexpect "-Werror= -fpermissive" 1 "error: " w-ic.c -Werror=int-conversion -fpermissive
wexpect "-Wno-error= -fpermissive" 0 "warning: " w-ic.c -Wno-error=int-conversion
wexpect "-Wno-error= then -fpermissive" 0 "warning: " w-ic.c -Wno-error=int-conversion -fpermissive
wexpect "-Wno-NAME" 0 "" w-ic.c -Wno-int-conversion
wexpect "-Wno-NAME -Werror=NAME" 1 "error: " w-ic.c -Wno-int-conversion -Werror=int-conversion
wexpect "-Werror=NAME -Wno-NAME" 0 "" w-ic.c -Werror=int-conversion -Wno-int-conversion
wexpect "-Werror=NAME -Wno-NAME -WNAME" 1 "error: " w-ic.c -fpermissive -Werror=int-conversion -Wno-int-conversion -Wint-conversion
wexpect "-Werror=NAME -Wno-error=NAME" 0 "warning: " w-ic.c -Werror=int-conversion -Wno-error=int-conversion
wexpect "-Wno-error=NAME -Werror=NAME" 1 "error: " w-ic.c -fpermissive -Wno-error=int-conversion -Werror=int-conversion
wexpect "-Wno-error=NAME does not enable" 0 "" w-ic.c -Wno-int-conversion -Wno-error=int-conversion
wexpect "-Wno-NAME -WNAME" 1 "error: " w-ic.c -Wno-int-conversion -Wint-conversion
# -w suppresses warnings, not errors: a default error stays one unless
# -fpermissive or -Wno-error=NAME makes it a warning.
wexpect "-w" 1 "error: " w-ic.c -w
wexpect "-w -fpermissive" 0 "" w-ic.c -w -fpermissive
wexpect "-w -fpermissive -Werror=" 0 "" w-ic.c -w -fpermissive -Werror=int-conversion
wexpect "-w -Wno-error=" 0 "" w-ic.c -w -Wno-error=int-conversion
wexpect "-w -Werror=pointer-sign" 0 "" w-ps.c -w -Werror=pointer-sign
wexpect "-w -Werror=deprecated-declarations" 0 "" w-dep.c -w -Werror=deprecated-declarations
wexpect "implicit-function-declaration" 1 "[decl.implicit-function]" w-ifd.c
wexpect "implicit-function-declaration -fpermissive" 0 "warning: " w-ifd.c -fpermissive
wexpect "-Wno-implicit-function-declaration -fpermissive" 0 "" w-ifd.c -Wno-implicit-function-declaration -fpermissive
wexpect "-Wno-error=implicit-function-declaration" 0 "warning: " w-ifd.c -Wno-error=implicit-function-declaration
wexpect "-Werror-implicit-function-declaration" 1 "error: " w-ifd.c -fpermissive -Werror-implicit-function-declaration
wexpect "implicit-int" 1 "[decl.implicit-int]" w-ii.c
wexpect "-Wno-error=implicit-int" 0 "warning: " w-ii.c -Wno-error=implicit-int
wexpect "-fpermissive -Werror=implicit-int" 1 "error: " w-ii.c -fpermissive -Werror=implicit-int
wexpect "incompatible-pointer-types" 1 "[conv.incompatible-pointer]" w-ipt.c
wexpect "-Wno-error=incompatible-pointer-types" 0 "warning: " w-ipt.c -Wno-error=incompatible-pointer-types
wexpect "-Wno-incompatible-pointer-types" 0 "" w-ipt.c -Wno-incompatible-pointer-types
# pointer-sign: the frontend warns by default (GCC 14 does not, without
# -Wall or -Wpedantic); -Werror=pointer-sign makes it an error, also for a
# conversion between pointers to integer types of different signedness,
# which the frontend rejects by default where GCC 14 accepts it silently.
wexpect "pointer-sign" 0 "[conv.char-pointer-sign]" w-ps.c
wexpect "-Werror=pointer-sign" 1 "error: " w-ps.c -Werror=pointer-sign
wexpect "-Werror=pointer-sign -Wno-error=pointer-sign" 0 "warning: " w-ps.c -Werror=pointer-sign -Wno-error=pointer-sign
wexpect "-Wno-pointer-sign" 0 "" w-ps.c -Wno-pointer-sign
wexpect "int * to unsigned * -Werror=pointer-sign" 1 "error: " w-ps2.c -Wno-error=incompatible-pointer-types -Werror=pointer-sign
# deprecated-declarations: a warning by default, at each use.
wexpect "deprecated-declarations" 0 "[warn.deprecated]" w-dep.c
[ "$("$BIN" w-dep.c 2>&1 | grep -c 'warning: .*\[warn.deprecated\]')" = 7 ] && pass=$((pass+1)) \
  || { fail=1; echo "FAIL warning options: deprecated-declarations: not GCC 14's 7 warnings"; "$BIN" w-dep.c; }
wexpect "-Werror=deprecated-declarations" 1 "error: 'v' is deprecated [warn.deprecated]" w-dep.c -Werror=deprecated-declarations
wexpect "-Wno-deprecated-declarations" 0 "" w-dep.c -Wno-deprecated-declarations
wexpect "-Wno-deprecated-declarations -Werror=" 1 "error: " w-dep.c -Wno-deprecated-declarations -Werror=deprecated-declarations
# A deprecated pointer declarator, which the frontend does not model, is
# not supported where its use would be an error; nor is #pragma GCC
# diagnostic error for a listed name.
printf 'int * __attribute__((deprecated)) p;\n__typeof__(p) q;\n' > w-dep-ptr.c
wexpect "deprecated pointer" 0 "[attr.ignored]" w-dep-ptr.c
wexpect "deprecated pointer -Werror=" 1 "[unsupported.attribute]" w-dep-ptr.c -Werror=deprecated-declarations
printf '#pragma GCC diagnostic error "-Wdeprecated-declarations"\nint x;\n' > w-pragma.c
wexpect "#pragma GCC diagnostic error" 1 "[unsupported.pragma]" w-pragma.c
printf '#pragma GCC diagnostic error "-Wpadded"\n#pragma GCC diagnostic ignored "-Wint-conversion"\nint x;\n' > w-pragma2.c
wexpect "other #pragma GCC diagnostic" 0 "" w-pragma2.c
# Refusals: GCC's other warning names, with -Werror=, or with -W when they
# take a value the frontend cannot check; names GCC does not know.
wexpect "-Werror=foo" 1 "[option.unknown-warning]" decl.c -Werror=foo
wexpect "-Wno-error=foo" 1 "[option.unknown-warning]" decl.c -Wno-error=foo
wexpect "-Wfoo" 1 "[option.unknown-warning]" decl.c -Wfoo
wexpect "-Wno-foo" 0 "" decl.c -Wno-foo
wexpect "-Werror=" 1 "[option.unknown-warning]" decl.c -Werror=
wexpect "clang's -Werror=unknown-warning-option" 1 "[option.unknown-warning]" decl.c -Werror=unknown-warning-option
wexpect "-Werror=format" 1 "[option.unsupported-warning]" decl.c -Werror=format
wexpect "-Werror=format=2" 1 "[option.unsupported-warning]" decl.c -Werror=format=2
wexpect "-Werror" 1 "[option.unsupported-warning]" decl.c -Werror
wexpect "-pedantic-errors" 1 "[option.unsupported-warning]" decl.c -pedantic-errors
wexpect "-Wno-error" 0 "" decl.c -Wno-error
wexpect "-Werror=abi-tag (C++ only)" 0 "" decl.c -Werror=abi-tag
wexpect "-Wall -Wextra -W" 0 "" decl.c -Wall -Wextra -W
wexpect "-Wformat=2" 0 "" decl.c -Wformat=2
wexpect "-Wformat=9" 1 "[option.unknown-warning]" decl.c -Wformat=9
wexpect "-Wlarger-than=1kB" 1 "[option.unsupported-warning]" decl.c -Wlarger-than=1kB
wexpect "-Wno-all" 1 "[option.unsupported-warning]" decl.c -Wno-all
wexpect "-Wno-return-mismatch" 1 "[option.unsupported-warning]" decl.c -Wno-return-mismatch
wexpect "-Wsystem-headers" 1 "[option.unsupported-warning]" decl.c -Wsystem-headers
wexpect "-Wno-error=format=" 0 "" decl.c -Wno-error=format=
# The cases of the Codex review of #473, each with GCC 14's exit status.
printf 'int *p; double *d; void f(int c) { (void)(c ? p : d); }\n' > w-cond.c
wexpect "conditional pointer mismatch" 1 "[conv.incompatible-pointer]" w-cond.c
wexpect "conditional pointer mismatch -fpermissive" 0 "warning: " w-cond.c -fpermissive
wexpect "conditional pointer mismatch -fpermissive -w -Werror=" 0 "" w-cond.c -fpermissive -w -Werror=incompatible-pointer-types
printf 'float f; int *p; void g(int c) { (void)(c ? f : p); }\n' > w-cond-float.c
wexpect "conditional float and pointer -Wno-int-conversion" 1 "[expr.cond]" w-cond-float.c -Wno-int-conversion
printf '_Atomic(int) *a; _Atomic(unsigned) *b; void h(void) { b = a; }\n' > w-ps-atomic.c
wexpect "atomic int * to atomic unsigned * -Werror=pointer-sign" 1 "error: " w-ps-atomic.c -Wno-incompatible-pointer-types -Werror=pointer-sign
printf 'int f1(int x __attribute__((deprecated))) { return x; }\nint f2(void) { int x = 2; return x; }\n' > w-dep-local.c
[ "$("$BIN" w-dep-local.c 2>&1 | grep -c 'warn.deprecated')" = 1 ] && pass=$((pass+1)) \
  || { fail=1; echo "FAIL warning options: a deprecated parameter's name in a later function"; "$BIN" w-dep-local.c; }
printf 'void f(int n __attribute__((deprecated)), int a[n]);\n' > w-dep-bound.c
wexpect "deprecated parameter in a later bound" 1 "[warn.deprecated]" w-dep-bound.c -Werror=deprecated-declarations
printf 'int f(enum { E __attribute__((deprecated)) = 1 } a) { return E + a; }\n' > w-dep-penum.c
wexpect "deprecated enumerator of a parameter list in the body" 1 "[warn.deprecated]" w-dep-penum.c -Werror=deprecated-declarations
printf 'void *alloca(__SIZE_TYPE__) __attribute__((deprecated));\nvoid g(void) { char *p = alloca(1); (void)p; }\n' > w-dep-alloca.c
wexpect "deprecated alloca" 1 "[warn.deprecated]" w-dep-alloca.c -Werror=deprecated-declarations
printf 'struct S { struct __attribute__((deprecated)) { int x; }; int y; };\n' > w-dep-anon.c
wexpect "deprecated anonymous member type" 1 "[warn.deprecated]" w-dep-anon.c -Werror=deprecated-declarations
wexpect "deprecated pointer -w -Werror=" 0 "" w-dep-ptr.c -w -Werror=deprecated-declarations
printf '#pragma GCC diagnostic error "-Wdeprecated-" "declarations"\nint x;\n' > w-pragma3.c
wexpect "#pragma GCC diagnostic error, adjacent strings" 1 "[unsupported.pragma]" w-pragma3.c
wexpect "-Wno-" 1 "[option.unknown-warning]" decl.c -Wno-
printf '#warning hi\n' > w-cpp.c
wexpect "-E -Werror=cpp" 1 "[option.unsupported-warning]" w-cpp.c -E -Werror=cpp
wexpect "-E -Werror=unknown-warning-option" 1 "[option.unknown-warning]" decl.c -E -Werror=unknown-warning-option
expect "--warning-names" 0 "" "pointer-sign conv.char-pointer-sign conv.incompatible-pointer" -- --warning-names
expect "--warning-names: deprecated-declarations" 0 "" "deprecated-declarations warn.deprecated" -- --warning-names
expect "--capabilities: warning-options" 0 "" "warning-options" -- --capabilities

# Usage errors under --diagnostics=json (#585; docs/INTERFACE.md,
# Diagnostics): each a JSON diagnostic with its identifier, severity
# `error`, no range and its notes, valid against the schema, with the exit
# status of the text form; --diagnostics=json takes effect wherever it is
# (after the error too), but not as the value of an option (-o).
jexpect() {  # jexpect NAME ID ARGS...: exit 1, one line, the diagnostic ID
  local name=$1 id=$2; shift 2
  expect "json-$name" 1 "\"id\":\"$id\"" - -- "$@"
  if [ "$(wc -l < err.txt)" = 1 ] && python3 -I -c '
import json, sys
d = json.loads(open("err.txt").read())
ok = d["id"] == sys.argv[1] and d["severity"] == "error" and d["range"] is None and \
  isinstance(d["notes"], list) and d["expansion"] == []
sys.exit(0 if ok else 1)' "$id"; then
    pass=$((pass+1)); cp err.txt "usage-$name.jsonl"
  else fail=1; echo "FAIL json-$name: not one JSON diagnostic $id:"; cat err.txt; fi
}
jexpect unknown-option cli.unknown-option --diagnostics=json --bogus empty.c
jexpect unknown-option-after cli.unknown-option --bogus empty.c --diagnostics=json
jexpect missing-argument cli.missing-argument --diagnostics=json empty.c -o
jexpect missing-argument-fuel cli.missing-argument --diagnostics=json --run empty.c --fuel
jexpect bad-std cli.bad-value --diagnostics=json -std=c89 empty.c
jexpect bad-target cli.bad-value --diagnostics=json --target=vax empty.c
jexpect bad-size cli.bad-value --diagnostics=json --max-preprocessed-size=lots empty.c
jexpect bad-number cli.bad-value --diagnostics=json --run --fuel x empty.c
jexpect bad-class cli.bad-value --diagnostics=json --reject=vla,bogus empty.c
jexpect bad-calibrate cli.bad-value --diagnostics=json --calibrate=x
jexpect bad-emit cli.bad-value --diagnostics=json --emit=bogus empty.c
jexpect bad-cpp cli.bad-value --diagnostics=json --cpp=bogus empty.c
jexpect bad-diagnostics cli.bad-value --diagnostics=json --diagnostics=bogus empty.c
jexpect long-double-target cli.conflict --diagnostics=json --target=aarch64-linux -mlong-double-64 empty.c
jexpect erase-enums-emit-c cli.conflict --diagnostics=json --emit=c --erase-enums empty.c
jexpect decode-json-c cli.conflict --diagnostics=json --decode-json --emit=c decl.json
jexpect no-input cli.input-count --diagnostics=json
jexpect two-inputs cli.input-count --diagnostics=json empty.c decl.c
jexpect decode-json-none cli.input-count --diagnostics=json --decode-json
jexpect output-is-input cli.output-is-input --diagnostics=json -o keep.c keep.c
jexpect output-is-input-E cli.output-is-input --diagnostics=json -E -o keep-hard.c keep.c
jexpect output-is-input-linked cli.output-is-input --diagnostics=json --run -o tu_out.c tu_b.c tu_out.c
jexpect output-is-input-decode cli.output-is-input --diagnostics=json --decode-json -o self.json self.json
cmp -s keep.c keep.orig && cmp -s tu_out.c tu_out.orig && cmp -s decl.json self.json && pass=$((pass+1)) ||
  { fail=1; echo "FAIL json-output-is-input: an input was overwritten"; }
if python3 -I "$ROOT/tests/json/schema.py" --lines "$ROOT/docs/diagnostics.schema.json" usage-*.jsonl > schema.txt 2>&1; then
  pass=$((pass+1))
else fail=1; echo "FAIL the JSON usage errors do not validate against docs/diagnostics.schema.json:"; head -5 schema.txt; fi
# The syntax errors have the note that points to --help, as the text form.
grep -qF '"notes":[{"message":"run '"'lean-cfront --help'"' for usage","range":null}]' usage-unknown-option.jsonl &&
  pass=$((pass+1)) || { fail=1; echo "FAIL json-unknown-option: no note"; cat usage-unknown-option.jsonl; }
expect usage-note-text 1 "note: run 'lean-cfront --help' for usage" - -- --bogus empty.c
# The last --diagnostics= wins; -o --diagnostics=json names a file.
expect usage-text-last 1 "lean-cfront: error: unknown option '--bogus' [cli.unknown-option]" - -- --diagnostics=json --diagnostics=text --bogus
expect usage-text-o-value 1 "lean-cfront: error: unknown option '--bogus' [cli.unknown-option]" - -- -o --diagnostics=json --bogus
# A difference by design (#631): GCC 14 folds a conditional whose
# condition is not known between arms of the same value when only one arm
# has a free floating operation (0.0 / 0.0 is invalid), but the frontend
# does not, since whether the initialiser has one would depend on the
# condition; arms that both have one, or neither, are folded.
printf 'int g;\nint q = g ? (0.0 / 0.0 != 0) : 1;\n' > sa-free-arm.c
expect static-algebraic-free-arm 1 "[init.not-constant]" - -- sa-free-arm.c
printf 'int g;\nint q = g ? (0.0 / 0.0 != 0) : (0.0 / 0.0 != 0);\n' > sa-free-arms.c
expect static-algebraic-free-arms 0 - "int4 1" -- -w --emit=summary sa-free-arms.c
# Differences by design (#638): GCC 14 folds these, the frontend does not.
# A right operand of && or || that decides, with a free floating operation
# (0.0 / 0.0 is invalid), evaluated only for some values of the left one,
# as the free arm above; without one, it is folded.
printf 'int g;\nint q = g && (0.0 / 0.0 == 0);\n' > si-free-right.c
expect static-identity-free-right 1 "[init.not-constant]" - -- si-free-right.c
printf 'int g;\nint q = g && (1.0 / 2.0 == 0);\n' > si-right.c
expect static-identity-right 0 - "zeros 4" -- -w --emit=summary si-right.c
# A floating comparison of an operand with itself: the frontend folds
# none, as not every floating value is equal to itself.
printf 'double d;\nint q = d < d;\n' > si-float-cmp.c
expect static-identity-float-cmp 1 "[init.not-constant]" - -- si-float-cmp.c
# The indices of operands compared are folded without the folds that
# compare operands (of an operand with itself, and of a conditional's
# arms), so that a comparison evaluates no operand again through another;
# an index that GCC's other identities fold is.
printf 'int g, a[4];\nint *q = g ? &a[1] : &a[(g - g) + 1];\n' > si-index-self.c
expect static-identity-index-self 1 "[init.not-constant]" - -- si-index-self.c
printf 'int g, a[4];\nint *q = g ? &a[1] : &a[(g & 0) + 1];\n' > si-index.c
expect static-identity-index 0 - "addr a+4" -- -w --emit=summary si-index.c
printf 'int g, a[4];\nint *q = g ? &a[1] : &a[(g ? &a[1] : &a[1]) == &a[1]];\n' > si-index-arms.c
expect static-identity-index-arms 1 "[init.not-constant]" - -- si-index-arms.c
# Other algebra: a sum whose operands cancel out but are not the same.
printf 'unsigned u;\nunsigned q = (u + 1) - u;\n' > si-algebra.c
expect static-identity-algebra 1 "[init.not-constant]" - -- si-algebra.c
# Pointer arms of the same value but different extents (GCC: a+12): a
# pointer converted through void * reaches the whole object, an element
# pointer does not.
printf 'extern int g;\nint a[2][2];\nint *p = g ? (int *)(void *)&a[0][0] + 3 : &a[0][0] + 3;\n' > si-arms-extents.c
expect static-identity-arms-extents 1 "[init.not-constant]" - -- si-arms-extents.c
# Equal string literals are the same arm, but not then equal to a third
# literal (GCC: 1), as "a" == "a" is not folded (6.4.5p7).
printf 'extern int g;\nint q = (g ? "ab" : "ab") == "ab";\n' > si-arms-cond-strings.c
expect static-identity-arms-cond-strings 1 "[init.not-constant]" - -- si-arms-cond-strings.c
# A comparison of operands with a conditional on a pointer condition is
# left to the integers computed from addresses, which keep its conditions
# (#367; GCC: 1).
printf 'int x, g;\nint q = (&x ? g : 0) == (&x ? g : 0);\n' > si-cmp-ptr-cond.c
expect static-identity-cmp-ptr-cond 1 "[init.not-constant]" - -- si-cmp-ptr-cond.c
# String arms of different element types (wchar_t and char32_t, of the
# same values on x86-64; GCC: the first) are not the same arm.
printf 'int g;\nconst void *q = g ? (const void *)L"ab" : (const void *)U"ab";\n' > si-arms-wide-strings.c
expect static-identity-arms-wide-strings 1 "[init.not-constant]" - -- si-arms-wide-strings.c
# A free floating operation in an operand evaluated for some values only,
# found through the check of an operand a fold drops (`anyVal`, #638's
# review; GCC: 0).
printf 'int g, h;\nint q = h * (g && (0.0 / 0.0 == 0));\n' > si-free-drop-and.c
expect static-identity-free-drop-and 1 "[init.not-constant]" - -- si-free-drop-and.c
printf 'int g, h;\nint q = h * (g ? (0.0 / 0.0 == 0) : 0);\n' > si-free-drop-cond.c
expect static-identity-free-drop-cond 1 "[init.not-constant]" - -- si-free-drop-cond.c
# Time bounds (#638's review, #648), each well under 1 s on a development
# host: a chain of 1000 differences of addresses (accepted) and of objects
# (refused), which compared the operands of each difference in time cubic
# in its length (14 s and 21 s), and a chain of 1000 `^` of an address
# (0.9 s on a198b949); and 200 levels of `& 0`, `* 0` (#631), `% 1` and
# `| -1` of sums of addresses, whose checks that the operands they drop
# are defined checked each part again (exponential: over 60 s at 12
# levels; then about n^3 to n^4 until #648: 1.5 s at 64 levels of `& 0`,
# 80 s at 200), and 100 such levels of `& 0` in parentheses, `+` and
# `__extension__`, which the evaluators look through (#648's review); and
# a chain of 1000 additions to an address and a `sizeof` of an object
# (0.03 s on a198b949, 0.25 s for 8 such); and, with a call, an assignment
# or a bit-field in an unselected arm (#650), 16 chains of 1000 `^` of an
# address (15 s on ae4c4a9d, which kept no evaluation of an expression
# with one in it) and 200 levels of `& 0` (90 s); and (#653), with a
# statement expression, a compound literal, `va_arg`, an atomic read (as an
# lvalue conversion and as a builtin) or an operation of a variably
# modified type in an unselected arm, 16 such chains (11 s each on
# 8a972cc2), and 200 levels of `& 0` above a pointer difference or a cast
# of a variably modified type (90 s).
python3 -I -c "
t = ['(long)&x'] + [('- (long)&x' if i % 2 == 0 else '+ (long)&x') for i in range(1000)]
open('si-time-addr-chain.c', 'w').write('int x;\nlong q = ' + ' '.join(t) + ';\n')
t = ['g'] + [('- h' if i % 2 == 0 else '- g') for i in range(1000)]
open('si-time-obj-chain.c', 'w').write('int g, h;\nint q = ' + ' '.join(t) + ';\n')
open('si-time-xor-chain.c', 'w').write('int x;\nlong q = ' + ' ^ '.join(['(long)&x'] * 1001) + ';\n')
for name, op in (('and', '& 0'), ('mul', '* 0'), ('rem', '% 1'), ('or', '| -1')):
    e = '(long)&x'
    for _ in range(200):
        e = '((' + e + ' ' + op + ') + (long)&x + 1)'
    open('si-time-' + name + '-checks.c', 'w').write('int x;\nlong q = ' + e + ';\n')
e = '(long)&x'
for _ in range(100):
    e = '__extension__ ((+((' + e + ') & 0) + (long)&x) + 1)'
open('si-time-paren-checks.c', 'w').write('int x;\nlong q = ' + e + ';\n')
t = ' + '.join(['sizeof x', '(long)&x'] + ['1'] * 1000)
open('si-time-sizeof-chain.c', 'w').write('int x;\nlong q = ' + t + ';\n')
for name, decl, arm in (('call', 'int f(void);', 'f()'), ('assign', 'int y;', '(y = 1)'),
                        ('bitfield', 'struct S { int b : 3; } s;', 's.b')):
    t = '(0 ? ' + arm + ' : 0) ^ ' + ' ^ '.join(['(long)&x'] * 1001)
    open('si-time-' + name + '-chain.c', 'w').write(
        'int x;\n' + decl + '\n' + ''.join('long q%d = %s;\n' % (k, t) for k in range(16)))
e = '(0 ? s.b : (long)&x)'
for _ in range(200):
    e = '((' + e + ' & 0) + (long)&x + 1)'
open('si-time-bitfield-checks.c', 'w').write('int x;\nstruct S { int b : 3; } s;\nlong q = ' + e + ';\n')
fn = 'void fn(int n, ...) {\n  __builtin_va_list ap;\n  int (*p)[n] = 0;\n'
for name, decl, arm in (('stmtexpr', '', '({ int y = 2; y + 1; })'), ('compoundlit', '', '(int){1}'),
                        ('vaarg', '', '__builtin_va_arg(ap, int)'), ('atomic', '_Atomic int a;', 'a'),
                        ('atomicbuiltin', '_Atomic int a;', '__atomic_load_n(&a, 0)'),
                        ('vmadd', '', '(long)(p + 1)'), ('vmcast', '', '(long)(int (*)[n])0')):
    t = '(0 ? ' + arm + ' : 0) ^ ' + ' ^ '.join(['(long)&x'] * 1001)
    open('si-time-' + name + '-chain.c', 'w').write(
        'int x;\n' + decl + '\n' + fn + ''.join('  static long q%d = %s;\n' % (k, t) for k in range(16)) + '}\n')
for name, arm in (('vmdiff', '(p - p)'), ('vmcast', '(long)(int (*)[n])0')):
    e = '(0 ? ' + arm + ' : (long)&x)'
    for _ in range(200):
        e = '((' + e + ' & 0) + (long)&x + 1)'
    open('si-time-' + name + '-checks.c', 'w').write('int x;\n' + fn + '  static long q = ' + e + ';\n}\n')"
for t in addr-chain:0:"addr x+0" obj-chain:1:"[init.not-constant]" xor-chain:0:"addr x+0" and-checks:0:"addr x+1" \
    mul-checks:0:"addr x+1" rem-checks:0:"addr x+1" or-checks:0:"addr x+0" paren-checks:0:"addr x+1" \
    sizeof-chain:0:"addr x+1004" call-chain:0:"addr x+0" assign-chain:0:"addr x+0" \
    bitfield-chain:0:"addr x+0" bitfield-checks:0:"addr x+1" stmtexpr-chain:0:"addr x+0" \
    compoundlit-chain:0:"addr x+0" vaarg-chain:0:"addr x+0" atomic-chain:0:"addr x+0" \
    atomicbuiltin-chain:0:"addr x+0" vmadd-chain:0:"addr x+0" vmcast-chain:0:"addr x+0" \
    vmdiff-checks:0:"addr x+1" vmcast-checks:0:"addr x+1"; do
  n=${t%%:*}; rest=${t#*:}; code=${rest%%:*}; want=${rest#*:}
  timeout 10 "$BIN" --emit=summary si-time-$n.c > out.txt 2> err.txt; got=$?
  if [ "$got" = "$code" ] && cat out.txt err.txt | grep -qF -- "$want"; then pass=$((pass+1)); else
    fail=1; echo "FAIL static-identity-time-$n (exit $got)"; head -3 err.txt
  fi
done
# Nested atomic compound assignments (#658): the operands of one are also
# inside its lowering, so a pass that walked both doubled at every level
# (3.8 s at 24 levels on 14e836c4). 400 levels each of an atomic int, an
# atomic long double (a libcall loop, not lock-free), a static local, one
# under FENV_ACCESS ON, an asm operand, one in an unevaluated `_Generic`
# arm and one in a statement expression, through the summary, JSON and C.
python3 -I -c "
e = '1'
for _ in range(400):
    e = 'a += (' + e + ')'
for name, decl, body in (
        ('int', '_Atomic int a;', 'void f(void) { %s; }'),
        ('ldouble', '_Atomic long double a;', 'void f(void) { %s; }'),
        ('static', '', 'int f(void) { static _Atomic int a; %s; return a; }'),
        ('fenv', '_Atomic double a;', 'void f(void) {\\n#pragma STDC FENV_ACCESS ON\\n%s; }'),
        ('asm', '_Atomic int a;', 'void f(void) { __asm__(\\\"\\\" : : \\\"r\\\"(%s)); }'),
        ('generic', '_Atomic int a;', 'int g = sizeof(_Generic(0, int: 0, default: (int){1} + (%s)));'),
        ('stmtexpr', '_Atomic int a;', 'int f(void) { return ({ (0, (%s)); }); }')):
    open('ac-time-' + name + '.c', 'w').write(decl + '\\n' + (body % e) + '\\n')"
for n in int ldouble static fenv asm generic stmtexpr; do
  for em in summary json c; do
    timeout 10 "$BIN" --emit=$em ac-time-$n.c > out.txt 2> err.txt; got=$?
    if [ "$got" = 0 ] && [ -s out.txt ]; then pass=$((pass+1)); else
      fail=1; echo "FAIL atomic-compound-time-$n-$em (exit $got)"; head -3 err.txt
    fi
  done
done
echo "$pass CLI checks passed"
exit $fail
