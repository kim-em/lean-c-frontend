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

expect help 0 "" "usage: lean-cfront" -- --help
expect version 0 "" "lean-cfront 0." -- --version
expect empty 0 "" "0 external declarations" -- empty.c
expect empty-json 0 "" '"items":[]' -- --emit=json empty.c
expect empty-c 0 "" "empty translation unit" -- --emit=c empty.c
expect output-file 0 "" - -- -o result.txt empty.c
grep -q "0 external declarations" result.txt || { fail=1; echo "FAIL output-file content"; }
expect decl-unsupported 1 "[unsupported.elaborator]" - -- decl.c
expect decl-parse 0 "" "int x;" -- --emit=parse decl.c
expect decl-roundtrip 0 "" "round trip ok: 1 external" -- --emit=parse-roundtrip decl.c
expect no-input 1 "expected exactly one input file" - --
expect two-inputs 1 "expected exactly one input file" - -- empty.c decl.c
expect unknown-option 1 "unknown option" - -- --frobnicate empty.c
expect bad-std 1 "unknown dialect" - -- -std=c89 empty.c
expect bad-target 1 "unknown target" - -- --target=vax empty.c
expect missing-arg 1 "needs an argument" - -- empty.c -o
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
expect include-missing 1 "[cpp.error]" - -- missing.c
expect warning 0 "warn.c:3:4: warning:" - -- warn.c
expect warning-suppressed 0 "" - -- -w warn.c
expect diag-json 1 '"id":"cpp.error"' - -- --diagnostics=json needfoo.c
expect diag-json-loc 1 '"line":2' - -- --diagnostics=json needfoo.c
expect std-c11 0 "" - -- -std=c11 c11.c
expect target-macros 0 "" - -- target.c
expect strict-macros 0 "" - -- -std=c17 strict.c
expect cpp-internal 1 "[unsupported.cpp-internal]" - -- --cpp=internal empty.c
expect bad-cc 1 "cannot run" - -- --cc=/nonexistent/cc empty.c
expect print-cpp-command 0 "" "-undef -nostdinc" -- --print-cpp-command -Iinc -DX=1 empty.c
expect print-cpp-command-user 0 "" "-Iinc -DX=1 empty.c" -- --print-cpp-command -Iinc -DX=1 empty.c
expect print-cpp-env 0 "" "system-include-dir:" -- --print-cpp-env

# The printed command is exactly the one that runs: running it gives the
# same diagnostics as the frontend.
cmd=$("$BIN" --print-cpp-command needfoo.c)
if eval "$cmd" > /dev/null 2> direct.txt; then fail=1; echo "FAIL printed command succeeded"; fi
grep -q "FOO is not defined" direct.txt || { fail=1; echo "FAIL printed command output"; }

echo "$pass CLI checks passed"
exit $fail
