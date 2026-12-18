#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
#
# The --emit=c round trip under the undefined-behaviour sanitizers, for the
# programs in tests/emitc/progs whose first line says `emitc-ubsan`: the
# original and the output, compiled with Clang (`-fsanitize=undefined
# -fno-sanitize-recover=all`, or traps when its run-time library is
# missing) and with $GCC (`-fsanitize=undefined -fsanitize-trap=all`), run
# to the same output and exit 0. (#219 review: the output recomputed a
# bound with `sizeof (*(0 ? p : 0))[0]`, a subscript of a null pointer,
# which Clang 15's sanitizer reports, where the original is defined.)
#
# Clang ($CLANG, default clang) is used only when it reports `null + 0` in
# a control program: Clang 20 and later accept it (C2y makes it defined),
# and say nothing. Without one that does, that part is skipped, and says so.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
CLANG="${CLANG:-clang}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail=0; pass=0
# The Clang flags that report `null + 0`, or none.
cat > "$work/control.c" <<'EOC'
int main(void) { volatile int z = 0; int *p = 0; p = p + z; return p != 0; }
EOC
cflags=()
if command -v "$CLANG" > /dev/null; then
  for fl in "-fsanitize=undefined -fno-sanitize-recover=all" "-fsanitize=undefined -fsanitize-trap=undefined"; do
    read -r -a try <<< "$fl"
    if "$CLANG" -w "${try[@]}" "$work/control.c" -o "$work/control" 2> /dev/null; then
      "$work/control" > /dev/null 2>&1 && continue
      cflags=("${try[@]}"); break
    fi
  done
fi
[ ${#cflags[@]} -gt 0 ] || echo "skip Clang: no $CLANG that reports null + 0 under its sanitizer"
gflags=(-fsanitize=undefined -fsanitize-trap=all)
# run2 NAME CC FLAGS...: the original and the output agree, both exit 0.
run2() {
  local name=$1 cc=$2; shift 2
  local v
  for v in orig emit; do
    local src="$work/$name.c"; [ $v = emit ] && src="$work/$name.e1.c"
    if ! "$cc" -O0 -std=gnu17 -w "$@" "$src" -o "$work/$name.$v" 2> "$work/err"; then
      echo "FAIL $name ($cc): does not compile"; cat "$work/err"; fail=1; return
    fi
    if ! timeout 60 "$work/$name.$v" > "$work/$name.$v.out" 2> "$work/$name.$v.err"; then
      echo "FAIL $name ($cc): the $v program did not exit 0"; head -5 "$work/$name.$v.err"; fail=1; return
    fi
  done
  if ! cmp -s "$work/$name.orig.out" "$work/$name.emit.out"; then echo "FAIL $name ($cc): outputs differ"; fail=1; return; fi
  pass=$((pass + 1))
}
for f in "$ROOT"/tests/emitc/progs/*.c; do
  head -1 "$f" | grep -q 'emitc-ubsan' || continue
  name=$(basename "$f" .c)
  cp "$f" "$work/$name.c"
  if ! timeout 120 "$BIN" --cc="$GCC" --emit=c "$f" > "$work/$name.e1.c" 2> "$work/err"; then
    echo "FAIL $name: --emit=c failed"; cat "$work/err"; fail=1; continue
  fi
  [ ${#cflags[@]} -gt 0 ] && run2 "$name" "$CLANG" "${cflags[@]}"
  run2 "$name" "$GCC" "${gflags[@]}"
done
[ $pass -gt 0 ] || { echo "FAIL no emitc-ubsan program was checked"; fail=1; }
echo "--emit=c under the sanitizers: $pass checks passed"
exit $fail
