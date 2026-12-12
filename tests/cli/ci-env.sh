#!/usr/bin/env bash
# The pinned preprocessing environment of CI (PLAN.md, Preprocessing: "Pin
# and record the preprocessing environment").
#
# CI runs on ubuntu-latest, whose compiler and headers change when GitHub
# moves that label or updates its image. This check makes such a change fail
# loudly: the probed environment (compiler, its full version line, family,
# major version, triple, sysroot, builtin header directory and system include
# directories, from --print-cpp-env) and the exact versions of the packages
# that supply the compiler and the headers (`package:` lines, from
# dpkg-query) must equal tests/ci/cpp-env.expected. The packages are gcc and
# libc6-dev, and every package that owns the compiler driver, its
# preprocessor (cc1) or a header that the standard headers read through the
# frontend, in any dialect (so a libc6-dev, linux-libc-dev or libgcc-dev
# update that changes the preprocessed tokens fails the check). After a
# deliberate change of runner or packages, update that file (and
# docs/PREPROCESSING.md) in the same commit.
#
# It runs only when CI=true (as GitHub Actions sets it); elsewhere the host
# environment is the developer's own.
#
# For the second target, LCF_TARGET=aarch64-linux and CC=aarch64-linux-gnu-gcc
# pin the cross compiler's environment, in tests/ci/cpp-env.aarch64-linux.expected,
# with the cross packages gcc-aarch64-linux-gnu and libc6-dev-arm64-cross in
# place of gcc and libc6-dev.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
TARGET="${LCF_TARGET:-x86_64-linux}"
CC="${CC:-cc}"
EXPECTED="$ROOT/tests/ci/cpp-env.expected"
BASEPKGS="gcc libc6-dev"
if [ "$TARGET" != x86_64-linux ]; then
  EXPECTED="$ROOT/tests/ci/cpp-env.$TARGET.expected"
  BASEPKGS="gcc-aarch64-linux-gnu libc6-dev-arm64-cross"
fi
TOPTS=(--target="$TARGET" --cc="$CC")
if [ "${CI:-}" != true ]; then
  echo "skipped: CI is not 'true' (this check pins the CI runner's environment)"
  exit 0
fi
if ! env_out=$("$BIN" "${TOPTS[@]}" --print-cpp-env); then
  echo "FAIL: lean-cfront --print-cpp-env failed"; exit 1
fi
got=$(printf '%s\n' "$env_out" |
  grep -E '^(compiler|version|family|major-version|triple|sysroot|builtin-include-dir|system-include-dir):')
if ! command -v dpkg-query > /dev/null; then
  echo "FAIL: dpkg-query is not available, so the package versions cannot be checked"; exit 1
fi
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
# The files: the driver, cc1, and every header read for the standard
# headers (from the line markers of the frontend's output).
{
  readlink -f "$(command -v "$CC")"
  readlink -f "$("$CC" -print-prog-name=cc1)"
  for std in c11 c17 c23 gnu11 gnu17 gnu23; do
    for h in assert.h complex.h ctype.h errno.h fenv.h float.h inttypes.h iso646.h limits.h \
        locale.h math.h setjmp.h signal.h stdalign.h stdarg.h stdatomic.h stdbool.h stddef.h \
        stdint.h stdio.h stdlib.h stdnoreturn.h string.h tgmath.h threads.h time.h uchar.h \
        wchar.h wctype.h stdbit.h stdckdint.h; do
      printf '#include <%s>\n' "$h" > "$WORK/one.c"
      "$BIN" "${TOPTS[@]}" -std=$std -E "$WORK/one.c" 2> /dev/null | sed -n 's/^# [0-9]* "\(\/usr\/[^"]*\)".*/\1/p'
    done
  done
} | sort -u > "$WORK/files"
pkgs=$( { for p in $BASEPKGS; do echo "$p"; done
  xargs -r dpkg-query -S < "$WORK/files" 2> /dev/null | sed 's/:.*//' | tr ',' '\n' | sed 's/^ *//'
} | sort -u)
# shellcheck disable=SC2086
if ! versions=$(dpkg-query -W -f='package: ${Package} ${Version}\n' $pkgs); then
  echo "FAIL: dpkg-query cannot report the versions of: $pkgs"; exit 1
fi
got=$(printf '%s\n%s\n' "$got" "$(printf '%s\n' "$versions" | sort -u)")
for p in $BASEPKGS; do
  if ! grep -q "^package: $p " "$EXPECTED"; then
    echo "FAIL: ${EXPECTED#$ROOT/} does not pin the version of $p"; exit 1
  fi
done
if [ "$got" != "$(cat "$EXPECTED")" ]; then
  echo "FAIL: the preprocessing environment differs from ${EXPECTED#$ROOT/}:"
  diff <(cat "$EXPECTED") <(printf '%s\n' "$got") | sed 's/^/  /'
  echo "If the runner changed deliberately, update ${EXPECTED#$ROOT/}."
  exit 1
fi
echo "ok: the preprocessing environment matches ${EXPECTED#$ROOT/}"
