#!/usr/bin/env bash
# The pinned preprocessing environment of CI (PLAN.md, Preprocessing: "Pin
# and record the preprocessing environment").
#
# CI runs on ubuntu-latest, in a container of an Ubuntu image pinned by
# digest, with the compiler and header packages installed at the versions
# below from the Ubuntu snapshot archive (scripts/ci-toolchain.sh). That
# selects the environment; this check makes any departure from it fail
# loudly: the probed environment (compiler, its full version line, family,
# major version, triple, sysroot, builtin header directory and system include
# directories, from --print-cpp-env) and the exact versions of the packages
# that supply the compiler and the headers (`package:` lines, from
# dpkg-query) must equal tests/ci/cpp-env.expected. The packages are gcc and
# libc6-dev, and every package that owns the compiler driver, its
# preprocessor (cc1) or a header that the standard headers read through the
# frontend, in any dialect (so a libc6-dev, linux-libc-dev or libgcc-dev
# update that changes the preprocessed tokens fails the check). Every one of
# those files must have an owning package: a file that no package owns,
# such as a header added to /usr/local/include, would change the tokens
# without changing any recorded version, and fails the check (a self-check
# makes sure that an unowned file is reported). After a
# deliberate change of runner or packages, update that file (and
# docs/PREPROCESSING.md) in the same commit.
#
# The environment check runs only when CI=true (as GitHub Actions sets it);
# elsewhere the host environment is the developer's own. Everywhere, the
# CI and nightly workflows (every job of theirs) must run in the same
# container image, pinned by digest.
#
# For the second target, CFRONTEND_TARGET=aarch64-linux and CC=aarch64-linux-gnu-gcc
# pin the cross compiler's environment, in tests/ci/cpp-env.aarch64-linux.expected,
# with the cross packages gcc-aarch64-linux-gnu and libc6-dev-arm64-cross in
# place of gcc and libc6-dev.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
CC="${CC:-cc}"
EXPECTED="$ROOT/tests/ci/cpp-env.expected"
BASEPKGS="gcc libc6-dev"
if [ "$TARGET" != x86_64-linux ]; then
  EXPECTED="$ROOT/tests/ci/cpp-env.$TARGET.expected"
  BASEPKGS="gcc-aarch64-linux-gnu libc6-dev-arm64-cross"
fi
TOPTS=(--target="$TARGET" --cc="$CC")
images=$(for w in ci nightly; do
  sed -n 's/^ *image: *//p' "$ROOT/.github/workflows/$w.yml" | sed 's/ *$//' | sed "s/^/$w /"
done)
if [ "$(printf '%s\n' "$images" | awk '{ print $2 }' | sort -u | grep -c '@sha256:[0-9a-f]\{64\}$')" != 1 ] ||
    [ "$(printf '%s\n' "$images" | awk '{ print $2 }' | sort -u | wc -l)" != 1 ] ||
    [ "$(printf '%s\n' "$images" | awk '{ print $1 }' | sort -u | paste -sd' ' -)" != "ci nightly" ]; then
  echo "FAIL: ci.yml and nightly.yml must run in one container image (every job of theirs), the same one, pinned by digest:"
  printf '%s\n' "$images" | sed 's/^/  /'; exit 1
fi
if [ "${CI:-}" != true ]; then
  echo "ok: one pinned image; environment check skipped: CI is not 'true' (it pins the CI environment)"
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
# headers (from the line markers of the frontend's output), except the
# frontend's own headers, which are part of this commit.
own=$(printf '%s\n' "$env_out" | sed -n 's/^frontend-include-dir: //p')
if [ -z "$own" ]; then echo "FAIL: --print-cpp-env shows no frontend-include-dir"; exit 1; fi
{
  readlink -f "$(command -v "$CC")"
  readlink -f "$("$CC" -print-prog-name=cc1)"
  for std in c11 c17 c23 gnu11 gnu17 gnu23; do
    for h in assert.h complex.h ctype.h errno.h fenv.h float.h inttypes.h iso646.h limits.h \
        locale.h math.h setjmp.h signal.h stdalign.h stdarg.h stdatomic.h stdbool.h stddef.h \
        stdint.h stdio.h stdlib.h stdnoreturn.h string.h tgmath.h threads.h time.h uchar.h \
        wchar.h wctype.h stdbit.h stdckdint.h; do
      printf '#include <%s>\n' "$h" > "$WORK/one.c"
      "$BIN" "${TOPTS[@]}" -std=$std -E "$WORK/one.c" 2> /dev/null | sed -n 's/^# [0-9]* "\(\/[^"]*\)".*/\1/p'
    done
  done
} | grep -vF -e "$own/" -e "$WORK/" | sort -u > "$WORK/files"
# unowned FILES: the files of FILES (one per line) that no package owns.
unowned() {
  xargs -r dpkg-query -S < "$1" 2> /dev/null | grep -v '^diversion by ' |
    sed -n 's/^.*: \(\/.*\)$/\1/p' | sort -u | comm -23 <(sort -u "$1") -
}
# Self-check: a file that no package owns is reported.
: > "$WORK/unowned.h"
{ cat "$WORK/files"; echo "$WORK/unowned.h"; } > "$WORK/files-self"
if [ "$(unowned "$WORK/files-self" | grep -cxF "$WORK/unowned.h")" != 1 ]; then
  echo "FAIL: self-check: a file that no package owns is not reported"; exit 1
fi
if [ -n "$(unowned "$WORK/files")" ]; then
  echo "FAIL: no package owns these files of the preprocessing environment:"
  unowned "$WORK/files" | sed 's/^/  /'; exit 1
fi
pkgs=$( { for p in $BASEPKGS; do echo "$p"; done
  xargs -r dpkg-query -S < "$WORK/files" 2> /dev/null | grep -v '^diversion by ' | sed 's/:.*//' |
    tr ',' '\n' | sed 's/^ *//'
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
