#!/usr/bin/env bash
# Install the pinned CI toolchain (PLAN.md, Preprocessing: "Pin and record
# the preprocessing environment"; docs/PREPROCESSING.md, The CI
# environment).
#
# The CI workflows run their jobs on ubuntu-latest in a container of the
# Ubuntu 26.04 image pinned by digest (`container.image` in
# .github/workflows/ci.yml and nightly.yml), and run this script, as root,
# before anything else. It installs every package from the Ubuntu snapshot
# archive (snapshot.ubuntu.com) frozen at SNAPSHOT, so that a rerun of an
# unchanged commit gets the same packages whatever the archive has since
# published:
#  - the packages that supply each recorded preprocessing environment, at
#    the exact versions of the `package:` lines of every
#    tests/ci/*.expected file (tests/ci/cpp-env.expected for the native
#    x86-64 GCC, and any later one, such as a cross toolchain's), which the
#    CI environment checks (tests/cli/ci-env.sh) then compare with what is
#    installed;
#  - the other tools that CI needs (git, curl, g++, cmake, m4, make, zstd,
#    python3 for the layout cross-checks of tests/layout/run.sh, the
#    AArch64 binutils and qemu-user for the second-target cross-checks of
#    tests/aarch64/run.sh, and tcl for Valkey's own tests in
#    tests/realcode/valkey.sh), at whatever versions the snapshot has.
#
# With --quick (per-push CI, which runs `scripts/test.sh --quick`), only
# what the quick tier needs: the native environment of
# tests/ci/cpp-env.expected, without the cross toolchain, the AArch64
# binutils, qemu-user and tcl, which only the nightly-only suites use.
#
# The image has no CA certificates, which the snapshot archive's HTTPS
# needs, so the first update and the installation of ca-certificates do
# not verify the server's certificate. That does not weaken the check of
# the packages themselves: apt verifies the archive's InRelease file
# against the Ubuntu archive key of the pinned image, and every package
# against the hashes it lists (the same protection as with the image's
# default plain-HTTP archive). Every later step verifies certificates.
set -euo pipefail
SNAPSHOT=20261212T000000Z
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
EXPECTED=("$ROOT"/tests/ci/*.expected)
OTHER="ca-certificates git curl g++ cmake m4 make zstd python3 binutils-aarch64-linux-gnu qemu-user tcl"
case "${1:-}" in
  "") ;;
  --quick)
    EXPECTED=("$ROOT/tests/ci/cpp-env.expected")
    OTHER="ca-certificates git curl g++ cmake m4 make zstd python3" ;;
  *) echo "usage: scripts/ci-toolchain.sh [--quick]" >&2; exit 2 ;;
esac

pinned=$(awk '$1 == "package:" { print $2 "=" $3 }' "${EXPECTED[@]}" | sort -u | tr '\n' ' ')
names=$(awk '$1 == "package:" { print $2 }' "${EXPECTED[@]}" | sort -u | tr '\n' ' ')
[ -n "$pinned" ] || { echo "no package: lines in ${EXPECTED[*]}" >&2; exit 1; }
# One version per package across the files.
dup=$(printf '%s\n' $pinned | sed 's/=.*//' | uniq -d)
[ -z "$dup" ] || { echo "packages pinned at two versions in ${EXPECTED[*]}: $dup" >&2; exit 1; }

export DEBIAN_FRONTEND=noninteractive
apt=(apt-get -q -o APT::Snapshot="$SNAPSHOT")
unverified=(-o Acquire::https::Verify-Peer=false -o Acquire::https::Verify-Host=false)
echo "snapshot $SNAPSHOT; pinned packages: $pinned"
"${apt[@]}" "${unverified[@]}" update
"${apt[@]}" "${unverified[@]}" install -y --no-install-recommends ca-certificates
"${apt[@]}" update
# shellcheck disable=SC2086
"${apt[@]}" install -y --no-install-recommends $pinned $OTHER
# shellcheck disable=SC2086
dpkg-query -W $names
