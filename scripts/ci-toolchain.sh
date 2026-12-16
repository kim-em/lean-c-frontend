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
#  - the other tools that CI needs (git, curl, g++, cmake, m4, make,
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
#
# The snapshot archive is slow from GitHub's runners (about 100 kB/s, so
# some 30 minutes for the 250 MB of lists and packages) and answers 503
# at times, so apt retries each download and keeps its lists and
# downloaded packages in CACHE, which the workflows save with
# actions/cache under a key that hashes this script (and so SNAPSHOT) and
# tests/ci/*.expected. A restored cache is trusted no more than the
# network: every run deletes the cached Release files and updates, so apt
# fetches and signature-checks them again and keeps a cached index only
# if it has the hash they list (APT::Update::Error-Mode=any makes any
# failed index download fatal), and verify_cached then deletes every
# cached package whose SHA256 is not the one of the index (apt itself
# would accept a cached package of the right size), so that apt fetches
# it again.
#
# When apt downloaded anything (a cached index or package changed), the
# script writes downloaded=true to GITHUB_OUTPUT, on failure too, so that
# the workflow saves the cache.
#
# actions/cache compresses with zstd when the zstd program exists and
# with gzip otherwise, and finds only caches saved the same way. The image
# has no zstd, so this script only downloads zstd's package into CACHE;
# the workflow saves CACHE (with gzip) and then runs this script with
# --zstd, which installs zstd from CACHE for the other caches.
set -euo pipefail
CACHE=/var/cache/cfrontend-apt
SNAPSHOT=20261212T000000Z
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
EXPECTED=("$ROOT"/tests/ci/*.expected)
OTHER="ca-certificates git curl g++ cmake m4 make python3 binutils-aarch64-linux-gnu qemu-user tcl"
mode=install
case "${1:-}" in
  "") ;;
  --quick)
    EXPECTED=("$ROOT/tests/ci/cpp-env.expected")
    OTHER="ca-certificates git curl g++ cmake m4 make python3" ;;
  --zstd) mode=zstd ;;
  *) echo "usage: scripts/ci-toolchain.sh [--quick | --zstd]" >&2; exit 2 ;;
esac

export DEBIAN_FRONTEND=noninteractive
mkdir -p "$CACHE/archives/partial" "$CACHE/lists/partial"
# The image's docker-clean configuration deletes downloaded packages.
rm -f /etc/apt/apt.conf.d/docker-clean
# The snapshot is the only source. (APT::Snapshot would add it beside the
# image's live archive.ubuntu.com and security.ubuntu.com sources, whose
# newer packages apt would then prefer for everything not pinned.)
cat > /etc/apt/sources.list.d/ubuntu.sources << SOURCES
Types: deb
URIs: https://snapshot.ubuntu.com/ubuntu/$SNAPSHOT/
Suites: resolute resolute-updates resolute-backports resolute-security
Components: main universe restricted multiverse
Signed-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg
SOURCES
rm -f /etc/apt/sources.list
opts=(-o Dir::Cache::archives="$CACHE/archives" -o Dir::State::lists="$CACHE/lists")
apt=(apt-get -q "${opts[@]}" -o APT::Keep-Downloaded-Packages=true -o Acquire::Retries=5)
upd=(-o APT::Update::Error-Mode=any update)
# A cached index that does not match its Release file fails the update:
# then start again without the cached indexes.
update() {
  "${apt[@]}" "$@" "${upd[@]}" && return
  echo "the update failed: retrying without the cached indexes"
  find "$CACHE/lists" -maxdepth 1 -type f ! -name lock -delete
  "${apt[@]}" "$@" "${upd[@]}"
}
native=$(dpkg --print-architecture)

# Delete each cached package that the current indexes do not list with
# its SHA256.
verify_cached() {
  local deb fields pkg ver arch want have
  for deb in "$CACHE"/archives/*.deb; do
    [ -e "$deb" ] || continue
    if fields=$(dpkg-deb -f "$deb" Package Version Architecture 2> /dev/null); then
      pkg=$(sed -n 's/^Package: //p' <<< "$fields")
      ver=$(sed -n 's/^Version: //p' <<< "$fields")
      arch=$(sed -n 's/^Architecture: //p' <<< "$fields")
      case "$arch" in all|"$native") ;; *) pkg="$pkg:$arch" ;; esac
      want=$(apt-cache "${opts[@]}" show "$pkg=$ver" 2> /dev/null | awk '$1 == "SHA256:" { print $2 }')
      have=$(sha256sum "$deb" | cut -d' ' -f1)
      grep -qx "$have" <<< "$want" && continue
    fi
    echo "discarding cached $(basename "$deb"): not in the indexes with this hash"
    rm -f "$deb"
  done
}

if [ "$mode" = zstd ]; then
  verify_cached
  "${apt[@]}" install -y --no-install-recommends zstd
  exit 0
fi

pinned=$(awk '$1 == "package:" { print $2 "=" $3 }' "${EXPECTED[@]}" | sort -u | tr '\n' ' ')
names=$(awk '$1 == "package:" { print $2 }' "${EXPECTED[@]}" | sort -u | tr '\n' ' ')
[ -n "$pinned" ] || { echo "no package: lines in ${EXPECTED[*]}" >&2; exit 1; }
# One version per package across the files.
dup=$(printf '%s\n' $pinned | sed 's/=.*//' | uniq -d)
[ -z "$dup" ] || { echo "packages pinned at two versions in ${EXPECTED[*]}: $dup" >&2; exit 1; }

# The cached indexes and packages (not the Release files, which every run
# fetches again), by content.
state() {
  find "$CACHE/archives" "$CACHE/lists" -maxdepth 1 -type f ! -name lock ! -name '*Release' \
    ! -name '*Release.gpg' -print0 | sort -z | xargs -0r sha256sum | sha256sum
}
before=$(state)
report() { [ "$(state)" = "$before" ] || echo downloaded=true >> "${GITHUB_OUTPUT:-/dev/null}"; }
trap report EXIT
unverified=(-o Acquire::https::Verify-Peer=false -o Acquire::https::Verify-Host=false)
echo "snapshot $SNAPSHOT; pinned packages: $pinned"
rm -f "$CACHE"/lists/*Release "$CACHE"/lists/*Release.gpg
update "${unverified[@]}"
verify_cached
"${apt[@]}" "${unverified[@]}" install -y --no-install-recommends ca-certificates
update
# shellcheck disable=SC2086
"${apt[@]}" install -y --no-install-recommends $pinned $OTHER
"${apt[@]}" install -y --no-install-recommends --download-only zstd
# shellcheck disable=SC2086
dpkg-query -W $names
