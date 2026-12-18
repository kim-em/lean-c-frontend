#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
#
# The real-code fetch helper (lib.sh, `fetch`) without the network: a curl
# on PATH that fails a given number of times before it writes the file.
# A server unreachable for a while is retried with backoff (nightly run
# 49966678754 failed on musl.libc.org after curl's own three quick
# retries); the pinned SHA-256 is still checked, a download with another
# hash is retried and then refused, and the attempts are bounded.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
mkdir -p "$t/bin" "$t/cache"
# fake curl: `-o FILE URL`; fails while $t/fails holds a positive count,
# then writes $t/payload to FILE.
cat > "$t/bin/curl" <<EOS
#!/usr/bin/env bash
n=\$(cat "$t/fails"); echo \$((n - 1)) > "$t/fails"; echo x >> "$t/calls"
while [ \$# -gt 0 ]; do [ "\$1" = -o ] && out=\$2; shift; done
[ "\$n" -gt 0 ] && exit 7
cp "$t/payload" "\$out"
EOS
chmod +x "$t/bin/curl"
export PATH="$t/bin:$PATH" CFRONTEND_REALCODE_CACHE="$t/cache" CFRONTEND_FETCH_DELAY=0 CFRONTEND_FETCH_TRIES=4
. "$HERE/lib.sh"
echo "pinned archive" > "$t/payload"
good=$(sha256sum "$t/payload" | cut -d' ' -f1)
bad=0
run() {  # run FAILS NAME SHA: fetch with FAILS failing attempts first
  echo "$1" > "$t/fails"; : > "$t/calls"; rm -f "$t/cache/$2"
  fetch "$2" https://example.invalid/a.tar.gz "$3" > "$t/out" 2>&1
}
if run 3 a.tar.gz "$good" && cmp -s "$t/payload" "$t/cache/a.tar.gz" && [ "$(wc -l < "$t/calls")" = 4 ]; then
  echo "ok fetch: three failed attempts, then the pinned file"
else echo "FAIL fetch: not retried until it succeeds"; cat "$t/out"; bad=1; fi
if ! run 4 b.tar.gz "$good" && grep -q '^FAIL fetching' "$t/out" && [ ! -e "$t/cache/b.tar.gz" ] &&
   [ "$(wc -l < "$t/calls")" = 4 ]; then
  echo "ok fetch: gives up after CFRONTEND_FETCH_TRIES attempts"
else echo "FAIL fetch: the attempts are not bounded"; cat "$t/out"; bad=1; fi
wrong=$(echo other | sha256sum | cut -d' ' -f1)
if ! run 0 c.tar.gz "$wrong" && [ ! -e "$t/cache/c.tar.gz" ] && [ ! -e "$t/cache/c.tar.gz.tmp" ] &&
   [ "$(wc -l < "$t/calls")" = 4 ]; then
  echo "ok fetch: a download with another hash is retried, then refused"
else echo "FAIL fetch: a download with another hash is kept, or not retried"; cat "$t/out"; bad=1; fi
# An invalid attempt count is refused at once, not retried without end.
if ! CFRONTEND_FETCH_TRIES=many run 5 d.tar.gz "$good" && grep -q 'must be a positive integer' "$t/out" &&
   [ "$(wc -l < "$t/calls")" = 0 ]; then
  echo "ok fetch: an invalid CFRONTEND_FETCH_TRIES is refused"
else echo "FAIL fetch: an invalid CFRONTEND_FETCH_TRIES is not refused"; cat "$t/out"; bad=1; fi
if ! CFRONTEND_FETCH_TRIES=0 run 5 e.tar.gz "$good" && [ "$(wc -l < "$t/calls")" = 0 ]; then
  echo "ok fetch: CFRONTEND_FETCH_TRIES=0 is refused"
else echo "FAIL fetch: CFRONTEND_FETCH_TRIES=0 is not refused"; cat "$t/out"; bad=1; fi
exit $bad
