#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
#
# The kernel benchmark of issue #269: `WellTyped` of a frozen unit that
# includes <lean/lean.h> (the toolchain's, with the host's GCC and glibc
# headers: $GCC, default gcc)
# and defines FNV-1a, by `decide +kernel` on the checker. Too slow for
# `lake test`; run by hand (docs/INTERFACE.md, *Proofs by reduction*,
# records the numbers):
#
#   tests/perf/kernel-wt.sh [single|parts|both]   (default: both)
#
# `single` times one `decide +kernel` of `checkWellTyped` (through
# `Check.wellTyped_of_isOk`); `parts` times the compositional entry
# (`Check.wellTyped_of_parts`), one module per part, and reports the
# largest part and the sum. Each `lean` run is timed alone, under a
# memory cap (systemd-run, MemoryMax=32G, no swap, 900 s), with
# /usr/bin/time -v for the wall time and the peak resident memory. The
# consumer package is made in a directory of its own under $TMPDIR (or
# /var/tmp), and removed afterwards (KEEP=1 keeps it).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
MODE="${1:-both}"
BASE="${TMPDIR:-/var/tmp}"
WORK="$(mktemp -d "$BASE/kernel-wt.XXXXXX")"
[ "${KEEP:-0}" = 1 ] && echo "work directory: $WORK" || trap 'rm -rf "$WORK"' EXIT
export CFRONTEND_ROOTS=

(cd "$ROOT" && lake build lean-cfront lean-cfront-embed LeanCFrontendEmbed LeanCFrontend.Check.Parts > "$WORK/build.log" 2>&1) ||
  { tail -20 "$WORK/build.log"; echo "FAIL building the frontend"; exit 1; }
EXE="$ROOT/.lake/build/bin/lean-cfront-embed"
SYSROOT="$(cd "$ROOT" && lake env printenv LEAN_SYSROOT)"

C="$WORK/consumer"
mkdir -p "$C/c/src" "$C/Consumer"
cp "$ROOT/lean-toolchain" "$C/"
cat > "$C/lakefile.lean" <<EOF
import Lake
open Lake DSL
package consumer
require LeanCFrontend from "$ROOT"
lean_lib Consumer
EOF
cat > "$C/c/embed.json" <<'EOF'
{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"gnu17",
 "roots":[{"name":"src","package":"src","search":false},
          {"name":"lean","system":true,"toolchain":"include"},
          {"name":"frontend"},
          {"name":"gcc","system":true},
          {"name":"usr","system":true}],
 "source":"src"}
EOF
GCCINC="$("${GCC:-gcc}" -print-file-name=include)"
printf '{"format":"cfrontend/roots","version":1,"roots":{"gcc":"%s","usr":"/usr/include"}}\n' "$GCCINC" > "$C/c/embed.local.json"
cat > "$C/c/src/fnv.c" <<'EOF'
#include <lean/lean.h>
uint32_t fnv1a(const uint8_t *p, size_t n) {
  uint32_t h = 2166136261u;
  for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 16777619u; }
  return h;
}
EOF
cat > "$C/Consumer/Lit.lean" <<'EOF'
import LeanCFrontendEmbed
import LeanCFrontend.Check.Parts
open LeanCFrontend
noncomputable def lit : Embed.Included := include_c "fnv.c" using "../c/embed.json"
EOF
(cd "$C" && "$EXE" update --sysroot "$SYSROOT" c/embed.json fnv.c > "$WORK/update.log" 2>&1) ||
  { cat "$WORK/update.log"; echo "FAIL update"; exit 1; }
# Built with Lake's artifact cache off, as the measured runs are, so that
# they find every import up to date and time only their own module.
(cd "$C" && LAKE_ARTIFACT_CACHE=false lake build Consumer.Lit > "$WORK/lit.log" 2>&1) ||
  { tail -20 "$WORK/lit.log"; echo "FAIL building the literal"; exit 1; }

# measure <name> <command...>: one capped, timed run of the command in the
# consumer, with Lake's artifact cache off (every run builds afresh, and
# the scratch outputs are not kept).
measure() {
  local name=$1 t; shift
  t=$(mktemp -d "$BASE/kernel-wt-lean.XXXXXX")
  if (cd "$C" && TMPDIR="$t" LAKE_ARTIFACT_CACHE=false systemd-run --user --scope --quiet -p MemoryMax=32G \
        -p MemorySwapMax=0 /usr/bin/time -v timeout 900 "$@" > "$WORK/$name.log" 2>&1); then
    local wall rss user
    wall=$(sed -n 's/.*Elapsed (wall clock) time (h:mm:ss or m:ss): //p' "$WORK/$name.log")
    rss=$(sed -n 's/.*Maximum resident set size (kbytes): //p' "$WORK/$name.log")
    user=$(sed -n 's/.*User time (seconds): //p' "$WORK/$name.log")
    # A run that built anything but its own module timed that build too.
    if grep -E '(Built|Compiled) ' "$WORK/$name.log" | grep -qv ' Consumer'; then
      echo "FAIL $name: the run built other modules too (see $WORK/$name.log)"; exit 1
    fi
    echo "$name: wall $wall, user $user s, peak RSS $((rss / 1024)) MB"
    echo "$name $(echo "$wall" | awk -F: '{ s = 0; for (i = 1; i <= NF; i++) s = s * 60 + $i; print s }') $((rss / 1024))" >> "$WORK/results"
  else
    rm -rf "$t"; tail -20 "$WORK/$name.log"; echo "FAIL $name"; exit 1
  fi
  rm -rf "$t"
}

if [ "$MODE" = single ] || [ "$MODE" = both ]; then
  cat > "$C/Consumer/Single.lean" <<'EOF'
import Consumer.Lit
open LeanCFrontend
set_option maxHeartbeats 0 in
theorem wt : Check.WellTyped .x86_64_linux lit.elaborated.program :=
  Check.wellTyped_of_isOk (by decide +kernel)
EOF
  measure single lake lean Consumer/Single.lean
fi

if [ "$MODE" = parts ] || [ "$MODE" = both ]; then
  # The parts' modules (tests/perf/kernel-parts.py), with the program's
  # sizes from the JSON encoding of the same unit; each part is built (and
  # timed) alone, then the module that assembles them.
  "$ROOT/.lake/build/bin/lean-cfront" -std=gnu17 -w -I "$SYSROOT/include" --emit=json -o "$WORK/unit.json" \
    "$C/c/src/fnv.c" || { echo "FAIL the JSON encoding of the unit"; exit 1; }
  read -r ng nf nsg nsf < <(python3 -I -c 'import json, sys
p = json.load(open(sys.argv[1]))
print(*(len(p.get(k, [])) for k in ("globals", "functions", "sharedGlobals", "sharedFunctions")))' "$WORK/unit.json")
  echo "unit: $ng objects, $nf functions, $nsg and $nsf other names; chunks of ${CHUNK:-64}"
  python3 -I "$ROOT/tests/perf/kernel-parts.py" "$C" "${CHUNK:-64}" "$ng" "$nf" "$nsg" "$nsf"
  for m in $(cat "$C/parts.list"); do measure "part-$m" lake build "Consumer.Parts.$m"; done
  measure assemble lake build Consumer.Parts.All
  awk '/^part-/ { if ($2 > mx) { mx = $2; mn = $1 } s += $2; if ($3 > r) { r = $3; rn = $1 } }
       END { printf "parts: largest %s %.2f s; sum %.2f s; largest peak RSS %s %d MB\n", mn, mx, s, rn, r }' "$WORK/results"
fi
