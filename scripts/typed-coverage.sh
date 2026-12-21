#!/usr/bin/env bash
# The coverage check of the typed source tree (`--emit=typed-coverage`,
# LeanCFrontend/TypedSource/Coverage.lean, issue #514) over the whole
# corpus or the real code: every construct of the syntax tree kept as
# written, with its span.
#
# It runs tests/staged/run.sh (the corpus with each file's dialect and
# flags, both targets; or, with --realcode, every translation unit of the
# real code with its project's flags) with a wrapper of the frontend that
# also runs `--emit=typed-coverage` with the same flags for each run of
# `--emit=json`, and then gives the oracle what it asked for, so the
# oracle's own check runs too. Then it lists, by construct, what the tree
# does not keep, and the files where it is (at most 5 places for each
# construct), and what the check leaves out, by kind (a file the frontend
# rejects is not counted: it has no tree).
#
# Usage: scripts/typed-coverage.sh                the corpus, default target
#        scripts/typed-coverage.sh --realcode     the real code
#        (any arguments are tests/staged/run.sh's)
# Env: LEAN_CFRONT (default .lake/build/bin/lean-cfront); TYPED_COVERAGE_LOG,
# a directory to keep the reports in (default: a temporary one, removed).
# Exits 1 when some construct is not kept, or the oracle fails.
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REAL="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
REAL="$(realpath "$REAL")"
tmp="$(mktemp -d)" || exit 1
trap 'rm -rf "$tmp"' EXIT
logs="${TYPED_COVERAGE_LOG:-$tmp/logs}"
mkdir -p "$logs" || exit 1
logs="$(realpath "$logs")"
cat > "$tmp/lean-cfront" <<EOF
#!/usr/bin/env bash
# (The wrapper: the coverage report of each --emit=json run, in its own
# file of $logs, then the run asked for.)
args=(); cov=
for a in "\$@"; do
  case \$a in
    --emit=json) cov=1; args+=(--emit=typed-coverage) ;;
    --diagnostics=json) ;;
    *) args+=("\$a") ;;
  esac
done
if [ -n "\$cov" ]; then
  f=\$(mktemp "$logs/r.XXXXXXXX")
  { printf '### %s ' "\$PWD"; printf '%q ' "\$@"; echo
    "$REAL" "\${args[@]}" 2>/dev/null; echo "### status \$?"; } > "\$f"
fi
exec "$REAL" "\$@"
EOF
chmod +x "$tmp/lean-cfront"
LEAN_CFRONT="$tmp/lean-cfront" bash "$ROOT/tests/staged/run.sh" "$@" > "$tmp/oracle.log" 2>&1
ost=$?
tail -5 "$tmp/oracle.log"
python3 -I - "$logs" <<'PY'
import os, re, sys
from collections import defaultdict
d = sys.argv[1]
gaps = defaultdict(list)
left = defaultdict(int)
runs = kept = rejected = 0
checked = 0
for name in sorted(os.listdir(d)):
    with open(os.path.join(d, name), errors="replace") as f:
        lines = f.read().splitlines()
    if not lines:
        continue
    runs += 1
    head = lines[0]
    summary = [l for l in lines if l.startswith("typed coverage: ")]
    if not summary:
        rejected += 1
        continue
    checked += int(re.match(r"typed coverage: (\d+)", summary[0]).group(1))
    ok = True
    for l in lines:
        m = re.match(r"(.*?): not kept: (.*?) \((.*?)\): (.*)$", l)
        if m:
            ok = False
            gaps[m.group(2)].append((m.group(1), m.group(3), m.group(4), head))
        m = re.match(r"left out: (\d+) (.*)$", l)
        if m:
            left[m.group(2)] += int(m.group(1))
    kept += ok
print(f"typed coverage: {runs} runs, {runs - rejected} typed ({rejected} rejected by the frontend), "
      f"{checked} constructs checked, {kept} runs with every construct kept")
for k in sorted(gaps, key=lambda k: -len(gaps[k])):
    print(f"NOT KEPT {len(gaps[k])}: {k}")
    seen = set()
    for (where, ctx, src, head) in gaps[k]:
        if len(seen) >= 5:
            break
        if where in seen:
            continue
        seen.add(where)
        print(f"    {where} ({ctx}): {src}")
for k in sorted(left, key=lambda k: -left[k]):
    print(f"left out {left[k]}: {k}")
sys.exit(1 if gaps else 0)
PY
pst=$?
[ $ost -eq 0 ] || echo "FAIL: tests/staged/run.sh failed (exit $ost)"
[ $ost -eq 0 ] && [ $pst -eq 0 ]
