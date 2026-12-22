#!/usr/bin/env bash
# The round trip of the typed source tree through its JSON encoding, and
# the encoding's schema, over the whole corpus or the real code (#533):
# `--emit=typed-json-roundtrip` (encode, decode, encode again: the same
# text) and the validation of the `--emit=typed-json` output against
# docs/typed-source.schema.json (tests/json/schema.py), for every
# configuration the staged oracle runs.
#
# It runs tests/staged/run.sh (the corpus with each file's dialect and
# flags and each other configuration some suite runs it in, as
# `run.sh --list` lists them, both targets where the cross compiler is;
# or, with --realcode, every translation unit of the real code with its
# project's flags) with a wrapper of the frontend that, for each run of
# `--emit=json`, also runs `--emit=typed-json-roundtrip` and
# `--emit=typed-json` with the same flags, and then gives the oracle what
# it asked for, so the oracle's own check runs too, as
# scripts/typed-coverage.sh does. The typed JSON is kept (compressed)
# until the oracle is done, and then validated, in parallel
# ($CFRONTEND_JOBS), and removed. A program the frontend rejects has no
# tree, and is counted as such. Then it lists the kinds of the encoder
# (tests/json/typed_kinds.py) that no document of the run has, which is
# not a failure, and, but with --realcode, runs tests/json/typed_kinds.py,
# which makes each kind from a small generated input (those for the second
# target where its cross compiler is).
#
# Usage: scripts/typed-roundtrip.sh                the corpus
#        scripts/typed-roundtrip.sh --realcode     the real code
#        (any arguments are tests/staged/run.sh's)
# Env: LEAN_CFRONT (default .lake/build/bin/lean-cfront); TYPED_ROUNDTRIP_LOG,
# a directory to keep the reports in, each run's in a new directory of its
# own there (default: a temporary one, removed); CFRONTEND_JOBS (default
# 16), the validations run at once.
# Exits 1 when a round trip fails, when the typed JSON of a program
# typing accepts is not written or does not validate, when a run crashes,
# when the corpus has fewer runs than `run.sh --list` entries, when
# tests/json/typed_kinds.py fails, or when the oracle fails.
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REAL="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
REAL="$(realpath "$REAL")"
tmp="$(mktemp -d)" || exit 1
trap 'rm -rf "$tmp"' EXIT
base="${TYPED_ROUNDTRIP_LOG:-$tmp}"
mkdir -p "$base" || exit 1
logs="$(mktemp -d "$(realpath "$base")/run.XXXXXXXX")" || exit 1
[ -n "${TYPED_ROUNDTRIP_LOG:-}" ] && echo "typed round trip reports: $logs"
cat > "$tmp/lean-cfront" <<EOF
#!/usr/bin/env bash
# (The wrapper: for each --emit=json run, the round trip's status and
# diagnostics, and the typed JSON's status, in its own file of $logs, the
# typed JSON beside it, compressed; then the run asked for, and its status.)
args=(); rt=
for a in "\$@"; do
  case \$a in
    --emit=json) rt=1 ;;
    # (--erase-enums is applied to the AST after lowering: the typed tree
    # is the same without it.)
    --diagnostics=json|--erase-enums) ;;
    *) args+=("\$a") ;;
  esac
done
[ -n "\$rt" ] || exec "$REAL" "\$@"
f=\$(mktemp "$logs/r.XXXXXXXX")
{ printf '### %s ' "\$PWD"; printf '%q ' "\$@"; echo
  "$REAL" "\${args[@]}" --emit=typed-json-roundtrip 2>&1 >/dev/null | tail -5; echo "### roundtrip status \${PIPESTATUS[0]}"
  "$REAL" "\${args[@]}" -w --emit=typed-json -o "\$f.json" > /dev/null 2>&1; s=\$?
  [ \$s -eq 0 ] && { gzip -1 "\$f.json" || s=gzip; }
  rm -f "\$f.json"
  echo "### typed status \$s"; } > "\$f"
"$REAL" "\$@"
st=\$?
echo "### json status \$st" >> "\$f"
exit \$st
EOF
chmod +x "$tmp/lean-cfront"
LEAN_CFRONT="$tmp/lean-cfront" bash "$ROOT/tests/staged/run.sh" "$@" > "$tmp/oracle.log" 2>&1
ost=$?
tail -5 "$tmp/oracle.log"
# The corpus entries the oracle computes (`--list`: both targets where the
# cross compiler is): one run each.
want=
if [ "${1:-}" != --realcode ]; then
  want=$(bash "$ROOT/tests/staged/run.sh" --list 2> /dev/null | wc -l)
fi
# The validation of each typed JSON, several at a time, each batch's kinds
# in a file of its own (the batch's arguments: `$0` the directory, `$1`
# the validator, `$2` the schema, then the files, which xargs appends).
find "$logs" -name 'r.*.json.gz' -print0 |
  xargs -0 -r -n 16 -P "${CFRONTEND_JOBS:-16}" sh -c \
    'k=$(mktemp "$0/k.XXXXXXXX") && v=$1 && s=$2 && shift 2 && exec python3 -I "$v" --kinds "$k" "$s" "$@"' \
    "$logs" "$ROOT/tests/json/schema.py" "$ROOT/docs/typed-source.schema.json" \
    > "$logs/schema.log" 2>&1
vst=$?
find "$logs" -name 'r.*.json.gz' -delete
cat "$logs"/k.* 2> /dev/null > "$logs/kinds.txt"
rm -f "$logs"/k.*
python3 -I - "$logs" "$vst" "$want" "$ROOT/tests/json/typed_kinds.py" <<'PY'
import os, re, subprocess, sys
d, vst, want, kinds_py = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
runs = typed = rejected = 0
failed = []
for name in sorted(os.listdir(d)):
    if not re.fullmatch(r"r\.[A-Za-z0-9]+", name):
        continue
    with open(os.path.join(d, name), errors="replace") as f:
        lines = f.read().splitlines()
    runs += 1
    head = lines[0] if lines else "(empty report)"
    def status(prefix):
        for l in lines:
            if l.startswith(prefix):
                v = l[len(prefix):]
                return int(v) if v.isdigit() else v
        return None
    rst, tst, jst = status("### roundtrip status "), status("### typed status "), status("### json status ")
    diags = [l for l in lines if not l.startswith("### ")]
    internal = any("internal." in l for l in diags)
    # The round trip passes (0), or the frontend rejects the program (1,
    # with its diagnostics and no internal one, and the typed JSON is not
    # written either); the run asked for ends as the frontend ends.
    if rst == 0 and tst == 0 and jst in (0, 1):
        typed += 1
    elif rst == 1 and tst == 1 and not internal and jst == 1:
        rejected += 1
    else:
        why = "; ".join(diags[-2:]) if diags else ""
        failed.append(f"{head} (round trip {rst}, typed JSON {tst}, run {jst}) {why}"[:600])
print(f"typed round trip: {runs} runs, {typed} typed trees round-tripped ({rejected} rejected by the frontend)")
for h in failed[:30]:
    print(f"FAIL {h}")
if failed:
    print(f"FAIL {len(failed)} runs failed the round trip")
bad = bool(failed)
with open(os.path.join(d, "schema.log"), errors="replace") as f:
    slog = f.read().splitlines()
fails = [l for l in slog if l.startswith("FAIL ")]
for l in fails[:30]:
    m = re.match(r"FAIL (\S+?)\.json\.gz: (.*)", l)
    if m and os.path.exists(m.group(1)):
        with open(m.group(1), errors="replace") as f:
            l = f"FAIL schema: {f.readline().strip()}: {m.group(2)}"
    print(l[:600])
if fails or vst != 0:
    print(f"FAIL {len(fails)} typed JSON documents do not validate (validator status {vst})")
    for l in [l for l in slog if not l.startswith("FAIL ")][:10]:
        print(f"    {l}")
    bad = True
else:
    print(f"typed schema: {typed} typed JSON documents validate against docs/typed-source.schema.json")
if want and runs < int(want):
    print(f"FAIL {runs} runs for the {want} entries run.sh --list gives")
    bad = True
r = subprocess.run([sys.executable, "-I", kinds_py, "--missing", os.path.join(d, "kinds.txt")],
                   capture_output=True, text=True)
gaps = r.stdout.splitlines()
print(f"typed kinds: {len(gaps)} kinds of the encoder that no document of the run has"
      + (" (tests/json/typed_kinds.py makes each)" if gaps else ""))
for l in gaps:
    print(f"    {l}")
if r.returncode != 0:
    print(f"FAIL tests/json/typed_kinds.py --missing: {r.stdout.strip()} {r.stderr.strip()}")
    bad = True
sys.exit(1 if bad else 0)
PY
pst=$?
# And, but with --realcode, every kind of the encoder from the small inputs
# (with the second target's, where its cross compiler is).
kst=0
if [ "${1:-}" != --realcode ]; then
  python3 -I "$ROOT/tests/json/typed_kinds.py" "$REAL" | tail -12; kst=${PIPESTATUS[0]}
  [ "$kst" -eq 0 ] || echo "FAIL: tests/json/typed_kinds.py failed (exit $kst)"
fi
[ $ost -eq 0 ] || echo "FAIL: tests/staged/run.sh failed (exit $ost)"
[ $ost -eq 0 ] && [ $pst -eq 0 ] && [ "$kst" -eq 0 ]
