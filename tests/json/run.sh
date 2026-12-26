#!/usr/bin/env bash
# The JSON interface (PLAN.md, Outputs and Diagnostics: machine-readable
# output).
#  1. The schema validator's self-test: tests/json/sample.c's encoding is
#     valid, and corrupted copies of it are rejected.
#  2. Every program of the corpus (tests/json, tests/elab/ok, tests/layout,
#     tests/staticdata, tests/cli/jumps.c, tests/interp/progs,
#     tests/emitc/progs, and each unit of tests/emitc/multi), in every
#     dialect it is written for:
#     - `--emit=json-roundtrip` passes: decode (encode p) = p;
#     - the `--emit=json` output validates against docs/ast.schema.json;
#     - `--decode-json` reads it back: with --emit=json it reproduces the
#       file byte for byte, and its summary is that of --emit=summary.
#     Those of tests/json/permissive are encoded with -fpermissive.
#     - the typed source tree (`--emit=typed-json`, PLAN.md, Staged
#       elaboration) round-trips (`--emit=typed-json-roundtrip`) and
#       validates against docs/typed-source.schema.json, which
#       tests/json/typed_schema.py derives from docs/ast.schema.json (and
#       the check that it is up to date, and that it rejects an expression
#       without a span), and keeps every construct of the program as
#       written, with its span (`--emit=typed-coverage`,
#       LeanCFrontend/TypedSource/Coverage.lean; scripts/typed-coverage.sh
#       runs it on the whole corpus and the real code), those of
#       tests/json/permissive too;
#     - every kind of the typed tree's encoding is made by one of the small
#       inputs tests/json/typed_kinds.py generates, round-trips and
#       validates (scripts/typed-roundtrip.sh runs the round trip and the
#       schema on the whole corpus, in every configuration, and the real
#       code).
#     Then the rest of the corpus (#585): every C file of it, in every
#     configuration some suite elaborates it in (tests/staged/run.sh
#     --list), passes `--emit=json-roundtrip` or is rejected by the
#     frontend; and each program of several translation units
#     (tests/emitc/multi, tests/interp/multi, with and without
#     --erase-enums, and the integration fixtures), linked, round-trips,
#     validates and is reproduced by `--decode-json`.
#  3. The decoder refuses other versions and formats, malformed JSON and
#     corrupted encodings, each with its diagnostic identifier.
#  4. Every must-fail test of tests/elab/fail, with --diagnostics=json: each
#     line validates against docs/diagnostics.schema.json, the expected
#     identifier is among them, and the exit status is 1.
# In the quick tier of scripts/test.sh (CFRONTEND_QUICK=1), 2 leaves out the
# runnable corpora (tests/interp/progs and tests/emitc/progs, which the
# full tier covers) and round-trips every eighth entry of the rest of the
# corpus, and 4 checks every eighth must-fail test.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
SCHEMA="python3 -I $ROOT/tests/json/schema.py"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
fail=0; pass=0
ok() { pass=$((pass+1)); }
bad() { echo "FAIL $*"; fail=1; }

# 1.
"$BIN" --emit=json -o "$WORK/sample.json" "$ROOT/tests/json/sample.c" 2> /dev/null || bad "sample.c does not encode"
if $SCHEMA --self-test "$ROOT/docs/ast.schema.json" "$WORK/sample.json"; then ok; else fail=1; fi

# 2. The dialects of a program: a `/* dialects: ... */` line, or a
# `/* lean-cfront: -std=STD */` first line, or gnu17.
dialects_of() {
  local d
  d=$(sed -n 's|^/\* dialects: \(.*\) \*/$|\1|p' "$1" | head -1)
  [ -z "$d" ] && d=$(head -1 "$1" | sed -n 's|.*lean-cfront: -std=\([a-z0-9]*\).*|\1|p')
  echo "${d:-gnu17}"
}
jsons=()
tjsons=()
n=0
corpus=("$ROOT"/tests/json/*.c "$ROOT"/tests/elab/ok/*.c "$ROOT"/tests/layout/*.c
        "$ROOT"/tests/staticdata/*.c "$ROOT/tests/cli/jumps.c")
if [ "${CFRONTEND_QUICK:-}" != 1 ]; then
  corpus+=("$ROOT"/tests/interp/progs/*.c "$ROOT"/tests/emitc/progs/*.c)
fi
corpus+=("$ROOT"/tests/emitc/multi/*/*.c)
for f in "${corpus[@]}"; do
  for std in $(dialects_of "$f"); do
    name="$(basename "$(dirname "$f")")-$(basename "$f" .c)-$std"
    case "$f" in */multi/*) name="multi-$name" ;; esac
    n=$((n+1))
    j="$WORK/$name.json"
    if ! out=$("$BIN" -std="$std" -w --emit=json-roundtrip "$f" 2>&1); then
      bad "$name: json round trip:"; echo "$out" | head -5; continue
    fi
    "$BIN" -std="$std" -w --emit=json -o "$j" "$f" || { bad "$name: --emit=json"; continue; }
    jsons+=("$j")
    if ! out=$("$BIN" -std="$std" -w --emit=typed-json-roundtrip "$f" 2>&1); then
      bad "$name: typed json round trip:"; echo "$out" | head -5; continue
    fi
    "$BIN" -std="$std" -w --emit=typed-json -o "$WORK/$name.typed.json" "$f" \
      || { bad "$name: --emit=typed-json"; continue; }
    if ! out=$("$BIN" -std="$std" -w --emit=typed-coverage "$f" 2>&1); then
      bad "$name: the typed source tree does not keep every construct as written:"
      echo "$out" | grep -v '^left out' | head -5; continue
    fi
    tjsons+=("$WORK/$name.typed.json")
    if ! "$BIN" --decode-json --emit=json -o "$WORK/re.json" "$j" > /dev/null 2> "$WORK/err" \
        || ! cmp -s "$j" "$WORK/re.json"; then
      bad "$name: --decode-json --emit=json does not reproduce the encoding"; head -3 "$WORK/err"; continue
    fi
    # Both summaries must succeed (and say something) before they are compared.
    if ! "$BIN" -std="$std" -w --emit=summary -o "$WORK/s1.txt" "$f" 2> "$WORK/err" || [ ! -s "$WORK/s1.txt" ]; then
      bad "$name: --emit=summary failed"; head -3 "$WORK/err"; continue
    fi
    if ! "$BIN" --decode-json -o "$WORK/s2.txt" "$j" 2> "$WORK/err" || [ ! -s "$WORK/s2.txt" ]; then
      bad "$name: --decode-json failed"; head -3 "$WORK/err"; continue
    fi
    if ! diff <(tail -n +2 "$WORK/s1.txt") <(tail -n +2 "$WORK/s2.txt") > "$WORK/diff"; then
      bad "$name: the decoded program's summary differs:"; head -10 "$WORK/diff"; continue
    fi
    ok
  done
done
# Programs that elaborate only with -fpermissive (tests/json/permissive):
# the round trip and the schema, as above.
for f in "$ROOT"/tests/json/permissive/*.c; do
  name="permissive-$(basename "$f" .c)"
  j="$WORK/$name.json"
  if ! out=$("$BIN" -fpermissive -w --emit=json-roundtrip "$f" 2>&1); then
    bad "$name: json round trip:"; echo "$out" | head -5; continue
  fi
  "$BIN" -fpermissive -w --emit=json -o "$j" "$f" || { bad "$name: --emit=json"; continue; }
  jsons+=("$j")
  if ! out=$("$BIN" -fpermissive -w --emit=typed-json-roundtrip "$f" 2>&1); then
    bad "$name: typed json round trip:"; echo "$out" | head -5; continue
  fi
  "$BIN" -fpermissive -w --emit=typed-json -o "$WORK/$name.typed.json" "$f" \
    || { bad "$name: --emit=typed-json"; continue; }
  tjsons+=("$WORK/$name.typed.json")
  if ! out=$("$BIN" -fpermissive -w --emit=typed-coverage "$f" 2>&1); then
    bad "$name: the typed source tree does not keep every construct as written:"
    echo "$out" | grep -v '^left out' | head -5; continue
  fi
  if ! "$BIN" --decode-json --emit=json -o "$WORK/re.json" "$j" > /dev/null 2> "$WORK/err" \
      || ! cmp -s "$j" "$WORK/re.json"; then
    bad "$name: --decode-json --emit=json does not reproduce the encoding"; head -3 "$WORK/err"; continue
  fi
  ok
done
# The rest of the corpus (#585: PLAN.md, Testing 6, `decode (encode p) = p`
# on every corpus program): every C file of the corpus in every
# configuration some suite elaborates it in, as tests/staged/run.sh --list
# lists them (the file's dialect and its suite's flags, and each other
# configuration, `PATH@OPTS`; the second target's too, with the cross
# compiler), each run as the staged oracle runs it (in its directory; the
# `manifest` rule's files in the manifest's directory, by their paths from
# there; the `lean` rule's -I@LEANINC@ the Lean toolchain's headers), passes
# `--emit=json-roundtrip`, several at a time ($CFRONTEND_JOBS). A program
# the frontend rejects (exit 1, with an error diagnostic of the program's,
# `file:line:col: error: ... [id]`, and no failure of the frontend's own)
# has no AST, and is counted as such. In the quick tier, every eighth entry.
if ! bash "$ROOT/tests/staged/run.sh" --list > "$WORK/list" 2> "$WORK/err"; then
  bad "tests/staged/run.sh --list failed:"; head -5 "$WORK/list" "$WORK/err"
fi
# (As the oracle runs them: without the include-path variables, which no
# suite's configuration has; the Lean headers $STAGED_LEAN_INCLUDE, or the
# toolchain's; the binary by its absolute path, as the runs change
# directory.)
unset CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH OBJC_INCLUDE_PATH
LEANINC=${STAGED_LEAN_INCLUDE:-}
if [ -z "$LEANINC" ]; then
  LEANINC=$(cd "$ROOT" && lean --print-prefix 2> /dev/null) && LEANINC=$LEANINC/include || LEANINC=
fi
[ -f "$LEANINC/lean/lean.h" ] || LEANINC=
case $BIN in */*) BIN=$(realpath -m "$BIN") ;; esac
AARCH64_CC="${AARCH64_CC:-aarch64-linux-gnu-gcc}"
export ROOT BIN LEANINC AARCH64_CC
# rt_entry LINE: `ok KEY`, `rejected KEY` or `FAIL KEY: ...`.
rt_entry() {
  local line=$1 tgt=() key opts f d b out st fl
  case $line in "aarch64-linux "*)
    line=${line#aarch64-linux }; tgt=(--target=aarch64-linux --cc="$AARCH64_CC") ;;
  esac
  key=${line%%$'\t'*}; opts=${line#*$'\t'}; f=${key%%@*}
  case $opts in *@LEANINC@*)
    [ -n "$LEANINC" ] || { echo "FAIL ${tgt[0]:+aarch64-linux }$key: no Lean toolchain headers (lean --print-prefix)"; return; }
    opts=${opts//@LEANINC@/$LEANINC} ;;
  esac
  read -r -a fl <<< "$opts"
  d=$ROOT/$(dirname "$f"); b=$(basename "$f")
  # (The `manifest` rule of tests/staged/run.sh: the base entry of a
  # primary file of tests/embed/fixture/c, whose -I flags are the
  # manifest's directory's.)
  case $key in tests/embed/fixture/c/src/*.c) d=$ROOT/tests/embed/fixture/c; b=src/$b ;; esac
  out=$(cd "$d" && timeout 300 "$BIN" "${tgt[@]}" "${fl[@]}" -w --emit=json-roundtrip "$b" 2>&1); st=$?
  key="${tgt[0]:+aarch64-linux }$key"
  if [ $st = 0 ]; then echo "ok $key"; return; fi
  if [ $st = 1 ] && printf '%s\n' "$out" | grep -qE ':[0-9]+:[0-9]+: error: .*\[[a-z0-9.-]+\]$' &&
     ! printf '%s\n' "$out" | grep -qE 'internal\.[a-z]|uncaught exception|PANIC|[Ss]tack overflow|Segmentation fault|^lean-cfront: error: '; then
    echo "rejected $key"; return
  fi
  echo "FAIL $key: json round trip (exit $st): $(printf '%s' "$out" | head -3 | tr '\n' ' ' | cut -c1-400)"
}
export -f rt_entry
if [ "${CFRONTEND_QUICK:-}" = 1 ]; then awk 'NR % 8 == 1' "$WORK/list" > "$WORK/list.run"
else cp "$WORK/list" "$WORK/list.run"; fi
tr '\n' '\0' < "$WORK/list.run" |
  xargs -0 -r -P "${CFRONTEND_JOBS:-16}" -I{} bash -c 'rt_entry "$1"' _ {} > "$WORK/rt.txt"
lrt=$(grep -c '^ok ' "$WORK/rt.txt"); lrej=$(grep -c '^rejected ' "$WORK/rt.txt")
if grep -q '^FAIL ' "$WORK/rt.txt"; then
  grep '^FAIL ' "$WORK/rt.txt" | head -20; fail=1
elif [ "$(wc -l < "$WORK/rt.txt")" != "$(wc -l < "$WORK/list.run")" ] || [ ! -s "$WORK/list.run" ]; then
  bad "the corpus round trip: $(wc -l < "$WORK/rt.txt") results for $(wc -l < "$WORK/list.run") entries"
else
  echo "ok the corpus in every configuration: $lrt of $(wc -l < "$WORK/list.run") entries round-trip, $lrej rejected"; ok
fi
# The programs of several translation units, linked as their suites link
# them (tests/emitc/multi, tests/interp/multi, also with --erase-enums but
# for those whose run is undefined, `expect-ub`, as tests/interp/run.sh,
# and the integration fixtures), for each target (the second with the
# cross compiler) that the program's `targets` file lists, if it has one:
# the round trip, the encoding (validated with the others, below), and
# --decode-json reproducing it. A linked program that is not well typed
# (`link.incompatible`: common symbols of one name and different types,
# tests/emitc/multi/common, or a call between units that the run reports
# as undefined, tests/interp/multi/ub_*) has no JSON output, and is counted
# as rejected.
targets=(x86_64-linux)
command -v "$AARCH64_CC" > /dev/null 2>&1 && targets+=(aarch64-linux)
nl=0; nlrej=0
for d in "$ROOT"/tests/emitc/multi/*/ "$ROOT"/tests/interp/multi/*/ "$ROOT"/tests/integration/fixture*/; do
  modes=(plain)
  case $d in */interp/multi/*) [ -e "$d/expect-ub" ] || modes=(plain erase) ;; esac
  units=("$d"*.c)
  for tgt in "${targets[@]}"; do
    [ ! -f "$d/targets" ] || grep -qx "$tgt" "$d/targets" || continue
    tflags=(); [ "$tgt" = aarch64-linux ] && tflags=(--target=aarch64-linux --cc="$AARCH64_CC")
    for mode in "${modes[@]}"; do
      flags=("${tflags[@]}" -w); [ $mode = erase ] && flags+=(--erase-enums)
      name="linked-$tgt-$(basename "$(dirname "$d")")-$(basename "$d")-$mode"
      nl=$((nl+1))
      out=$("$BIN" "${flags[@]}" --emit=json-roundtrip "${units[@]}" 2>&1); st=$?
      if [ $st = 1 ] && printf '%s\n' "$out" | grep -qF '[link.incompatible]' &&
         ! printf '%s\n' "$out" | grep -qE 'internal\.[a-z]'; then
        nlrej=$((nlrej+1)); continue
      elif [ $st != 0 ]; then
        bad "$name: json round trip:"; echo "$out" | head -5; continue
      fi
      j="$WORK/$name.json"
      "$BIN" "${flags[@]}" --emit=json -o "$j" "${units[@]}" || { bad "$name: --emit=json"; continue; }
      jsons+=("$j")
      if ! "$BIN" --decode-json --emit=json -o "$WORK/re.json" "$j" > /dev/null 2> "$WORK/err" \
          || ! cmp -s "$j" "$WORK/re.json"; then
        bad "$name: --decode-json --emit=json does not reproduce the encoding"; head -3 "$WORK/err"; continue
      fi
      ok
    done
  done
done
echo "ok $nl linked programs of several translation units: $((nl-nlrej)) round-trip, $nlrej rejected (not well typed)"
if $SCHEMA "$ROOT/docs/ast.schema.json" "${jsons[@]}"; then
  echo "ok ${#jsons[@]} encodings validate against the schema"; ok
else fail=1; fi
if python3 -I "$ROOT/tests/json/typed_schema.py" --check "$ROOT/docs/ast.schema.json" \
    "$ROOT/docs/typed-source.schema.json"; then ok; else fail=1; fi
if $SCHEMA "$ROOT/docs/typed-source.schema.json" "${tjsons[@]}"; then
  echo "ok ${#tjsons[@]} typed source trees validate against their schema"; ok
else fail=1; fi
# Every kind of the typed tree's encoding, from small generated inputs:
# made, round-tripped and valid (tests/json/typed_kinds.py, #533).
if out=$(python3 -I "$ROOT/tests/json/typed_kinds.py" "$BIN" 2>&1); then echo "$out" | tail -2; ok
else echo "$out" | head -20; bad "tests/json/typed_kinds.py"; fi
# The typed schema check must be able to fail: an expression without its
# span, and an AST encoding, are rejected.
python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
def strip(x):
    if isinstance(x, dict):
        if "span" in x: del x["span"]; return True
        return any(strip(v) for v in x.values())
    if isinstance(x, list): return any(strip(v) for v in x)
    return False
assert strip(d["functions"])
json.dump(d, open(sys.argv[2], "w"))' "$WORK/json-sample-gnu17.typed.json" "$WORK/bad.typed.json"
if $SCHEMA "$ROOT/docs/typed-source.schema.json" "$WORK/bad.typed.json" > /dev/null 2>&1; then
  bad "the typed schema accepted an expression without a span"; else ok; fi
if $SCHEMA "$ROOT/docs/typed-source.schema.json" "$WORK/json-sample-gnu17.json" > /dev/null 2>&1; then
  bad "the typed schema accepted an AST encoding"; else ok; fi
# A stmtExprValue only as a statement expression's value: in parentheses,
# it is rejected.
python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
def wrap(x):
    if isinstance(x, dict):
        v = x.get("value")
        if x.get("kind") == "stmtExpr" and isinstance(v, dict) and v.get("kind") == "stmtExprValue":
            x["value"] = {"kind": "paren", "type": v["type"], "cat": v["cat"], "loc": v["loc"],
                          "span": v["span"], "e": v}
            return True
        return any(wrap(y) for y in x.values())
    if isinstance(x, list): return any(wrap(y) for y in x)
    return False
assert wrap(d["functions"])
json.dump(d, open(sys.argv[2], "w"))' "$WORK/json-temps-gnu17.typed.json" "$WORK/bad.typed.json"
if $SCHEMA "$ROOT/docs/typed-source.schema.json" "$WORK/bad.typed.json" > /dev/null 2>&1; then
  bad "the typed schema accepted a stmtExprValue in parentheses"; else ok; fi
# A compoundOperand only in the lowering of an atomic compound assignment,
# and rhs only in that of one with rhs (#660): as a call's argument, and as
# rhs in an increment's lowering, it is rejected, as the decoder rejects it.
printf '_Atomic int a; int g(int);\nvoid f(void) { a++; a += 2; g(5); }\n' > "$WORK/operands.c"
if "$BIN" --emit=typed-json -o "$WORK/operands.typed.json" "$WORK/operands.c" \
    && $SCHEMA "$ROOT/docs/typed-source.schema.json" "$WORK/operands.typed.json" > /dev/null; then ok
else bad "the typed JSON of atomic compound assignments does not validate"; fi
for how in argument rhs; do
  python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
how = sys.argv[3]
def change(x):
    if isinstance(x, dict):
        if how == "argument" and x.get("kind") == "call":
            x["args"][0] = {"kind": "compoundOperand", "operand": "lhs"}
            return True
        if how == "rhs" and x.get("kind") == "atomicCompound" and x.get("rhs") is None:
            def mark(y):
                if isinstance(y, dict):
                    if y.get("kind") == "compoundOperand": y["operand"] = "rhs"; return True
                    return any(mark(z) for z in y.values())
                if isinstance(y, list): return any(mark(z) for z in y)
                return False
            return mark(x["value"])
        return any(change(y) for y in x.values())
    if isinstance(x, list): return any(change(y) for y in x)
    return False
assert change(d["functions"])
json.dump(d, open(sys.argv[2], "w"))' "$WORK/operands.typed.json" "$WORK/bad.typed.json" "$how"
  if $SCHEMA "$ROOT/docs/typed-source.schema.json" "$WORK/bad.typed.json" > /dev/null 2>&1; then
    bad "the typed schema accepted a compoundOperand ($how)"; else ok; fi
done

# The temporaries lowering makes and names (tests/json/temps.c, docs/AST.md,
# What typing makes): the typed tree has each by its id (`%`, the kind's
# letter, its number in its function and role, `@` and its definition's
# place) and none of their names, and the AST has the names, the ids'
# kinds and numbers (`__vla_bound.N` for `%bN@D`); on AArch64 (with the cross compiler, as
# tests/elab/run.sh) a va_list copy too, which validates against the
# typed schema.
temps_check() {  # temps_check TYPED AST KINDS
  python3 -I -c '
import json, re, sys
t, a = open(sys.argv[1]).read(), open(sys.argv[2]).read()
base = {"b": "__vla_bound", "e": "__stmt_expr_value", "l": "__va_list", "r": "__range",
        "t": "__atomic_tmp", "v": "__atomic_val"}
names = re.compile(r"(%s)\.s?f?[0-9]+" % "|".join(base.values()))
ids = set(re.findall(r"\"%([a-z])(s?f?[0-9]+)@[0-9]+\"", t))
want = {base[k] + "." + n for k, n in ids}
have = {m.group(0) for m in names.finditer(a)}
ok = {k for k, _ in ids} == set(sys.argv[3]) and want == have and not names.search(t)
sys.exit(0 if ok else 1)' "$1" "$2" "$3"
}
if temps_check "$WORK/json-temps-gnu17.typed.json" "$WORK/json-temps-gnu17.json" bertv; then ok
else bad "temps.c: the typed tree's ids are not the AST's temporaries"; fi
AARCH64_CC="${AARCH64_CC:-aarch64-linux-gnu-gcc}"
if command -v "$AARCH64_CC" > /dev/null 2>&1; then
  a64=(--target=aarch64-linux --cc="$AARCH64_CC" -w)
  if "$BIN" "${a64[@]}" --emit=typed-json-roundtrip "$ROOT/tests/json/temps.c" > /dev/null \
      && "$BIN" "${a64[@]}" --emit=typed-json -o "$WORK/temps64.typed.json" "$ROOT/tests/json/temps.c" \
      && "$BIN" "${a64[@]}" --emit=json -o "$WORK/temps64.json" "$ROOT/tests/json/temps.c" \
      && grep -qF '"kind":"vaListCopy"' "$WORK/temps64.typed.json" \
      && $SCHEMA "$ROOT/docs/typed-source.schema.json" "$WORK/temps64.typed.json" > /dev/null \
      && temps_check "$WORK/temps64.typed.json" "$WORK/temps64.json" belrtv; then ok
  else bad "temps.c on aarch64-linux: the va_list copy"; fi
else
  echo "skip temps.c on aarch64-linux: no $AARCH64_CC"
fi

# Initialisation steps are in initialiser-list order (tests/json/init_order.c).
if python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
def walk(x):
    if isinstance(x, dict):
        if x.get("kind") == "init": yield x["steps"]
        if x.get("kind") == "compoundLit": yield x["init"]
        for v in x.values(): yield from walk(v)
    elif isinstance(x, list):
        for v in x: yield from walk(v)
def shape(s):
    return s["kind"][0] + ".".join(str(p["index"]) for p in s["path"])
got = [[shape(s) for s in ss] for ss in walk(d["functions"])]
want = [["s1", "s0"], ["s4", "s0", "s2", "z3", "s1"], ["s1", "s0"], ["s2", "s0", "z1"]]
sys.exit(0 if got == want else print(got) or 1)' "$WORK/json-init_order-gnu17.json"; then ok
else bad "tests/json/init_order.c: the steps are not in initialiser-list order"; fi

# A conversion between pointers to character types of different signedness
# as if by assignment (tests/json/char_pointer_sign.c, #418) is the node a
# cast gives: in the AST and the typed source tree, each function NAME_i
# is NAME_c (the same conversions written as casts) but for positions,
# initialiser keys and the names of generated symbols, and has such a
# `pointerToPointer` with `fromCast` (typedef_i: with the typedef names a
# cast would have); so are the block-scope statics `t`
# and `w` of init_i and init_c, whose initialisers are address constants.
if python3 -I -c '
import json, sys
def norm(d):
    sym = {g["symbol"]: "global " + g["name"] for g in d["globals"]}
    sym.update({s["symbol"]: "string " + json.dumps(s["units"]) for s in d.get("strings", [])})
    keys = {}
    def go(x):
        if isinstance(x, dict):
            out = {}
            for k, v in x.items():
                if k in ("loc", "span", "start"): continue
                if k == "key": v = keys.setdefault(v, len(keys))
                elif k == "symbol" and isinstance(v, str): v = sym.get(v, v)
                out[k] = go(v)
            return out
        if isinstance(x, list): return [go(v) for v in x]
        return x
    return go
def casts(x):
    if isinstance(x, dict):
        return (x.get("kind") == "conv" and x.get("convKind") == "pointerToPointer"
                and x.get("fromCast", False)) + sum(casts(v) for v in x.values())
    if isinstance(x, list): return sum(casts(v) for v in x)
    return 0
bad = []; seen = 0
for path in sys.argv[1:]:
    d = json.load(open(path))
    fns = {f["name"]: f for f in d["functions"]}
    for n in sorted(fns):
        if not n.endswith("_i"): continue
        a = norm(d)(fns[n]["body"]); b = norm(d)(fns[n[:-2] + "_c"]["body"])
        seen += 1
        if a != b or casts(fns[n]["body"]) == 0: bad.append((path, n))
    # The block-scope statics of init_i and init_c, in that order.
    for name in ("t", "w"):
        # In the typed source tree, the initialisers are `globalInits`.
        inits = d.get("globalInits") or [g["init"] for g in d["globals"]]
        gs = [i for g, i in zip(d["globals"], inits) if g["name"] == name]
        seen += 1
        if len(gs) != 2 or norm(d)(gs[0]) != norm(d)(gs[1]) or casts(gs[0]) == 0:
            bad.append((path, name))
if bad or seen != 14: print(seen, bad); sys.exit(1)
' "$WORK/json-char_pointer_sign-gnu17.json" "$WORK/json-char_pointer_sign-gnu17.typed.json"; then ok
else bad "tests/json/char_pointer_sign.c: an implicit conversion differs from the cast"; fi

# The marker of a size expression a `sizeof` or `_Alignof` drops
# (tests/json/sizeof_erased_vm.c, #386): in the AST, each function NAME_mN
# has exactly N `sizeofType`/`alignofType` nodes, all marked, NAME_u at
# least one and none marked, NAME_v a `vlaSizeof` and nothing marked (and
# vla_arm_v, whose operand reads a named pointer, keeps the size
# expression of the arm not selected, a `vlaBoundExpr`); the typed source tree has a node of the same kind, at
# the same position, with the same marker, for each node of the AST.
if python3 -I -c '
import json, re, sys
ast = json.load(open(sys.argv[1])); typed = json.load(open(sys.argv[2]))
def nodes(x, acc):
    if isinstance(x, dict):
        if x.get("kind") in ("sizeofType", "alignofType", "vlaSizeof", "vlaBoundExpr"):
            acc.append((x["kind"], tuple(x["loc"]), x.get("erasedVM", False)))
        for v in x.values(): nodes(v, acc)
    elif isinstance(x, list):
        for v in x: nodes(v, acc)
    return acc
def vals(x, acc):
    if isinstance(x, dict):
        if x.get("kind") in ("sizeofType", "alignofType"): acc.append(x)
        for v in x.values(): vals(v, acc)
    elif isinstance(x, list):
        for v in x: vals(v, acc)
    return acc
tnodes = {}
for f in typed["functions"]:
    tnodes[f["name"]] = set(nodes(f["body"], []))
bad = []
seen = 0
for f in ast["functions"]:
    n = f["name"]; ns = nodes(f["body"], [])
    consts = [x for x in ns if x[0] in ("sizeofType", "alignofType")]
    marked = [x for x in consts if x[2]]
    m = re.fullmatch(r".*_m([0-9]+)", n)
    if m:
        ok = len(consts) == int(m.group(1)) and len(marked) == len(consts)
    elif n.endswith("_u"):
        ok = consts and not marked
    elif n.endswith("_v"):
        ok = any(x[0] == "vlaSizeof" for x in ns) and not marked and \
             (n != "vla_arm_v" or any(x[0] == "vlaBoundExpr" for x in ns))
    else:
        continue
    seen += 1
    # (The value of the statement expression is the pointer: 8, #447.)
    if n == "stmt_expr_trail_m1":
        ok = ok and [x.get("value") for x in vals(f["body"], [])] == [8]
    ok = ok and all(x in tnodes.get(n, set()) for x in consts)
    if not ok: bad.append((n, ns))
if bad or seen != 32: print(seen, bad); sys.exit(1)' "$WORK/json-sizeof_erased_vm-gnu17.json" \
    "$WORK/json-sizeof_erased_vm-gnu17.typed.json"; then ok
else bad "tests/json/sizeof_erased_vm.c: the erasedVM markers are not as expected"; fi

# Every document has the capabilities, right after the version, and so
# does one without a marked node (#386, #335; docs/AST.md, Versioning).
if python3 -I -c '
import sys
for f in sys.argv[1:]:
    head = open(f).read(200)
    caps = "\"capabilities\":[\"sizeof-erased-vm\",\"used-externals\"],"
    if not (head.startswith("{\"format\":\"cfrontend/ast\",\"version\":1," + caps)
            or head.startswith("{\"format\":\"cfrontend/typed-source\",\"version\":1," + caps)):
        print(f); sys.exit(1)' "${jsons[@]}" "${tjsons[@]}" && ! grep -qF '"erasedVM"' "$WORK/json-sample-gnu17.json"; then ok
else bad "a document without the capabilities sizeof-erased-vm and used-externals"; fi

# A conditional with a constant condition in a static initialiser keeps
# its condition (tests/staticdata/kept-conditions.c, #367): a pointer one
# as the pointer constant it is (its kind, and the symbols it names), an
# arithmetic one as an integer constant; each object's conditionals in
# order, nested ones included; an integer of pointer width computed from
# addresses keeps the pointer conditions its address was selected through
# (a1 to a6), and none for an arithmetic one (a7).
if python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
def syms(x, acc):
    if isinstance(x, dict):
        if x.get("kind") == "var": acc.append(x["v"]["symbol"]); return acc
        if x.get("kind") == "stringLit": acc.append("str"); return acc
        for v in x.values(): syms(v, acc)
    elif isinstance(x, list):
        for v in x: syms(v, acc)
    return acc
def conds(x, acc):
    if isinstance(x, dict):
        if x.get("kind") == "cond":
            c = x["c"]
            acc.append(c.get("convKind", c["kind"]) + ":" + ",".join(syms(c, [])))
        for v in x.values(): conds(v, acc)
    elif isinstance(x, list):
        for v in x: conds(v, acc)
    return acc
got = {g["name"]: conds(g["init"]["typed"], []) for g in d["globals"] if g.get("init")}
got = {k: v for k, v in got.items() if v}
want = {"p1": ["addrOf:f"], "p2": ["pointerToPointer:f"], "p3": ["intToPointer:"],
        "p4": ["pointerToPointer:obj"], "p5": ["nullToPointer:"], "p6": ["pointerToPointer:obj"],
        "p7": ["intToPointer:"], "p8": ["functionDecay:f"], "q1": ["addrOf:arr"],
        "q2": ["nullToPointer:"], "q3": ["addrOf:s"], "q4": ["addrOf:obj"],
        "q5": ["cond:f", "addrOf:f"], "q6": ["intConst:"], "q7": ["intConst:"],
        "q8": ["arrayDecay:str"], "b1": ["addrOf:f"], "b2": ["intToPointer:"], "l1": ["addrOf:obj"],
        "l2": ["intToPointer:"], "fa": ["addrOf:f", "intToPointer:", "pointerToPointer:f2"],
        "st": ["pointerToPointer:obj", "addrOf:s"], "k1": ["addrOf:f"], "k2": ["intToPointer:"],
        "k3": ["nullToPointer:"], "k4": ["pointerToPointer:obj"],
        "a1": ["addrOf:obj"], "a2": ["nullToPointer:"], "a3": ["addrOf:obj"],
        "a4": ["addrOf:obj", "addrOf:f"], "a5": ["addrOf:obj"], "a6": ["addrOf:f"]}
sys.exit(0 if got == want else print(got) or 1)' "$WORK/staticdata-kept-conditions-gnu17.json"; then ok
else bad "tests/staticdata/kept-conditions.c: the conditions are not kept as expected"; fi

# A compound literal with a volatile part in an automatic initialiser is a
# compound literal object, written and then read, not the braced list it
# holds; in a static initialiser it is still the list, with no literal
# object (tests/emitc/progs/volatile_compound_init.c, #342). With a later
# designator into it (tests/interp/listorder/volatile_literal_override.c),
# the first read of it left evaluates it and the others read its object.
# The events, in evaluation order: `lit` for the literal; `wPATH`, `zPATH`
# and `sPATH` for its store, zero and string steps of a volatile part; and
# `rPATH` and `oPATH` for a read of a volatile part of it, through the
# literal or its object.
VCL="$ROOT/tests/emitc/progs/volatile_compound_init.c"
VCO="$ROOT/tests/interp/listorder/volatile_literal_override.c"
if "$BIN" --emit=json -o "$WORK/vcl.json" "$VCL" 2> /dev/null &&
   "$BIN" --emit=json -o "$WORK/vco.json" "$VCO" 2> /dev/null && python3 -I -c '
import json, sys
def load(f):
    d = json.load(open(f))
    return d, d["types"], d["composites"]
def volpart(ty, comps, t, seen=()):
    x = ty[t]
    if x["quals"]["volatile"]: return True
    if x["kind"] == "array": return volpart(ty, comps, x["elem"], seen)
    if x["kind"] == "atomic": return volpart(ty, comps, x["base"], seen)
    if x["kind"] == "composite" and x["id"] not in seen:
        return any(volpart(ty, comps, m["type"], seen + (x["id"],)) for m in comps[x["id"]]["members"])
    return False
def events(d, ty, comps, body):
    def at(t, path):
        v = False
        for p in path:
            x = ty[t]; v = v or x["quals"]["volatile"]
            if x["kind"] == "atomic": x = ty[x["base"]]
            t = x["elem"] if x["kind"] == "array" else comps[x["id"]]["members"][p["index"]]["type"]
        return v or volpart(ty, comps, t)
    # The literal (or its object) an lvalue is a part of, and the part.
    def base(x):
        k = x.get("kind")
        if k == "compoundLit" or (k == "var" and x["v"].get("name", x["v"].get("symbol", "")).startswith("__compound_literal")): return x, []
        if k in ("member", "bitField"):
            r = base(x["e"]); return r and (r[0], r[1] + [str(x["index"])])
        if k == "deref" and x["e"].get("kind") == "ptrAdd" and x["e"]["ptr"].get("convKind") == "arrayDecay":
            r = base(x["e"]["ptr"]["e"]); return r and (r[0], r[1] + [str(x["e"]["idx"]["value"])])
        return None
    out = []
    def ev(x):
        if isinstance(x, list):
            for v in x: ev(v)
        elif isinstance(x, dict):
            k = x.get("kind")
            if k == "compoundLit":
                out.append("lit")
                for s in x["init"]:
                    ev(s.get("value"))
                    if at(x["type"], s["path"]):
                        out.append({"store": "w", "zero": "z", "string": "s"}[s["kind"]] + ".".join(str(p["index"]) for p in s["path"]))
            elif (k == "conv" and x.get("convKind") == "lvalue") or k == "atomicLoad":
                lv = x["e"] if k == "conv" else x["obj"]
                ev(lv)
                b = base(lv)
                if b and volpart(ty, comps, lv["type"]):
                    out.append(("r" if b[0]["kind"] == "compoundLit" else "o") + ".".join(b[1]))
            else:
                for v in x.values(): ev(v)
    ev(body)
    return out
def got(f):
    d, ty, comps = load(f)
    g = {fn["name"]: events(d, ty, comps, fn["body"]["body"]) for fn in d["functions"] if fn["body"]}
    return g, [x["name"] for x in d["globals"] if x["name"].startswith("__compound_literal")]
g1, s1 = got(sys.argv[1])
want1 = {"scalar": ["lit", "w", "r"], "element": ["lit", "w", "r"], "self": ["lit", "w", "r"],
         "typedefed": ["lit", "w", "r"], "vstruct": ["lit", "w0", "w1", "r"],
         "member": ["lit", "w0", "r"], "atomic": ["lit", "w0", "r"], "cvolatile": ["lit", "w", "r"],
         "vatomic": ["lit", "w", "r"], "zero": ["lit", "z0", "r"], "string": ["lit", "s0", "r"], "plain": [], "main": []}
g2, s2 = got(sys.argv[2])
# The first read left evaluates the literal; the others read its object.
want2 = {"one": ["lit", "w0", "w1", "r1"],
         "deep": ["lit", "w1", "o1"], "main": []}
ok = g1 == want1 and not s1 and g2 == want2
sys.exit(0 if ok else print(g1, s1, g2) or 1)
' "$WORK/vcl.json" "$WORK/vco.json"; then ok
else bad "volatile_compound_init.c, volatile_literal_override.c: not the literals and volatile accesses expected"; fi

# The positions in the examples of docs/AST.md have the four elements the
# schema requires.
if grep -o '"loc":\[[0-9,]*\]' "$ROOT/docs/AST.md" | grep -qvE '^"loc":\[[0-9]+,[0-9]+,[0-9]+,[0-9]+\]$'; then
  bad "docs/AST.md: a position in an example is not [file, line, col, offset]"
else ok; fi

# A wide, shallow program: a block of 50000 statements round-trips on a
# small stack, its comparison (Ast.ProgramEq) looping over arrays rather
# than recursing on their elements (issue #298).
python3 -I -c "print('int main(void) {' + ';' * 50000 + ' return 0; }')" > "$WORK/wide.c"
if LEAN_STACK_SIZE_KB=2048 "$BIN" --emit=json-roundtrip "$WORK/wide.c" > /dev/null 2>&1; then ok
else bad "a block of 50000 statements: --emit=json-roundtrip with LEAN_STACK_SIZE_KB=2048"; fi
if "$BIN" --emit=json -o "$WORK/wide.json" "$WORK/wide.c" 2> /dev/null &&
   LEAN_STACK_SIZE_KB=2048 "$BIN" --decode-json "$WORK/wide.json" > /dev/null 2>&1; then ok
else bad "a block of 50000 statements: --decode-json with LEAN_STACK_SIZE_KB=2048"; fi

# 3. Refusals, each with its identifier (and never a crash).
refuse() {  # refuse NAME ID FILE
  "$BIN" --decode-json "$3" > /dev/null 2> "$WORK/err"; local code=$?
  if [ $code = 1 ] && grep -qF "[$2]" "$WORK/err"; then ok
  else bad "$1: expected [$2] (exit 1), got exit $code:"; head -3 "$WORK/err"; fi
}
edit() {  # edit PYTHON-EXPRESSION-ON-d OUT: apply to sample.json
  python3 -I -c "import json,sys; d=json.load(open(sys.argv[1])); $1; json.dump(d, open(sys.argv[2],'w'))" \
    "$WORK/sample.json" "$2"
}
edit 'd["version"] = 2' "$WORK/v2.json"; refuse "version 2" json.version "$WORK/v2.json"
grep -qF "unsupported format version 2; this decoder reads version 1" "$WORK/err" || bad "version 2: unclear message"
edit 'd["version"] = 0' "$WORK/v0.json"; refuse "version 0" json.version "$WORK/v0.json"
edit 'del d["version"]' "$WORK/nov.json"; refuse "no version" json.version "$WORK/nov.json"
edit 'd["format"] = "something/else"' "$WORK/fmt.json"; refuse "other format" json.format "$WORK/fmt.json"
# The capabilities (#386): a document of an earlier commit, without them
# and without `erasedVM` members, decodes to the program with every marker
# false (`--decode-json` re-encodes it as the unmarked document with
# an empty capabilities list, claiming nothing it was not given); unknown capabilities are accepted;
# a repeated one, or a member that is not an array of strings, is refused.
python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
del d["capabilities"]
def strip(x):
    if isinstance(x, dict):
        x.pop("erasedVM", None)
        for v in x.values(): strip(v)
    elif isinstance(x, list):
        for v in x: strip(v)
strip(d)
json.dump(d, open(sys.argv[2], "w"))' "$WORK/json-sizeof_erased_vm-gnu17.json" "$WORK/old.json"
if "$BIN" --decode-json --emit=json -o "$WORK/old-re.json" "$WORK/old.json" > /dev/null 2> "$WORK/err" \
    && python3 -I -c '
import json, sys
a = open(sys.argv[1]).read(); b = json.load(open(sys.argv[2]))
assert "\"erasedVM\"" not in a and a.startswith("{\"format\":\"cfrontend/ast\",\"version\":1,\"capabilities\":[],")
a = json.loads(a); del a["capabilities"]
assert a == b' "$WORK/old-re.json" "$WORK/old.json"; then ok
else bad "a document without capabilities: not read as unmarked"; head -3 "$WORK/err"; fi
edit 'd["capabilities"] = ["sizeof-erased-vm", "used-externals", "from-the-future"]' "$WORK/cap-new.json"
if "$BIN" --decode-json --emit=json -o "$WORK/cap-new-re.json" "$WORK/cap-new.json" > /dev/null 2> "$WORK/err" \
    && cmp -s "$WORK/sample.json" "$WORK/cap-new-re.json"; then ok
else bad "an unknown capability: not accepted"; head -3 "$WORK/err"; fi
edit 'd["capabilities"] = ["sizeof-erased-vm", "sizeof-erased-vm"]' "$WORK/cap-dup.json"
refuse "a repeated capability" json.decode "$WORK/cap-dup.json"
edit 'd["capabilities"] = "sizeof-erased-vm"' "$WORK/cap-str.json"
refuse "capabilities as a string" json.decode "$WORK/cap-str.json"
edit 'd["capabilities"] = [1]' "$WORK/cap-num.json"
refuse "a capability that is not a string" json.decode "$WORK/cap-num.json"
# `mayAlias` (#480) on qualifiers is present only when it holds.
python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1])); n = [0]
def flip(x):
    if isinstance(x, dict):
        if x.get("mayAlias") is True and "const" in x and n[0] == 0: x["mayAlias"] = False; n[0] = 1
        for v in x.values(): flip(v)
    elif isinstance(x, list):
        for v in x: flip(v)
flip(d); assert n[0] == 1
json.dump(d, open(sys.argv[2], "w"))' "$WORK/json-may_alias-gnu17.json" "$WORK/ma-false.json" \
  || bad "may_alias.c: no mayAlias member"
refuse "mayAlias false" json.decode "$WORK/ma-false.json"
grep -qF "'mayAlias' is present only when true" "$WORK/err" || bad "mayAlias false: unclear message"
# The used external symbols (#335) are sorted, each once.
edit 'd["usedExternals"] = list(reversed(d["usedExternals"]))' "$WORK/used-order.json"
refuse "usedExternals out of order" json.decode "$WORK/used-order.json"
edit 'd["usedExternals"] = d["usedExternals"][:1] * 2' "$WORK/used-dup.json"
refuse "a repeated used external" json.decode "$WORK/used-dup.json"
# Decoder robustness (docs/AST.md, *Versioning*): members the decoder does
# not know are ignored, at any level, so the document decodes to the same
# program and re-encodes to the original bytes.
python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
extra = {"kind": "notAKind", "n": [1, None]}
d["extra"] = extra
f = d["functions"][0]
f["extra"] = extra
f["body"]["extra"] = extra
f["body"]["body"]["extra"] = extra
next(x["e"] for g in d["functions"] if g["body"]
     for x in g["body"]["body"]["body"] if x["kind"] == "expr")["extra"] = extra
d["types"][0]["extra"] = extra
d["types"][0]["quals"]["extra"] = extra
json.dump(d, open(sys.argv[2], "w"))' "$WORK/sample.json" "$WORK/extra.json"
if "$BIN" --decode-json --emit=json -o "$WORK/extra-re.json" "$WORK/extra.json" > /dev/null 2> "$WORK/err" \
    && cmp -s "$WORK/sample.json" "$WORK/extra-re.json"; then ok
else bad "unknown members: not ignored"; head -3 "$WORK/err"; fi
# An unknown kind on an object that also has an unknown member is refused.
edit 'd["types"][0]["extra"] = 1; d["types"][0]["kind"] = "imaginary"' "$WORK/kind2.json"
refuse "unknown kind among unknown members" json.decode "$WORK/kind2.json"
edit 'd["types"][0]["kind"] = "complex"' "$WORK/kind.json"; refuse "unknown kind" json.decode "$WORK/kind.json"
edit 'd["types"].insert(0, {"kind": "pointer", "pointee": 0, "quals": {"const": False, "volatile": False, "restrict": False}, "written": None})' \
  "$WORK/fwd.json"; refuse "forward type reference" json.decode "$WORK/fwd.json"
edit 'd["target"] = "vax-vms"' "$WORK/target.json"; refuse "unknown target" json.target "$WORK/target.json"
# Linking's entry of forward declarations (`linkedForward`, #474) is
# incomplete and tagged, and lists completions of its tag: the decoder
# refuses the list on a complete entry, and an entry that is not one.
edit 'c = next(c for c in d["composites"] if c["complete"]); c["linkedForward"] = [0]' "$WORK/linkedfwd.json"
refuse "linkedForward on a complete composite" json.decode "$WORK/linkedfwd.json"
grep -qF "a composite with linkedForward entries is complete or untagged" "$WORK/err" || bad "linkedForward: unclear message"
edit 'd["composites"].append(dict(d["composites"][1], tag="__lcf_t474", complete=False, members=[], linkedForward=[0]))' "$WORK/linkedfwd2.json"
refuse "linkedForward naming another tag's entry" json.decode "$WORK/linkedfwd2.json"
grep -qF "is not a completion of the composite's tag" "$WORK/err" || bad "linkedForward target: unclear message"
# Linking's compatible definitions of other units (`linkedCompatible`,
# #580) are complete, list each other, and are compatible (C11 6.2.7p1):
# a copy of a complete entry listed with it is accepted; the list on an
# incomplete entry, a copy of another tag, or one that does not list the
# entry in turn is refused.
lc='k = next(i for i, c in enumerate(d["composites"]) if c["complete"] and not c["inFunction"]); n = len(d["composites"])'
edit "$lc"'; d["composites"].append(dict(d["composites"][k], linkedCompatible=[k])); d["composites"][k]["linkedCompatible"] = [n]' "$WORK/linkedcompat.json"
if "$BIN" --decode-json "$WORK/linkedcompat.json" > /dev/null 2> "$WORK/err"; then ok
else bad "linkedCompatible: a compatible copy refused"; head -3 "$WORK/err"; fi
edit 'd["composites"].append(dict(d["composites"][1], tag="__lcf_t580", complete=False, members=[], linkedCompatible=[0]))' "$WORK/linkedcompat1.json"
refuse "linkedCompatible on an incomplete composite" json.decode "$WORK/linkedcompat1.json"
grep -qF "a composite with linkedCompatible entries is incomplete" "$WORK/err" || bad "linkedCompatible incomplete: unclear message"
edit "$lc"'; d["composites"].append(dict(d["composites"][k], tag="__lcf_t580", linkedCompatible=[k])); d["composites"][k]["linkedCompatible"] = [n]' "$WORK/linkedcompat2.json"
refuse "linkedCompatible naming another tag's entry" json.decode "$WORK/linkedcompat2.json"
grep -qF "is not a compatible definition of the composite's kind and tag: not of the same kind and tag" "$WORK/err" || bad "linkedCompatible tag: unclear message"
edit "$lc"'; d["composites"].append(dict(d["composites"][k])); d["composites"][k]["linkedCompatible"] = [n]' "$WORK/linkedcompat3.json"
refuse "linkedCompatible not listed in turn" json.decode "$WORK/linkedcompat3.json"
grep -qF "does not list $(python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); print(next(i for i, c in enumerate(d["composites"]) if c["complete"] and not c["inFunction"]))' "$WORK/sample.json") in turn" "$WORK/err" || bad "linkedCompatible asymmetric: unclear message"
printf '{"format": "cfrontend/ast", "version": 1, ' > "$WORK/trunc.json"; refuse "truncated" json.parse "$WORK/trunc.json"
printf '\xff\xfe' > "$WORK/binary.json"; refuse "binary" json.parse "$WORK/binary.json"
python3 -c "import sys; sys.stdout.write('[' * 1000000)" > "$WORK/deep.json"; refuse "a million brackets" json.parse "$WORK/deep.json"
grep -qF "too deeply nested" "$WORK/err" || bad "a million brackets: unclear message"
refuse "a missing file" json.read "$WORK/missing.json"
# The base of an atomic type is unqualified.
python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
t = next(t for t in d["types"] if t["kind"] == "atomic")
d["types"][t["base"]]["quals"]["const"] = True
json.dump(d, open(sys.argv[2], "w"))' "$WORK/json-atomics-gnu17.json" "$WORK/atomicq.json" &&
  refuse "a qualified atomic base" json.decode "$WORK/atomicq.json"
grep -qF "the base of an atomic type must be an unqualified type" "$WORK/err" || bad "qualified atomic base: unclear message"
# `_Alignof` of an atomic structure that is never completed (size and
# alignment 0): the checker refuses it.
python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
def walk(x):
    if isinstance(x, dict):
        if x.get("kind") == "alignofType": yield x
        for v in x.values(): yield from walk(v)
    elif isinstance(x, list):
        for v in x: yield from walk(v)
never = next(i for i, t in enumerate(d["types"]) if t["kind"] == "atomic" and t["size"] == 0)
ns = list(walk(d["functions"]))
assert ns
for n in ns: n["operand"] = never; n["value"] = 0
json.dump(d, open(sys.argv[2], "w"))' "$WORK/json-atomics-gnu17.json" "$WORK/alignof-never.json" &&
  refuse "_Alignof of an incomplete atomic structure" json.check "$WORK/alignof-never.json"
# Explicit register variables (tests/json/regvars.c): the decoder refuses an
# `asmRegister` that is not a string, and the checker each rule alone: a
# register the target does not allow for the variable, a volatile or const
# one, one with another alignment, an explicit one or an aligned type, one on a parameter, the address of one,
# and an asm operand that is an expression of one.
regmut() {  # regmut NAME ID MESSAGE PYTHON
  if python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
b = next(f for f in d["functions"] if f.get("body"))["body"]
loc = {l["source"]: l for l in b["locals"]}
def qual(l, **q):
    t = json.loads(json.dumps(d["types"][l["type"]]))
    t["quals"].update(q)
    d["types"].append(t)
    l["type"] = len(d["types"]) - 1
'"$4"'
json.dump(d, open(sys.argv[2], "w"))' "$WORK/json-regvars-gnu17.json" "$WORK/reg-$1.json"; then
    refuse "register variable: $1" "$2" "$WORK/reg-$1.json"
    [ -z "$3" ] || grep -qF "$3" "$WORK/err" || bad "register variable: $1: expected the message '$3':"
  else
    bad "register variable: $1: the mutation failed"
  fi
}
regmut number json.decode "" 'loc["u"]["asmRegister"] = 10'
regmut stack-pointer json.check "explicit register variable" 'loc["u"]["asmRegister"] = "rsp"'
regmut sse json.check "explicit register variable" 'loc["u"]["asmRegister"] = "xmm0"'
regmut volatile json.check "explicit register variable" 'qual(loc["u"], volatile=True)'
regmut const json.check "explicit register variable" 'qual(loc["u"], const=True)'
regmut align json.check "explicit register variable" 'loc["u"]["align"] = 16'
regmut explicit-align json.check "explicit register variable" 'loc["u"]["explicitAlign"] = 8'
regmut aligned-type json.check "explicit register variable" 'qual(loc["u"], align=16); loc["u"]["align"] = 16'
regmut parameter json.check "explicit register variable" 'b["params"][0]["var"]["asmRegister"] = "rsi"'
# (`w`'s flag dropped too, which the checker would refuse first.)
regmut address json.check "lvalue that is not a register variable" 'loc["w"]["asmRegister"] = "rbx"; del loc["w"]["notRegisterable"]'
regmut expression json.check "asm: an operand" 'loc["m"]["asmRegister"] = "rbx"'
# An explicit register variable is declared `register`, so the checker
# refuses one with `notRegisterable`, and the decoder `notRegisterable`
# when false (#285).
regmut not-registerable json.check "explicit register variable" 'loc["u"]["notRegisterable"] = True'
regmut not-registerable-false json.decode "'notRegisterable' is present only when true" 'loc["m"]["notRegisterable"] = False'
# Variably modified declarations (tests/json/vla.c): the checker refuses a
# removed bound, an allocation under a label, an allocation aligned below its
# element type, and a type bound by a name that is not in scope.
vlamut() {  # vlamut NAME PYTHON
  python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
f = next(f for f in d["functions"] if f.get("body"))
b = f["body"]["body"]["body"]
'"$2"'
json.dump(d, open(sys.argv[2], "w"))' "$WORK/json-vla-gnu17.json" "$WORK/vla-$1.json" &&
    refuse "vla: $1" json.check "$WORK/vla-$1.json"
}
vlamut nobound 'b.pop(0)'
vlamut label 'b[1] = {"kind": "label", "name": "L", "s": b[1]}'
grep -qF "not a statement of a body" "$WORK/err" || bad "vla label: unclear message"
vlamut align '
b[1]["align"] = 1
for v in f["body"]["locals"]:
    if v["name"] == "a": v["align"] = 1'
vlamut scope '
for t in d["types"]:
    if t["kind"] == "array" and t["len"]["kind"] == "variable": t["len"]["bound"] = "__nope"'
# The outermost bound of an array parameter (#148, decision 37) is encoded,
# a variable one as the bound the entry sets, and the checker refuses
# `static` on a parameter that is not a pointer.
python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
g = next(f for f in d["functions"] if f["name"] == "g")
ob = [p.get("outerBound") for p in g["body"]["params"]]
ss = g["body"]["body"]["body"]
ok = ob[:3] == [None, {"len": {"kind": "fixed", "n": 2}, "static": True},
                {"len": {"kind": "fixed", "n": 3}, "static": True}] and \
  ob[3]["len"]["kind"] == "variable" and "static" not in ob[3] and \
  any(s["kind"] == "vlaBound" and s["bound"] == ob[3]["len"]["bound"] for s in ss[:2])
sys.exit(0 if ok else 1)' \
  "$WORK/json-vla-gnu17.json" && ok || bad "vla: outerBound is not encoded"
vlamut static-min 'f["body"]["params"][0]["outerBound"] = {"len": {"kind": "fixed", "n": 1}, "static": True}'
# A variable outer bound the entry does not set (decision 37).
vlamut outer-unset '
g = next(x for x in d["functions"] if x["name"] == "g")
g["body"]["params"][3]["outerBound"]["len"]["bound"] = "__nope"'
vlamut outer-incomplete '
g = next(x for x in d["functions"] if x["name"] == "g")
g["body"]["params"][3]["outerBound"]["len"] = {"kind": "incomplete"}'
# Common symbols (tests/staticdata/common.c): the decoder refuses `common`
# when false, or on an object that is not an external tentative definition
# or is thread-local, and the checker on one that is weak or in a section.
commut() {  # commut NAME ID MESSAGE PYTHON
  if python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
g = {o["name"]: o for o in d["globals"]}
'"$4"'
json.dump(d, open(sys.argv[2], "w"))' "$WORK/staticdata-common-gnu17.json" "$WORK/common-$1.json"; then
    refuse "common: $1" "$2" "$WORK/common-$1.json"
    grep -qF "$3" "$WORK/err" || bad "common: $1: expected the message '$3':"
  else
    bad "common: $1: the mutation failed"
  fi
}
commut false json.decode "'common' is present only when true" 'g["c_int"]["common"] = False'
commut definition json.decode "a common object is an external tentative definition" 'g["c_init"]["common"] = True'
commut internal json.decode "a common object is an external tentative definition" 'g["c_static"]["common"] = True'
commut thread-local json.decode "a common object is an external tentative definition" 'g["c_int"]["threadLocal"] = True'
commut weak json.check "a common symbol that is not an external tentative definition" 'g["c_weak"]["common"] = True'
commut section json.check "a common symbol that is not an external tentative definition" 'g["c_section"]["common"] = True'
# Label addresses in static initialisers (tests/elab/ok/labels-as-values.c):
# the checker refuses one in an object with no `labelOwner`, or another
# owner, or that is not a block-scope static.
lblmut() {  # lblmut NAME PYTHON
  if python3 -I -c '
import json, sys
d = json.load(open(sys.argv[1]))
g = {o["name"]: o for o in d["globals"]}
'"$2"'
json.dump(d, open(sys.argv[2], "w"))' "$WORK/ok-labels-as-values-gnu17.json" "$WORK/label-$1.json"; then
    refuse "label address: $1" json.check "$WORK/label-$1.json"
    grep -qF "takes the address of a label" "$WORK/err" || bad "label address: $1: unclear message"
  else
    bad "label address: $1: the mutation failed"
  fi
}
lblmut no-owner 'del g["tab"]["labelOwner"]'
lblmut other-owner 'g["offset"]["labelOwner"] = "other"'
lblmut file-scope 'g["tab"]["linkage"] = "internal"'
# A file that is not in the canonical form still decodes, with a note.
python3 -I -c "import json,sys; json.dump(json.load(open(sys.argv[1])), open(sys.argv[2],'w'), indent=1)" \
  "$WORK/sample.json" "$WORK/pretty.json"
if "$BIN" --decode-json "$WORK/pretty.json" 2>&1 | grep -q "not in the canonical form"; then ok; else bad "pretty-printed input"; fi

# 4. Diagnostics.
nd=0; k=0
for f in "$ROOT"/tests/elab/fail/*.c; do
  k=$((k+1))
  [ "${CFRONTEND_QUICK:-}" = 1 ] && [ $((k % 8)) != 1 ] && continue
  first=$(head -1 "$f")
  id=$(echo "$first" | sed -n 's|.*expect: \([a-z0-9.-]*\).*|\1|p')
  std=$(echo "$first" | sed -n 's|.*-std=\([a-z0-9]*\).*|\1|p'); std=${std:-gnu17}
  perm=(); case " $first " in *" -fpermissive "*) perm=(-fpermissive) ;; esac
  "$BIN" -std="$std" "${perm[@]}" --diagnostics=json "$f" > /dev/null 2> "$WORK/diag-$nd.jsonl"; code=$?
  if [ $code != 1 ]; then
    bad "$(basename "$f"): exit $code with --diagnostics=json, expected 1"
  elif ! python3 -I -c "import json,sys; sys.exit(0 if any(json.loads(l)['id'] == sys.argv[2] for l in open(sys.argv[1])) else 1)" \
      "$WORK/diag-$nd.jsonl" "$id"; then
    bad "$(basename "$f"): no diagnostic [$id] in the JSON output:"; head -3 "$WORK/diag-$nd.jsonl"
  fi
  nd=$((nd+1))
done
# Preprocessor and decoder diagnostics, and a warning.
printf '#error stop\n' > "$WORK/cpp.c"; "$BIN" --diagnostics=json "$WORK/cpp.c" 2> "$WORK/diag-cpp.jsonl"
"$BIN" --diagnostics=json --decode-json "$WORK/v2.json" 2> "$WORK/diag-dec.jsonl"
"$BIN" --diagnostics=json "$ROOT/tests/cli/jumps.c" > /dev/null 2> "$WORK/diag-warn.jsonl"
if $SCHEMA --lines "$ROOT/docs/diagnostics.schema.json" "$WORK"/diag-*.jsonl; then
  echo "ok $((nd+3)) diagnostic outputs validate against the schema"; ok
else fail=1; fi
grep -qF '"severity":"warning"' "$WORK/diag-warn.jsonl" || bad "warnings in JSON"
grep -qF '"range":{"start":{"file":' "$WORK/diag-warn.jsonl" || bad "ranges in JSON"
# The diagnostics schema check must be able to fail.
sed 's/"version":1/"version":2/' "$WORK/diag-cpp.jsonl" > "$WORK/bad.jsonl"
if $SCHEMA --lines "$ROOT/docs/diagnostics.schema.json" "$WORK/bad.jsonl" > /dev/null; then
  bad "the diagnostics schema accepted version 2"; else ok; fi
sed 's/"severity":"error"/"severity":"fatal"/' "$WORK/diag-cpp.jsonl" > "$WORK/bad.jsonl"
if $SCHEMA --lines "$ROOT/docs/diagnostics.schema.json" "$WORK/bad.jsonl" > /dev/null; then
  bad "the diagnostics schema accepted an unknown severity"; else ok; fi

echo "JSON interface: $n programs encoded; $pass checks passed"
exit $fail
