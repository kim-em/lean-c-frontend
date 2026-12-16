"""Compare the frontend's bit patterns for source-spelled floating literals
(`--emit=data` of a file with one `float`, one `double` and one `long
double` object per spelling) with strtof's, strtod's and strtold's. Arguments: the spellings, the data
dump, the oracle's output. Prints the disagreements and a summary."""
import sys


def objects(path: str) -> dict:
    vals, cur = {}, None
    for line in open(path):
        w = line.split()
        if not w:
            continue
        if w[0] == "object":
            cur = w[1]
            vals[cur] = None
        elif cur is not None and vals[cur] is None:
            if w[0] in ("f32", "f64", "f80"):
                vals[cur] = int(w[1])
            elif w[0] == "zeros":
                vals[cur] = 0
    return vals


def main() -> int:
    spellings = open(sys.argv[1]).read().split("\n")
    spellings = [s for s in spellings if s]
    got = objects(sys.argv[2])
    want = []
    for l in open(sys.argv[3]):
        if l.strip():
            f, d, le, lm = map(int, l.split())
            want.append((f, d, le << 64 | lm))
    if len(want) != len(spellings):
        print(f"FAIL the oracle gave {len(want)} results for {len(spellings)} spellings")
        return 1
    bad = 0
    for i, (s, (wf, wd, wl)) in enumerate(zip(spellings, want)):
        gf, gd, gl = got.get(f"f{i}"), got.get(f"d{i}"), got.get(f"l{i}")
        if gf != wf:
            bad += 1
            print(f"FAIL {s}f: frontend {gf if gf is None else hex(gf)}, strtof {hex(wf)}")
        if gd != wd:
            bad += 1
            print(f"FAIL {s}: frontend {gd if gd is None else hex(gd)}, strtod {hex(wd)}")
        if gl != wl:
            bad += 1
            print(f"FAIL {s}L: frontend {gl if gl is None else hex(gl)}, strtold {hex(wl)}")
    n = 3 * len(spellings)
    print(f"floating literals: {n - bad}/{n} agree with strtof, strtod and strtold")
    return 1 if bad else 0


sys.exit(main())
