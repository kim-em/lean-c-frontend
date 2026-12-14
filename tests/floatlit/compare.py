"""Compare the frontend's bit patterns for source-spelled floating literals
(`--emit=data` of a file with one `float` and one `double` object per
spelling) with strtof's and strtod's. Arguments: the spellings, the data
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
            if w[0] in ("f32", "f64"):
                vals[cur] = int(w[1])
            elif w[0] == "zeros":
                vals[cur] = 0
    return vals


def main() -> int:
    spellings = open(sys.argv[1]).read().split("\n")
    spellings = [s for s in spellings if s]
    got = objects(sys.argv[2])
    want = [tuple(map(int, l.split())) for l in open(sys.argv[3]) if l.strip()]
    if len(want) != len(spellings):
        print(f"FAIL the oracle gave {len(want)} results for {len(spellings)} spellings")
        return 1
    bad = 0
    for i, (s, (wf, wd)) in enumerate(zip(spellings, want)):
        gf, gd = got.get(f"f{i}"), got.get(f"d{i}")
        if gf != wf:
            bad += 1
            print(f"FAIL {s}f: frontend {gf if gf is None else hex(gf)}, strtof {hex(wf)}")
        if gd != wd:
            bad += 1
            print(f"FAIL {s}: frontend {gd if gd is None else hex(gd)}, strtod {hex(wd)}")
    print(f"floating literals: {2 * len(spellings) - bad}/{2 * len(spellings)} agree with strtof and strtod")
    return 1 if bad else 0


sys.exit(main())
