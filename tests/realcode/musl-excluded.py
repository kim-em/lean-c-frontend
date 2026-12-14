"""Checks the musl files that tests/realcode/musl.sh excludes.

usage: python3 -I musl-excluded.py EXCLUSIONS DIAGDIR FILE...

EXCLUSIONS (musl-exclusions.txt) defines reasons, `reason NAME ID REGEX`
lines: an error that the reason NAME accounts for has the diagnostic
identifier ID, at a location whose file matches REGEX (Python `re.search`).
Its other lines are `FILE NAME[,NAME...]`. For each FILE, DIAGDIR/FILE
(without `.c`) has `.rc`, the frontend's exit status, and `.json`, its
diagnostics (`--diagnostics=json`). The check: the frontend failed, every
error is accounted for by one of the file's reasons, and every one of them
accounts for at least one error. So an exclusion hides no other error, and
an exclusion that no longer applies is noticed.
"""
import json
import re
import sys


def main(argv):
    excl, diagdir, files = argv[1], argv[2], argv[3:]
    reasons = {}
    listed = {}
    with open(excl, encoding="utf-8") as fh:
        for ln, line in enumerate(fh, 1):
            w = line.split()
            if not w or w[0].startswith("#"):
                continue
            if w[0] == "reason" and len(w) == 4:
                reasons.setdefault(w[1], []).append((w[2], re.compile(w[3])))
            elif len(w) == 2:
                if w[0] in listed:
                    print(f"FAIL musl: {excl}:{ln}: {w[0]} is listed twice")
                    return 1
                listed[w[0]] = w[1].split(",")
            else:
                print(f"FAIL musl: {excl}:{ln}: not a reason or an exclusion")
                return 1
    bad = 0
    for f in files:
        names = listed.get(f)
        if names is None:
            print(f"FAIL musl/{f}: not listed")
            bad += 1
            continue
        unknown = [n for n in names if n not in reasons]
        if unknown:
            print(f"FAIL musl/{f}: unknown reason {', '.join(unknown)}")
            bad += 1
            continue
        base = diagdir + "/" + f[:-2]
        with open(base + ".rc", encoding="utf-8") as fh:
            rc = int(fh.read().strip() or "0")
        errors = []
        with open(base + ".json", encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if not line.startswith("{"):
                    continue
                d = json.loads(line)
                if d.get("severity") == "error":
                    loc = d.get("range", {}).get("start", {}).get("file", "")
                    errors.append((d.get("id", ""), loc, d.get("message", "")))
        if rc == 0 or not errors:
            print(f"FAIL musl/{f}: excluded ({', '.join(names)}), but it elaborates")
            bad += 1
            continue
        used = set()
        stray = []
        for (i, loc, msg) in errors:
            hit = [n for n in names if any(i == ri and rx.search(loc) for (ri, rx) in reasons[n])]
            if hit:
                used.update(hit)
            else:
                stray.append(f"{loc}: {msg} [{i}]")
        if stray:
            print(f"FAIL musl/{f}: errors that its reasons ({', '.join(names)}) do not account for:")
            for s in stray[:5]:
                print("  " + s)
            bad += 1
        unused = [n for n in names if n not in used]
        if unused:
            print(f"FAIL musl/{f}: the reason {', '.join(unused)} no longer applies")
            bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
