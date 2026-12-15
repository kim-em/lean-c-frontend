r"""Checks the files that a real-code test excludes (tests/realcode/musl.sh
and valkey.sh).

usage: python3 -I excluded.py [--project NAME] EXCLUSIONS DIAGDIR FILE...

NAME (default musl) labels the messages. EXCLUSIONS (musl-exclusions.txt,
valkey-exclusions.txt) defines reasons, `reason NAME ID REGEX
[MESSAGE]` lines: an error that the reason NAME accounts for has the
diagnostic identifier ID, at a location whose file matches REGEX (Python
`re.search`), and a message that matches MESSAGE if it is given (`\s` in
it matches a space).
Its other lines are `FILE NAME[,NAME...]`. For each FILE, DIAGDIR/FILE
(without `.c`) has `.rc`, the frontend's exit status, and `.json`, its
diagnostics (`--diagnostics=json`). The check: the frontend failed with
exit status 1 (a clean rejection, not a crash), every
error is accounted for by one of the file's reasons, and every one of them
accounts for at least one error. So an exclusion hides no other error, and
an exclusion that no longer applies is noticed.
"""
import json
import re
import sys


def main(argv):
    project = "musl"
    if len(argv) > 2 and argv[1] == "--project":
        project = argv[2]
        argv = argv[:1] + argv[3:]
    excl, diagdir, files = argv[1], argv[2], argv[3:]
    reasons = {}
    listed = {}
    with open(excl, encoding="utf-8") as fh:
        for ln, line in enumerate(fh, 1):
            w = line.split()
            if not w or w[0].startswith("#"):
                continue
            if w[0] == "reason" and len(w) in (4, 5):
                msg = re.compile(w[4]) if len(w) == 5 else None
                reasons.setdefault(w[1], []).append((w[2], re.compile(w[3]), msg))
            elif len(w) == 2:
                if w[0] in listed:
                    print(f"FAIL {project}: {excl}:{ln}: {w[0]} is listed twice")
                    return 1
                listed[w[0]] = w[1].split(",")
            else:
                print(f"FAIL {project}: {excl}:{ln}: not a reason or an exclusion")
                return 1
    bad = 0
    for f in files:
        names = listed.get(f)
        if names is None:
            print(f"FAIL {project}/{f}: not listed")
            bad += 1
            continue
        unknown = [n for n in names if n not in reasons]
        if unknown:
            print(f"FAIL {project}/{f}: unknown reason {', '.join(unknown)}")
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
            print(f"FAIL {project}/{f}: excluded ({', '.join(names)}), but it elaborates")
            bad += 1
            continue
        if rc != 1:
            print(f"FAIL {project}/{f}: the frontend exits with {rc}, not 1")
            bad += 1
            continue
        used = set()
        stray = []
        for (i, loc, msg) in errors:
            hit = [n for n in names
                   if any(i == ri and rx.search(loc) and (mx is None or mx.search(msg))
                          for (ri, rx, mx) in reasons[n])]
            if hit:
                used.update(hit)
            else:
                stray.append(f"{loc}: {msg} [{i}]")
        if stray:
            print(f"FAIL {project}/{f}: errors that its reasons ({', '.join(names)}) do not account for:")
            for s in stray[:5]:
                print("  " + s)
            bad += 1
        unused = [n for n in names if n not in used]
        if unused:
            print(f"FAIL {project}/{f}: the reason {', '.join(unused)} no longer applies")
            bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
