# Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Run a command and fail if it takes longer than SECONDS (wall clock, best
of three runs) or its peak resident memory exceeds MEGABYTES.

Usage: budget.py SECONDS MEGABYTES COMMAND...
"""
import resource
import subprocess
import sys
import time


def main():
    limit_s, limit_mb, cmd = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3:]
    best = None
    for _ in range(3):
        t0 = time.monotonic()
        r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        t = time.monotonic() - t0
        if r.returncode != 0:
            sys.exit(f"FAIL command failed ({r.returncode}): {r.stderr[:2000]}")
        best = t if best is None else min(best, t)
    # The largest peak of any child so far; on Linux ru_maxrss is in KiB.
    mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    print(f"{best:.2f} s (limit {limit_s:g} s), peak {mb:.0f} MB (limit {limit_mb:g} MB)")
    if best > limit_s or mb > limit_mb:
        sys.exit("FAIL over budget")


if __name__ == "__main__":
    main()
