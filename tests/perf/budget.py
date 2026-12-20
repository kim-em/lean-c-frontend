# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Run a command and fail if it takes longer than SECONDS (wall clock, best
of three runs) or its peak resident memory exceeds MEGABYTES.

A run is also stopped, and fails, as soon as it passes a hard limit: ten
times SECONDS (at least 30 s) of wall clock, or four times MEGABYTES (at
least 1024 MB) of resident memory, polled from /proc every 50 ms. So a
regression to exponential work (#445: a type printed in full) fails the
budget instead of exhausting the machine.

Usage: budget.py SECONDS MEGABYTES COMMAND...
"""
import os
import resource
import signal
import subprocess
import sys
import time


def rss_mb(pid):
    """The resident memory of `pid`, in MB (0 when it has gone)."""
    try:
        with open(f"/proc/{pid}/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) / 1024
    except OSError:
        pass
    return 0


def run_capped(cmd, hard_s, hard_mb):
    """Run `cmd`; return (returncode, stderr, reason), `reason` saying which
    hard limit stopped it, if one did."""
    p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True,
                         start_new_session=True)
    t0 = time.monotonic()
    reason = None
    while p.poll() is None:
        if time.monotonic() - t0 > hard_s:
            reason = f"past the hard deadline of {hard_s:g} s"
        elif rss_mb(p.pid) > hard_mb:
            reason = f"past the hard memory cap of {hard_mb:g} MB"
        if reason:
            os.killpg(p.pid, signal.SIGKILL)
            break
        time.sleep(0.05)
    _, err = p.communicate()
    return p.returncode, err, reason


def main():
    limit_s, limit_mb, cmd = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3:]
    hard_s, hard_mb = max(30.0, 10 * limit_s), max(1024.0, 4 * limit_mb)
    best = None
    for _ in range(3):
        t0 = time.monotonic()
        rc, err, reason = run_capped(cmd, hard_s, hard_mb)
        t = time.monotonic() - t0
        if reason:
            sys.exit(f"FAIL over budget: stopped {reason}")
        if rc != 0:
            sys.exit(f"FAIL command failed ({rc}): {err[:2000]}")
        best = t if best is None else min(best, t)
    # The largest peak of any child so far; on Linux ru_maxrss is in KiB.
    mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    print(f"{best:.2f} s (limit {limit_s:g} s), peak {mb:.0f} MB (limit {limit_mb:g} MB)")
    if best > limit_s or mb > limit_mb:
        sys.exit("FAIL over budget")


if __name__ == "__main__":
    main()
