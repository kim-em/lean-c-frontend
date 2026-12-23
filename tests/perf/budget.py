# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Run a command and fail if it takes longer than LIMIT (wall clock, best
of three runs) or its peak resident memory exceeds MEGABYTES.

LIMIT is in seconds, or with --units=EXE in calibration units: the run's
time in milliseconds divided by the calibration time in milliseconds, that
of `EXE --calibrate=N`, the workload tests/perf/scaling.py divides its
times by (its `calibrate`: the same command, the best of its RUNS runs),
measured on the same machine just before the runs. So a budget in units
does not depend on the speed of the runner, as the scaling baselines do
not (decision 92). The limits are chosen as the seconds wanted on the
median CI runner divided by MEDIAN_CALIBRATION_MS (below), and the line
printed gives both measures, with the limit's seconds on that runner.

A run is also stopped, and fails, as soon as it passes a hard limit: ten
times the limit in seconds (at least 30 s) of wall clock, or four times
MEGABYTES (at least 1024 MB) of resident memory, polled from /proc every
50 ms. So a regression to exponential work (#445: a type printed in full)
fails the budget instead of exhausting the machine.

Usage: budget.py [--units=EXE] LIMIT MEGABYTES COMMAND...
       budget.py --self-test
"""
import os
import signal
import subprocess
import sys
import tempfile
import time

# scaling.py is beside this script; `python3 -I` leaves its directory off
# the path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scaling  # noqa: E402

# The calibration time of the median CI runner, in ms (decision 92a): the
# median, over 65 jobs of 14 nightly runs (2026-12-18 to 2026-12-23: the
# `nightly` job and the `perf-baselines` shards), of each job's median
# `(calibration X ms)` line of scaling.py, each of them the best of 5 runs:
#
#   model                     jobs  median  range         sqlite3.c, s
#   AMD EPYC 9V45               13    99.7   95.3-109.0   1.41
#   Intel Xeon 6975P-C          12   125.4  122.2-129.8   1.46, 1.47
#   AMD EPYC 9V74               11   126.0  123.8-129.4   1.67, 1.96
#   Intel Xeon 6973P-C           1   137.6                1.55
#   AMD EPYC 7763               21   154.8  151.7-161.0   2.15-2.36
#   Intel Xeon Platinum 8573C    6   158.8  127.0-167.3   1.52, 1.84
#   Intel Xeon Platinum 8370C    1   190.4                2.37
#
# Runs 50272119360, 50349699687, 50428471795, 50488425876, 50503609767,
# 50522345592, 50552023261, 51117783899 and 51198784589 (each with six
# perf-baselines shards), and 50216451727, 50436961440, 50575105985,
# 50720830930 and 50962255013 (the nightly job only). The median is 127.0
# ms (between the 9V74 and the 6975P-C runners), so 2 s is 15.75 units and
# 3 s 23.6 (tests/realcode/run.sh). The dev host (AMD EPYC 9R14) measures
# about 134 ms.
MEDIAN_CALIBRATION_MS = 127.0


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
    """Run `cmd`; return (returncode, stderr, reason, peak MB), `reason`
    saying which hard limit stopped it, if one did. The peak is this run's
    alone (with the children it waited for), from wait4, so that earlier
    runs, the calibration's among them, do not count."""
    with tempfile.TemporaryFile(mode="w+") as errf:
        p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=errf, text=True,
                             start_new_session=True)
        t0 = time.monotonic()
        reason = None
        while True:
            pid, status, ru = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            if time.monotonic() - t0 > hard_s:
                reason = f"past the hard deadline of {hard_s:g} s"
            elif rss_mb(p.pid) > hard_mb:
                reason = f"past the hard memory cap of {hard_mb:g} MB"
            if reason:
                os.killpg(p.pid, signal.SIGKILL)
                _, status, ru = os.wait4(p.pid, 0)
                break
            time.sleep(0.05)
        # Reaped here, not by Popen.
        p.returncode = os.waitstatus_to_exitcode(status)
        errf.seek(0)
        err = errf.read()
    # On Linux ru_maxrss is in KiB.
    return p.returncode, err, reason, ru.ru_maxrss / 1024


# Caps on each calibration run, fixed because they cannot depend on the
# calibration: it takes about 100 to 200 ms and 170 MB.
CAL_HARD_S = 60.0
CAL_HARD_MB = 2048.0


def calibration_ms(exe, hard_s=CAL_HARD_S, hard_mb=CAL_HARD_MB):
    """The calibration time on this machine, in ms: scaling.py's (the same
    command, `calibrate`, and the best of its RUNS runs), each run under
    the hard caps; exits with the failure otherwise."""
    cmd = [exe, f"--calibrate={scaling.CALIBRATION_N}"]
    best = None
    for _ in range(scaling.RUNS):
        rc, err, reason, _ = run_capped(cmd, hard_s, hard_mb)
        if reason:
            sys.exit(f"FAIL calibration: stopped {reason}")
        if rc != 0:
            sys.exit(f"FAIL calibration failed ({rc}): {err[:2000]}")
        try:
            c = scaling.parse_phases(err, ["calibrate"])["calibrate"]
        except ValueError as e:
            sys.exit(f"FAIL calibration: bad timing output: {e}\n{err[:2000]}")
        best = c if best is None else min(best, c)
    return best


def units(seconds, cal_ms):
    """`seconds` in calibration units, for a calibration of `cal_ms`."""
    return seconds * 1000 / cal_ms


def report(best, mb, limit, limit_mb, cal_ms=None):
    """The line printed and whether the run is over budget: `limit` is in
    seconds, or in units when `cal_ms` is given."""
    if cal_ms is None:
        line = f"{best:.2f} s (limit {limit:g} s)"
        over = best > limit
    else:
        u = units(best, cal_ms)
        line = (f"{best:.2f} s = {u:.1f} units (calibration {cal_ms:.0f} ms; limit {limit:g} units"
                f" = {limit * MEDIAN_CALIBRATION_MS / 1000:.3g} s on the median runner)")
        over = u > limit
    return line + f", peak {mb:.0f} MB (limit {limit_mb:g} MB)", over or mb > limit_mb


def measure(limit, limit_mb, cmd, cal_ms=None, runs=3):
    """Run `cmd` `runs` times; return (best time in s, largest peak in MB),
    or exit with the failure. The hard deadline is ten times the limit in
    seconds (on this machine, when `limit` is in units)."""
    limit_s = limit if cal_ms is None else limit * cal_ms / 1000
    hard_s, hard_mb = max(30.0, 10 * limit_s), max(1024.0, 4 * limit_mb)
    best, peak = None, 0.0
    for _ in range(runs):
        t0 = time.monotonic()
        rc, err, reason, mb = run_capped(cmd, hard_s, hard_mb)
        t = time.monotonic() - t0
        if reason:
            sys.exit(f"FAIL over budget: stopped {reason}")
        if rc != 0:
            sys.exit(f"FAIL command failed ({rc}): {err[:2000]}")
        best = t if best is None else min(best, t)
        peak = max(peak, mb)
    return best, peak


def stand_in(tmp, name, body):
    """An executable stand-in for lean-cfront's calibration: a shell script
    that checks its argument and runs `body`."""
    exe = os.path.join(tmp, name)
    with open(exe, "w") as f:
        f.write('#!/bin/sh\n[ "$1" = --calibrate=%d ] || exit 3\n%s\n'
                % (scaling.CALIBRATION_N, body))
    os.chmod(exe, 0o755)
    return exe


def self_test():
    # The conversion, and the verdicts either side of the limit (the
    # boundary is tested here, on given times, not on measured ones).
    assert abs(units(2.36, 166) - 14.217) < 0.001
    assert abs(units(2.0, MEDIAN_CALIBRATION_MS) - 15.748) < 0.001
    line, over = report(2.36, 402, 15.75, 1024, cal_ms=166)
    assert line == ("2.36 s = 14.2 units (calibration 166 ms; limit 15.75 units = 2 s on the"
                    " median runner), peak 402 MB (limit 1024 MB)"), line
    assert not over
    assert not report(2.36, 402, 15.75, 1024, cal_ms=150)[1]   # 15.7 units
    assert report(2.36, 402, 15.75, 1024, cal_ms=149)[1]   # 15.8 units
    assert report(2.0, 1025, 15.75, 1024, cal_ms=200)[1]   # memory
    assert report(1.99, 10, 2, 1024) == ("1.99 s (limit 2 s), peak 10 MB (limit 1024 MB)", False)
    assert report(2.01, 10, 2, 1024)[1]
    with tempfile.TemporaryDirectory() as tmp:
        # End to end, with a stand-in whose calibration takes 50 ms and
        # 200 MB (written, so resident): a `sleep 0.3` measures 6 units
        # or more, and its peak does not include the calibration's.
        py = sys.executable
        exe = stand_in(tmp, "cal", f'"{py}" -I -c \'b = b"x" * (200 << 20)\'\n'
                                   'echo "phase calibrate 50.0 ms" >&2')
        cal = calibration_ms(exe)
        assert cal == 50.0, cal
        best, mb = measure(100, 1024, ["sleep", "0.3"], cal_ms=cal, runs=1)
        assert best >= 0.3, best
        assert mb < 100, mb
        assert not report(best, mb, 100, 1024, cal_ms=cal)[1], units(best, cal)
        assert report(best, mb, 5, 1024, cal_ms=cal)[1], units(best, cal)
        # A calibration that does not finish, or fails, fails the budget.
        for body, hard_s in [("sleep 30", 0.5), ("exit 4", CAL_HARD_S),
                             ('echo "phase calibrate x ms" >&2', CAL_HARD_S)]:
            try:
                calibration_ms(stand_in(tmp, "bad", body), hard_s=hard_s)
            except SystemExit as e:
                assert str(e).startswith("FAIL calibration"), e
            else:
                raise AssertionError(f"calibration {body!r} passed")
    print("budget self-tests passed")


def main():
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    exe = None
    if args and args[0].startswith("--units="):
        exe = args.pop(0)[len("--units="):]
    if len(args) < 3 or exe == "":
        sys.exit(__doc__.split("\n\n")[-1])
    limit, limit_mb, cmd = float(args[0]), float(args[1]), args[2:]
    cal_ms = calibration_ms(exe) if exe is not None else None
    best, mb = measure(limit, limit_mb, cmd, cal_ms)
    line, over = report(best, mb, limit, limit_mb, cal_ms)
    print(line)
    if over:
        sys.exit("FAIL over budget")


if __name__ == "__main__":
    main()
