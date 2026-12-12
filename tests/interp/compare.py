#!/usr/bin/env python3
"""Check an interpreter run (`lean-cfront --run` output) against expectations.

usage:
  compare.py prog RUN_OUTPUT GCC_STDOUT GCC_STATUS
      PASS (exit 0) iff some observation is `exit S` with byte-identical
      stdout (or `abort` when GCC died by a signal, status > 128), and no
      observation is `ub` or `unsupported`. Exit 2 means skipped: every
      observation is out-of-fuel.
  compare.py ub RUN_OUTPUT REASON
      PASS iff every observation is `ub REASON`.
  compare.py unsupported RUN_OUTPUT WHAT
      PASS iff every observation is `unsupported WHAT`.
Failures print one line of detail and exit 1.
"""
import sys


def parse(data):
    """Parse the --run output into a list of (outcome, stdout bytes)."""
    lines_end = data.find(b"\n")
    if lines_end < 0 or not data.startswith(b"run: "):
        raise ValueError("missing 'run:' header")
    pos = lines_end + 1
    obs = []
    while pos < len(data):
        end = data.find(b"\n", pos)
        if end < 0:
            raise ValueError("truncated observation header")
        head = data[pos:end].decode("utf-8", "replace")
        prefix = "observation %d: " % (len(obs) + 1)
        if not head.startswith(prefix):
            raise ValueError("bad observation line: %r" % head)
        outcome = head[len(prefix):]
        pos = end + 1
        end = data.find(b"\n", pos)
        if end < 0:
            raise ValueError("missing stdout line")
        sl = data[pos:end].decode()
        if not sl.startswith("stdout "):
            raise ValueError("bad stdout line: %r" % sl)
        n = int(sl[len("stdout "):])
        pos = end + 1
        out = data[pos:pos + n]
        if len(out) != n:
            raise ValueError("stdout shorter than announced")
        pos += n
        if data[pos:pos + 1] != b"\n":
            raise ValueError("missing newline after stdout bytes")
        pos += 1
        obs.append((outcome, out))
    if not obs:
        raise ValueError("no observations")
    return obs


def kind(outcome):
    return outcome.split(" ", 1)[0]


def word(outcome, i):
    parts = outcome.split(" ")
    return parts[i] if len(parts) > i else ""


def summary(obs):
    return "; ".join(o for o, _ in obs)


def main():
    mode = sys.argv[1]
    with open(sys.argv[2], "rb") as f:
        data = f.read()
    try:
        obs = parse(data)
    except ValueError as e:
        print("unparsable interpreter output (%s): %r" % (e, data[:200]))
        return 1
    if mode == "prog":
        with open(sys.argv[3], "rb") as f:
            gout = f.read()
        status = int(sys.argv[4])
        bad = [o for o, _ in obs if kind(o) in ("ub", "unsupported")]
        if bad:
            print("interpreter reports: %s" % bad[0])
            return 1
        if all(kind(o) == "out-of-fuel" for o, _ in obs):
            print("skipped: out of fuel")
            return 2
        for o, out in obs:
            if status > 128 and o == "abort":
                return 0
            if o == "exit %d" % status and out == gout:
                return 0
        print("gcc gave status %d with stdout %r; interpreter observations: %s; first stdout %r"
              % (status, gout[:120], summary(obs), obs[0][1][:120]))
        return 1
    expect = sys.argv[3]
    for o, _ in obs:
        if kind(o) != mode or word(o, 1) != expect:
            print("expected every observation to be '%s %s', got: %s" % (mode, expect, summary(obs)))
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
