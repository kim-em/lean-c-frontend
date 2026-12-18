#!/usr/bin/env python3
"""Check an interpreter run (`lean-cfront --run` output) against expectations.

usage:
  compare.py prog RUN_OUTPUT GCC_STDOUT GCC_STATUS [EXPECT]
      GCC_STATUS is what runprog.py printed: `exit N` or `signal N`.
      PASS (exit 0) iff some observation is `exit N` (or `abort`, when GCC
      was killed by SIGABRT) with byte-identical stdout, and no observation
      is `ub` or `unsupported`. Exit 2 means skipped: every observation is
      out-of-fuel. With EXPECT (a file listing the results valid C allows:
      for each, a line `exit N` or `abort` and a line with its stdout as a
      Python string literal), GCC's result must be one of them, and the
      interpreter's observations must be exactly those results when its
      exploration is complete, and some of them otherwise.
  compare.py ub RUN_OUTPUT REASON [N...]
      PASS iff every observation is `ub REASON`. With exit statuses N, for
      a program undefined in some orders of evaluation only: every
      observation is `ub REASON` or `exit N` for one of them, some
      observation is `ub REASON`, and a complete exploration finds each
      `exit N` too.
  compare.py unsupported RUN_OUTPUT WHAT
      PASS iff every observation is `unsupported WHAT`.
  compare.py expect EXPECT STDOUT STATUS
      PASS iff the result of a compiled program (STATUS as runprog.py
      prints it, with STDOUT) is one that the expect file EXPECT lists.
Failures print one line of detail and exit 1.
"""
import ast
import sys


def parse(data):
    """Parse the --run output into a list of (outcome, stdout bytes)."""
    lines_end = data.find(b"\n")
    if lines_end < 0 or not data.startswith(b"run: "):
        raise ValueError("missing 'run:' header")
    pos = lines_end + 1
    # The line `floating: forced` or `floating: free LOC` (docs/INTERP.md).
    end = data.find(b"\n", pos)
    if end < 0 or not data[pos:end].startswith(b"floating: "):
        raise ValueError("missing 'floating:' line")
    pos = end + 1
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


def complete(data):
    return data[:data.find(b"\n")].endswith(b"(complete)")


def parse_expect(path):
    with open(path, encoding="utf-8") as f:
        lines = [l for l in f.read().split("\n") if l.strip()]
    if len(lines) % 2:
        raise ValueError("an expect file has pairs of lines")
    return {(lines[i], ast.literal_eval(lines[i + 1]).encode("latin-1"))
            for i in range(0, len(lines), 2)}


def gcc_outcome(status):
    """The interpreter outcome matching runprog.py's status, or None."""
    if status.startswith("exit "):
        return status
    if status == "signal 6":
        return "abort"
    return None


def kind(outcome):
    return outcome.split(" ", 1)[0]


def word(outcome, i):
    parts = outcome.split(" ")
    return parts[i] if len(parts) > i else ""


def summary(obs):
    return "; ".join(o for o, _ in obs)


def main():
    mode = sys.argv[1]
    if mode == "expect":
        allowed = parse_expect(sys.argv[2])
        with open(sys.argv[3], "rb") as f:
            out = f.read()
        g = gcc_outcome(sys.argv[4])
        if (g, out) not in allowed:
            print("the program gave %s with stdout %r, which %s does not allow"
                  % (sys.argv[4], out[:120], sys.argv[2]))
            return 1
        return 0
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
        status = sys.argv[4]
        bad = [o for o, _ in obs if kind(o) in ("ub", "unsupported")]
        if bad:
            print("interpreter reports: %s" % bad[0])
            return 1
        if all(kind(o) == "out-of-fuel" for o, _ in obs):
            print("skipped: out of fuel")
            return 2
        g = gcc_outcome(status)
        if g is None:
            print("gcc's program ended with %s, which no interpreter outcome matches" % status)
            return 1
        if len(sys.argv) > 5:
            allowed = parse_expect(sys.argv[5])
            if (g, gout) not in allowed:
                print("gcc gave %s with stdout %r, which the expect file does not allow" % (g, gout[:120]))
                return 1
            found = {(o, out) for o, out in obs if kind(o) != "out-of-fuel"}
            extra = found - allowed
            if extra:
                print("interpreter observation not in the expect file: %r" % sorted(extra)[0:1])
                return 1
            if complete(data) and found != allowed:
                print("complete exploration missed allowed results: %r" % sorted(allowed - found))
                return 1
            return 0
        for o, out in obs:
            if o == g and out == gout:
                return 0
        print("gcc gave %s with stdout %r; interpreter observations: %s; first stdout %r"
              % (g, gout[:120], summary(obs), obs[0][1][:120]))
        return 1
    expect = sys.argv[3]
    exits = {"exit %s" % n for n in sys.argv[4:]}
    if exits:
        found = {o for o, _ in obs}
        other = [o for o in found if o not in exits and (kind(o) != mode or word(o, 1) != expect)]
        if other:
            print("expected every observation to be '%s %s' or one of %s, got: %s"
                  % (mode, expect, sorted(exits), summary(obs)))
            return 1
        if not any(kind(o) == mode for o in found):
            print("expected some observation to be '%s %s', got: %s" % (mode, expect, summary(obs)))
            return 1
        if complete(data) and not exits <= found:
            print("complete exploration missed %s: %s" % (sorted(exits - found), summary(obs)))
            return 1
        return 0
    for o, _ in obs:
        if kind(o) != mode or word(o, 1) != expect:
            print("expected every observation to be '%s %s', got: %s" % (mode, expect, summary(obs)))
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
