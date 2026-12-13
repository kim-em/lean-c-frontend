#!/usr/bin/env python3
"""Run a compiled test program and record how it ended.

usage: runprog.py PROGRAM STDOUT_FILE

Writes the program's stdout to STDOUT_FILE and prints `exit N`,
`signal N` (the program was killed by signal N) or `timeout`. The program's
stdout is unbuffered (`stdbuf -o0`), so what it wrote before an abnormal
termination is kept, as the interpreter's report shows it.
"""
import subprocess
import sys


def main():
    prog, out = sys.argv[1], sys.argv[2]
    with open(out, "wb") as f:
        try:
            r = subprocess.run(["stdbuf", "-o0", prog], stdout=f, stderr=subprocess.DEVNULL,
                               stdin=subprocess.DEVNULL, timeout=60)
        except subprocess.TimeoutExpired:
            print("timeout")
            return 0
    if r.returncode < 0:
        print("signal %d" % -r.returncode)
    else:
        print("exit %d" % r.returncode)
    return 0


if __name__ == "__main__":
    sys.exit(main())
