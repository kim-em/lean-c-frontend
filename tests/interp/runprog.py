#!/usr/bin/env python3
"""Run a compiled test program and record how it ended.

usage: runprog.py PROGRAM STDOUT_FILE

Writes the program's stdout to STDOUT_FILE and prints `exit N`,
`signal N` (the program was killed by signal N) or `timeout`. The program's
stdout is unbuffered (`stdbuf -o0`), so what it wrote before an abnormal
termination is kept, as the interpreter's report shows it.

The program runs with a zero core-size limit (`RLIMIT_CORE`), set in the
child before it executes: no core file is written, and a core-dump handler
that `core_pattern` pipes to (systemd-coredump) is told the limit and drops
the dump at once. The kernel does not apply the limit to a piped dump
itself, so a handler that ignored it could still keep an aborting program
alive while it reads the core; the timeout therefore kills the program's
whole process group with SIGKILL, which also ends a dump in progress, and
the run reports `timeout` rather than waiting for the handler.
"""
import os
import resource
import signal
import subprocess
import sys

# Seconds; RUNPROG_TIMEOUT overrides it (tests/interp/runprog_test.sh).
TIMEOUT = float(os.environ.get("RUNPROG_TIMEOUT", "60"))


def no_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def main():
    prog, out = sys.argv[1], sys.argv[2]
    with open(out, "wb") as f:
        p = subprocess.Popen(["stdbuf", "-o0", prog], stdout=f, stderr=subprocess.DEVNULL,
                             stdin=subprocess.DEVNULL, preexec_fn=no_core,
                             start_new_session=True)
        try:
            rc = p.wait(timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            p.wait()
            print("timeout")
            return 0
    if rc < 0:
        print("signal %d" % -rc)
    else:
        print("exit %d" % rc)
    return 0


if __name__ == "__main__":
    sys.exit(main())
