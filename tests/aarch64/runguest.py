#!/usr/bin/env python3
"""Run a cross-compiled test program under the emulator and record how it ended.

usage: runguest.py PRELOAD PROGRAM STDOUT_FILE

CFRONTEND_RUN is the emulator command (default `qemu-aarch64 -L
/usr/aarch64-linux-gnu`). The guest gets PRELOAD (guest_preload.c, built for
the target) as LD_PRELOAD, through QEMU_SET_ENV, so its stdout is unbuffered
and its fatal signals are reported without a core dump. Writes the
program's stdout to STDOUT_FILE and prints, as tests/interp/runprog.py does,
`exit N` or `signal N`, or else:
  - `timeout`: the program ran past the deadline (it is killed, with its
    process group, by SIGKILL);
  - `not-started: ...`: the emulator did not start the program (no
    `[runguest: started]` line on its stderr).
The exit status is 0 for `exit N` and `signal N`, and 1 otherwise, which
the caller must treat as a failure of the test, never as an observation.
"""
import os
import re
import resource
import shlex
import signal
import subprocess
import sys

DEADLINE = 120


def no_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def main():
    preload, prog, out = sys.argv[1:4]
    run = shlex.split(os.environ.get("CFRONTEND_RUN") or
                      "qemu-aarch64 -L " + os.environ.get("QEMU_LD_PREFIX", "/usr/aarch64-linux-gnu"))
    env = dict(os.environ, QEMU_SET_ENV="LD_PRELOAD=" + preload)
    with open(out, "wb") as f:
        try:
            p = subprocess.Popen(run + [prog], stdout=f, stderr=subprocess.PIPE,
                                 stdin=subprocess.DEVNULL, env=env, preexec_fn=no_core,
                                 start_new_session=True)
        except OSError as e:
            print("not-started: %s" % e)
            return 1
        try:
            _, err = p.communicate(timeout=DEADLINE)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.communicate()
            print("timeout")
            return 1
    text = err.decode("utf-8", "replace")
    if "[runguest: started]" not in text:
        print("not-started: status %d, %s" % (p.returncode, text.strip().splitlines()[:1]))
        return 1
    m = re.search(r"\[runguest: signal (\d+)\]", text)
    if m:
        print("signal %d" % int(m.group(1)))
    elif p.returncode < 0:
        print("signal %d" % -p.returncode)
    else:
        print("exit %d" % p.returncode)
    return 0


if __name__ == "__main__":
    sys.exit(main())
