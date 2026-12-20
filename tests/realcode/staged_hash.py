"""The staged elaboration oracle's lines for a project's units (tests/realcode/lib.sh).

Run as `python3 -I staged_hash.py LABEL DIR STD JOBS FLAG...`, with the
units' file names (relative to DIR) on standard input, each followed by a
NUL byte, and BIN, GCC and STAGED_WORK in the environment. For each unit it
runs, in DIR,

  timeout 600 $BIN --cc=$GCC -std=STD FLAG... --cpp=internal --emit=json --diagnostics=json FILE

with standard output and standard error together, and prints `LABEL/FILE
SHA256`: the SHA-256 of that output followed by `exit N` (N the exit
status) and a newline, with, on each line, the directory a source archive
is unpacked into (`STAGED_WORK/src.XXXXXX/`) replaced with `@SRC@/`, the
rest of the temporary directory (`STAGED_WORK/`) with `@WORK@/`, and the
directory of the frontend's own headers
(`${XDG_CACHE_HOME:-$HOME/.cache}/cfrontend/include-...`) with
`@HDRCACHE@`. A run that does not end as the frontend ends (0, or 1 with
its diagnostics: not a failure to launch it, a timeout, a crash, an
uncaught exception or a panic, as tests/staged/run.sh's `frontend_ok`)
gives no line, says so on standard error, and makes the exit status 1.

Up to JOBS units run at once, so that each unit starts only `timeout` and
the frontend; the lines are printed as the units finish (tests/staged/run.sh
sorts them). This is what one `bash -c staged_hash` per unit did, through
mktemp, sed, grep, head, sha256sum and cut, with the same bytes hashed.
"""

import hashlib
import os
import re
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor

FAILED_RUN = re.compile(rb"^(uncaught exception: |PANIC at |INTERNAL PANIC)", re.M)


def env_path(name):
    return os.fsencode(os.environ.get(name, ""))


def main():
    label, d, std, jobs = (os.fsencode(a) for a in sys.argv[1:5])
    flags = sys.argv[5:]
    jobs = int(jobs)
    binary, gcc = os.environ["BIN"], os.environ["GCC"]
    work = env_path("STAGED_WORK")
    # (`${XDG_CACHE_HOME:-${HOME:-}/.cache}`: an empty XDG_CACHE_HOME is unset.)
    hc = env_path("XDG_CACHE_HOME") or env_path("HOME") + b"/.cache"
    # The substitutions are sed's, line by line: none matches a newline.
    subs = [
        (re.compile(re.escape(work) + rb"/src\.[A-Za-z0-9]{6}/"), b"@SRC@/"),
        (re.compile(re.escape(work) + rb"/"), b"@WORK@/"),
        (re.compile(re.escape(hc) + rb'/cfrontend/include-[^/"\n]*'), b"@HDRCACHE@"),
    ]
    files = sys.stdin.buffer.read().split(b"\0")
    if files and files[-1] == b"":
        files.pop()
    lock = threading.Lock()
    # (The shell's `cd DIR` sets PWD, logically, for the frontend.)
    env = dict(os.environb)
    env[b"PWD"] = os.path.normpath(os.path.join(env_path("PWD") or os.getcwdb(), d))

    def say(stream, line):
        with lock:
            stream.buffer.write(line)
            stream.buffer.flush()

    def one(f):
        name = label + b"/" + f
        if not os.path.isdir(d):
            say(sys.stderr, b"FAIL " + name + b": no directory " + d + b"\n")
            return False
        cmd = ["timeout", "600", binary, "--cc=" + gcc, "-std=" + os.fsdecode(std),
               *flags, "--cpp=internal", "--emit=json", "--diagnostics=json", os.fsdecode(f)]
        # (Into a file, as the shell's `> FILE 2>&1`: both streams share one
        # descriptor, so that their order is the frontend's.)
        with tempfile.TemporaryFile() as o:
            try:
                st = subprocess.run(cmd, cwd=d, env=env, stdin=subprocess.DEVNULL, stdout=o,
                                    stderr=subprocess.STDOUT).returncode
            except OSError:
                st = 127
            # (A process killed by a signal, as the shell reports it.)
            if st < 0:
                st = 128 - st
            o.seek(0)
            out = o.read()
        if st not in (0, 1) or FAILED_RUN.search(out):
            # (`$(head -c 200 FILE)`: without NUL bytes and trailing newlines.)
            head = out[:200].replace(b"\0", b"").rstrip(b"\n")
            say(sys.stderr, b"FAIL " + name + b": the run of the frontend failed (exit %d): " % st
                + head + b"\n")
            return False
        out += b"exit %d\n" % st
        for pat, rep in subs:
            out = pat.sub(rep, out)
        say(sys.stdout, name + b" " + hashlib.sha256(out).hexdigest().encode() + b"\n")
        return True

    with ThreadPoolExecutor(max_workers=max(jobs, 1)) as pool:
        ok = all(list(pool.map(one, files)))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
