"""The staged elaboration oracle's lines for a project's units (tests/realcode/lib.sh).

Run as `python3 -I staged_hash.py LABEL DIR STD JOBS FLAG...`, with the
units' file names (relative to DIR) on standard input, each followed by a
NUL byte, and BIN, GCC and STAGED_WORK in the environment. For each unit it
runs, in DIR,

  timeout 600 $BIN --cc=$GCC -std=STD FLAG... --cpp=internal --emit=json --diagnostics=json FILE

with standard output and standard error together, and prints `LABEL/FILE
SHA256` (`LABEL/FILE@-std=STD,FLAG,...` with STAGED_CONFIG=1, for a
configuration other than the project's, #501): the SHA-256 of that output followed by `exit N` (N the exit
status) and a newline, with, on each line, the directory a source archive
is unpacked into (`STAGED_WORK/src.XXXXXX/`) replaced with `@SRC@/`, the
rest of the temporary directory (`STAGED_WORK/`) with `@WORK@/`, and the
directory of the frontend's own headers
(`${XDG_CACHE_HOME:-$HOME/.cache}/cfrontend/include-...`) with
`@HDRCACHE@`. A run that does not end as the frontend ends (0, or 1 with
its diagnostics: not a failure to launch it, a timeout, a crash, an
uncaught exception, a panic or a refused command line, as
tests/staged/run.sh's `frontend_ok`)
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

# The starts of the lines of a failed run (`frontend_ok`). GNU grep, on
# output with a NUL byte (binary), takes NUL as a line boundary too.
# (A refused command line: `lean-cfront: error: `, or a diagnostic `cli.*`
# as --diagnostics=json writes it, #585.)
FAILED_RUN = (b"uncaught exception: ", b"PANIC at ", b"INTERNAL PANIC", b"lean-cfront: error: ",
              b'{"format":"cfrontend/diagnostic","version":1,"id":"cli.')


def failed_line(line):
    if b"\0" not in line:
        return line.startswith(FAILED_RUN)
    return any(p.startswith(FAILED_RUN) for p in line.split(b"\0"))


def env_path(name):
    # (As `$(printf '%s' "$NAME" | sed ...)`, without trailing newlines.)
    return os.fsencode(os.environ.get(name, "")).rstrip(b"\n")


def main():
    label, d, std = (os.fsencode(a) for a in sys.argv[1:4])
    flags = sys.argv[5:]
    # (As `xargs -P JOBS`: a count of 0 is no limit.)
    try:
        jobs = int(sys.argv[4], 10)
        if jobs < 0:
            raise ValueError
    except ValueError:
        sys.stderr.write("staged_hash.py: JOBS (%s) must be a non-negative integer\n" % sys.argv[4])
        sys.exit(1)
    binary, gcc = os.environ["BIN"], os.environ["GCC"]
    work = env_path("STAGED_WORK")
    dump = env_path("STAGED_DUMP")
    # (`${XDG_CACHE_HOME:-${HOME:-}/.cache}`: an empty XDG_CACHE_HOME is unset.)
    hc = (os.fsencode(os.environ.get("XDG_CACHE_HOME", ""))
          or os.fsencode(os.environ.get("HOME", "")) + b"/.cache").rstrip(b"\n")
    # The substitutions are sed's, applied in turn to each line.
    subs = [
        (re.compile(re.escape(work) + rb"/src\.[A-Za-z0-9]{6}/"), b"@SRC@/"),
        (re.compile(re.escape(work) + rb"/"), b"@WORK@/"),
        (re.compile(re.escape(hc) + rb'/cfrontend/include-[^/"\n]*'), b"@HDRCACHE@"),
    ]
    files = sys.stdin.buffer.read().split(b"\0")
    if files and files[-1] == b"":
        files.pop()
    lock = threading.Lock()
    # The shell's `cd DIR` is logical: DIR (relative to PWD) with `.` and
    # `..` taken away textually; the frontend runs there, with that PWD.
    # (The callers' directories are absolute, so CDPATH plays no part.)
    cwd = os.path.normpath(os.path.join(os.fsencode(os.environ.get("PWD", "")) or os.getcwdb(), d))
    env = dict(os.environb)
    env[b"PWD"] = cwd

    def say(stream, line):
        with lock:
            stream.buffer.write(line)
            stream.buffer.flush()

    def fail(name, st, o):
        # (`$(head -c 200 FILE)`: without NUL bytes and trailing newlines.)
        o.seek(0)
        head = o.read(200).replace(b"\0", b"").rstrip(b"\n")
        say(sys.stderr, b"FAIL " + name + b": the run of the frontend failed (exit %d): " % st
            + head + b"\n")
        return False

    # (With STAGED_CONFIG=1, an entry of another configuration of the units,
    # #501: `LABEL/FILE@-std=STD,FLAG,...`, the options as given, joined by
    # commas, as tests/staged/run.sh names a corpus file's.)
    suffix = (b"@" + b",".join([b"-std=" + std] + [os.fsencode(a) for a in flags])
              if os.environ.get("STAGED_CONFIG") == "1" else b"")

    def one(f):
        name = label + b"/" + f + suffix
        if not os.path.isdir(d):
            say(sys.stderr, b"FAIL " + name + b": no directory " + d + b"\n")
            return False
        cmd = ["timeout", "600", binary, "--cc=" + gcc, "-std=" + os.fsdecode(std),
               *flags, "--cpp=internal", "--emit=json", "--diagnostics=json", os.fsdecode(f)]
        # (Into a file, as the shell's `> FILE 2>&1`: both streams share one
        # descriptor, so that their order is the frontend's.)
        with tempfile.TemporaryFile() as o:
            try:
                st = subprocess.run(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=o,
                                    stderr=subprocess.STDOUT).returncode
            except OSError as e:
                # (As the shell: 126 for a command it cannot run, 127 for
                # one it cannot find, with the reason in the output.)
                st = 126 if isinstance(e, PermissionError) else 127
                o.write(os.fsencode(str(e)) + b"\n")
            # (A process killed by a signal, as the shell reports it.)
            if st < 0:
                st = 128 - st
            if st not in (0, 1):
                return fail(name, st, o)
            # One line at a time, as grep and sed (whose memory is a line):
            # `exit N` and a newline are appended to the output, so that
            # they end its last line when that has no newline.
            o.seek(0)
            h = hashlib.sha256()
            # (With STAGED_DUMP, a directory, the bytes hashed are kept there
            # too, named by the entry with each `%` `%25` and then each `/`
            # `%2F`, which is reversible, as tests/staged/run.sh, for
            # tests/staged/bijection.sh.)
            keep = (open(os.path.join(dump, name.replace(b"%", b"%25").replace(b"/", b"%2F")), "wb")
                    if dump else None)
            try:
                for line in o:
                    if failed_line(line):
                        return fail(name, st, o)
                    if not line.endswith(b"\n"):
                        line += b"exit %d\n" % st
                        st = None
                    for pat, rep in subs:
                        line = pat.sub(rep, line)
                    h.update(line)
                    if keep:
                        keep.write(line)
                if st is not None:
                    h.update(b"exit %d\n" % st)
                    if keep:
                        keep.write(b"exit %d\n" % st)
            finally:
                if keep:
                    keep.close()
        say(sys.stdout, name + b" " + h.hexdigest().encode() + b"\n")
        return True

    with ThreadPoolExecutor(max_workers=jobs or max(len(files), 1)) as pool:
        ok = all(list(pool.map(one, files)))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
