"""The listener guard of Valkey's Tcl tests (valkey.sh).

    valkey-listen.py ROOT-PID OUT STOP

Every 0.1 s, until the file STOP exists or ROOT-PID exits, reads the TCP
sockets of ROOT-PID's network namespace (/proc/ROOT-PID/net/tcp and tcp6:
the suite may run in a namespace of its own) and, for each
socket listening on an address that is not a loopback one (127.0.0.0/8, ::1
and ::ffff:127.0.0.0/104), finds the processes holding it: if one of them is
ROOT-PID or a descendant of it, writes a line `PID COMMAND ADDRESS:PORT` to OUT.
Exits 1 if it wrote one, else 0. It samples, so a listener that opens and
closes between two samples is not seen; the units are also checked before
they run (valkey.sh).

    valkey-listen.py --classify FILE

prints the address:port of each socket of FILE (in the format of
/proc/net/tcp or /proc/net/tcp6) listening on an address that is not a
loopback one, one per line (the self-test).
"""

import os
import sys
import time

LISTEN = "0A"


def address(hexaddr):
    """The address of a /proc/net/tcp{,6} local address (hex, as the kernel
    prints it: each 32-bit word in host order, little-endian here), as text,
    and whether it is a loopback address."""
    a, p = hexaddr.split(":")
    port = int(p, 16)
    words = [bytes.fromhex(a[i:i + 8])[::-1] for i in range(0, len(a), 8)]
    raw = b"".join(words)
    if len(raw) == 4:
        text = ".".join(str(b) for b in raw)
        return f"{text}:{port}", raw[0] == 127
    groups = [raw[i:i + 2].hex() for i in range(0, 16, 2)]
    text = "[" + ":".join(groups) + f"]:{port}"
    loop = raw == bytes(15) + b"\x01" or (raw[:12] == bytes(10) + b"\xff\xff" and raw[12] == 127)
    return text, loop


def nonloopback(path):
    """(inode, address) of each socket of path listening off loopback."""
    out = []
    try:
        with open(path) as f:
            lines = f.read().splitlines()[1:]
    except OSError:
        return out
    for line in lines:
        cols = line.split()
        if len(cols) < 10 or cols[3] != LISTEN:
            continue
        text, loop = address(cols[1])
        if not loop:
            out.append((cols[9], text))
    return out


def parents():
    """pid -> parent pid, of every process."""
    pp = {}
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            with open(f"/proc/{d}/stat") as f:
                s = f.read()
            pp[int(d)] = int(s[s.rindex(")") + 2:].split()[1])
        except (OSError, ValueError, IndexError):
            pass
    return pp


def holders(inode):
    """The pids with a descriptor of socket inode."""
    want = f"socket:[{inode}]"
    found = []
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            for fd in os.listdir(f"/proc/{d}/fd"):
                try:
                    if os.readlink(f"/proc/{d}/fd/{fd}") == want:
                        found.append(int(d))
                        break
                except OSError:
                    pass
        except OSError:
            pass
    return found


def descends(pid, root, pp):
    seen = set()
    while pid and pid not in seen:
        if pid == root:
            return True
        seen.add(pid)
        pid = pp.get(pid, 0)
    return False


def command(pid):
    try:
        with open(f"/proc/{pid}/cmdline", "rb") as f:
            return f.read().replace(b"\0", b" ").decode(errors="replace").strip()[:200]
    except OSError:
        return "?"


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--classify":
        for _, text in nonloopback(sys.argv[2]):
            print(text)
        return 0
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    root, out, stop = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    judged = set()  # inodes already looked at
    bad = 0
    with open(out, "w") as o:
        while not os.path.exists(stop) and os.path.exists(f"/proc/{root}"):
            for path in (f"/proc/{root}/net/tcp", f"/proc/{root}/net/tcp6"):
                for inode, text in nonloopback(path):
                    if inode in judged:
                        continue
                    judged.add(inode)
                    pp = parents()
                    for pid in holders(inode):
                        if descends(pid, root, pp):
                            o.write(f"{pid} {command(pid)} {text}\n")
                            o.flush()
                            bad = 1
                            break
            time.sleep(0.1)
    return bad


if __name__ == "__main__":
    sys.exit(main())
