"""The listener guard of Valkey's Tcl tests (valkey.sh).

    valkey-listen.py ROOT-PID OUT STOP

Every 0.1 s, until the file STOP exists or ROOT-PID exits, reads the TCP
sockets of ROOT-PID's network namespace (/proc/ROOT-PID/net/tcp and tcp6:
the suite may run in a namespace of its own) and looks at each socket
listening on an address other than 127.0.0.1 (or ::ffff:127.0.0.1, the same
address on an IPv6 socket): ::1 and the rest of 127.0.0.0/8 too. When
ROOT-PID is in a network namespace other than this one (made for the suite)
every such socket is a failure; otherwise (the host's namespace, shared
with other programs) only one that ROOT-PID or a descendant of it holds.
The failure is a line `PID COMMAND ADDRESS:PORT` in OUT (PID `?` when the
holder is not known). If /proc/ROOT-PID/net/tcp cannot be read while
ROOT-PID is alive, that is a failure too, so that the guard cannot pass
without looking. At the first failure, as soon as it is found, the guard
stops the run: it kills ROOT-PID's process group (valkey.sh makes ROOT-PID
the leader of one), so that nothing goes on listening, and exits 1; else
it exits 0. It samples, so a listener that opens and closes between two
samples is not seen; valkey.sh also checks the units before they run.

    valkey-listen.py --classify FILE

prints the address:port of each socket of FILE (in the format of
/proc/net/tcp or /proc/net/tcp6) listening on an address other than
127.0.0.1, one per line (the self-test).

    valkey-listen.py --group PGID

prints `PID COMMAND` for each process of process group PGID (what a run of
the suite left behind, before valkey.sh kills it).
"""

import os
import signal
import sys
import time

LISTEN = "0A"
V4_LOCAL = bytes([127, 0, 0, 1])
V4_MAPPED = bytes(10) + b"\xff\xff"


def address(hexaddr):
    """The address of a /proc/net/tcp{,6} local address (hex, as the kernel
    prints it: each 32-bit word in host order, little-endian here), as text,
    and whether it is 127.0.0.1."""
    a, p = hexaddr.split(":")
    port = int(p, 16)
    raw = b"".join(bytes.fromhex(a[i:i + 8])[::-1] for i in range(0, len(a), 8))
    if len(raw) == 4:
        return ".".join(str(b) for b in raw) + f":{port}", raw == V4_LOCAL
    groups = [raw[i:i + 2].hex() for i in range(0, 16, 2)]
    return "[" + ":".join(groups) + f"]:{port}", raw == V4_MAPPED + V4_LOCAL


def offending(path):
    """(inode, address) of each socket of path listening on an address other
    than 127.0.0.1, or None if path cannot be read."""
    try:
        with open(path) as f:
            lines = f.read().splitlines()[1:]
    except OSError:
        return None
    out = []
    for line in lines:
        cols = line.split()
        if len(cols) < 10 or cols[3] != LISTEN:
            continue
        text, ok = address(cols[1])
        if not ok:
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


def alive(pid):
    """Whether pid exists and has not exited (a zombie has no namespaces)."""
    try:
        with open(f"/proc/{pid}/stat") as f:
            s = f.read()
        return s[s.rindex(")") + 2:].split()[0] not in ("Z", "X")
    except (OSError, ValueError, IndexError):
        return False


def own_namespace(root):
    """Whether root is in a network namespace other than this process's."""
    try:
        return os.readlink(f"/proc/{root}/ns/net") != os.readlink("/proc/self/ns/net")
    except OSError:
        return False


def halt(root, o):
    """Kills root's process group, if root leads one."""
    try:
        if os.getpgid(root) == root:
            os.killpg(root, signal.SIGKILL)
            o.write(f"? the run (process group {root}) is stopped\n")
            o.flush()
    except OSError:
        pass


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--group":
        for d in os.listdir("/proc"):
            if not d.isdigit():
                continue
            try:
                with open(f"/proc/{d}/stat") as f:
                    st = f.read()
                if int(st[st.rindex(")") + 2:].split()[2]) == int(sys.argv[2]):
                    print(d, command(d))
            except (OSError, ValueError, IndexError):
                pass
        return 0
    if len(sys.argv) == 3 and sys.argv[1] == "--classify":
        for _, text in offending(sys.argv[2]) or []:
            print(text)
        return 0
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    root, out, stop = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    judged = set()  # (inode, namespace) already looked at
    with open(out, "w") as o:
        while not os.path.exists(stop) and alive(root):
            own = own_namespace(root)
            for path in (f"/proc/{root}/net/tcp", f"/proc/{root}/net/tcp6"):
                socks = offending(path)
                if socks is None:
                    # (An IPv6 table may be missing; the IPv4 one is needed,
                    # unless root has just exited.)
                    if path.endswith("tcp") and alive(root):
                        o.write(f"? cannot read {path}\n")
                        o.flush()
                        halt(root, o)
                        return 1
                    continue
                for inode, text in socks:
                    if (inode, own) in judged:
                        continue
                    judged.add((inode, own))
                    pp = parents()
                    mine = [p for p in holders(inode) if descends(p, root, pp)]
                    if mine:
                        o.write(f"{mine[0]} {command(mine[0])} {text}\n")
                    elif own:
                        o.write(f"? (inode {inode}) {text}\n")
                    else:
                        continue
                    o.flush()
                    halt(root, o)
                    return 1
            time.sleep(0.1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
