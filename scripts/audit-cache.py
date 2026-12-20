"""The per-module result cache of scripts/audit.sh (issue #426).

A module's audit result (the output and exit status of `audit MODULE`) is a
function of the audit tool and of the module data that `importModules`
loads for the module: its own files and those of every module it imports,
transitively (the constants it checks use constants of those modules, whose
axioms `collectAxioms` follows, and the attributes it reads are their
environment extension entries).

Snapshot. So that the files hashed are exactly the files the audit reads,
whatever builds run meanwhile, a cached or newly cached result is always
about a private snapshot: `snapshot` links (hard links, or copies where
linking fails) every file that `importModules` may read for each module of
the import graph of `audit --deps` (`.olean`, `.olean.server`,
`.olean.private`, `.ir.sig` and `.ir`) into one search-path directory,
under the module's path, so that no build can rename other files into its
paths. `audit --deps` then runs again on the snapshot alone, and `keys`
keys only the modules whose whole import graph resolved into the snapshot.
The audit of a module that is not cached runs on the snapshot too
(LEAN_PATH is the snapshot alone, before the toolchain's own directory,
which `initSearchPath` appends: every module of the graph is found in the
snapshot first).

A hard link shares its file with the build, which could still write into
it. So `keys` records each file's status (inode, size, modification and
change times) before hashing it, and fails if it changed while hashing;
`store`, after the checks, stores a module's new result only if no file of
its graph changed since then: a write to a file changes its change time
(the kernel sets it; it cannot be set back), so an unchanged status means
an unchanged content throughout. The change time also changes with the
file's link count (another worktree's build linking the same cached
artifact, another audit's snapshot): a file whose change time alone
changed is hashed again, and counts as unchanged if its hash is the same.
(A cached result itself needs no such check: it is the result for the
content hashed, which is what a check would have seen at that moment.)

Key. For each module, the SHA-256 of: this format's version; the allowed
axioms and the Lean version that the tool reports; the SHA-256 of each given
file (the tool's binary and sources, the scripts that run it, the toolchain
file); and, for the module and each of its transitive imports (toolchain and
dependency-package modules included), its name, its imports, and the SHA-256
of each of the five files above in the snapshot, or their absence. Module
names are lists of components (`Name.toString` is not injective). No
timestamps, sizes or paths stand in for contents.

Subcommands:
  snapshot DEPS SNAP          copy the files of the modules of DEPS (the
                              output of `audit --deps`) into SNAP
  keys DEPS SNAP JOBS FILE... print the keys, as JSON, from DEPS (the output
                              of `audit --deps` on SNAP); a module whose
                              import graph has a module that cannot be read
                              or lies outside SNAP gets no key. The JSON
                              also has each module's graph files, with
                              their status and hash, for `store`
  lookup CACHE KEYS OUT SNAPTODO MIRRORTODO
                              copy every cached result whose key matches
                              into OUT (as MODULE.out and MODULE.rc, as the
                              audit writes them); write the other modules,
                              NUL-terminated, to SNAPTODO (they have a key:
                              check them on the snapshot) or MIRRORTODO
                              (they have none: check them as without the
                              cache, and do not store them)
  store CACHE KEYS OUT MODULE...
                              store the results in OUT of the modules,
                              which were checked on the snapshot, that ran
                              to completion and whose graph files did not
                              change
  prune CACHE MODULE...       delete the entries of every other module
The cache holds one file per module, replaced atomically (a temporary file
in the same directory, then os.replace), so concurrent runs at worst redo
work: an entry is used only if its recorded module and key match. Outputs
are stored byte for byte (as Latin-1 text in the JSON).
"""
import errno, fcntl, hashlib, json, os, re, shutil, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote

VERSION = "audit-cache-v2"
# The files `importModules` (Lean/Environment.lean: readModuleDataPartsOfMod,
# readIRPartsOfMod) may read for a module, named after its `.olean`.
EXTS = (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")
SUMMARY = re.compile(rb"^audit: checked ([0-9]+) constants in 1 modules, ([0-9]+) problems$")
FICLONE = 0x40049409  # linux/fs.h


def status(path):
    """What every write to the file changes (`None` if it is absent)."""
    try:
        st = os.stat(path)
    except FileNotFoundError:
        return None
    return [st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns]


def stable_hash(path):
    """The file's status and hash, read while its status stayed the same."""
    before = status(path)
    digest = sha256(path)
    if status(path) != before or (before is None) != (digest == "absent"):
        raise SystemExit(f"audit-cache: {path} changed while it was hashed")
    return before, digest


def sha256(path):
    h = hashlib.sha256()
    try:
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
    except FileNotFoundError:
        return "absent"
    return h.hexdigest()


def stem(olean):
    if not olean.endswith(".olean"):
        raise ValueError(f"not an .olean file: {olean}")
    return olean[: -len(".olean")]


def rel_path(name):
    """The module's path under a search-path directory, as `modToFilePath`
    makes it, from its name components."""
    if not name or any(c in ("", ".", "..") or "/" in c or "\0" in c for c in name):
        raise ValueError(f"unusable module name {name!r}")
    return os.path.join(*name)


def load_deps(path):
    with open(path) as h:
        deps = json.load(h)
    graph = {tuple(e["name"]): e for e in deps["modules"]}
    roots = [(arg, tuple(name)) for arg, name in deps["roots"]]
    return deps, graph, roots


def in_snapshot(e, m, snap):
    """Whether the module's `.olean` is the snapshot's file for it."""
    try:
        return e["olean"] == os.path.join(snap, rel_path(m)) + ".olean"
    except ValueError:
        return False


def closure_of(graph, name, snap=None):
    """The module and its transitive imports, sorted; None if one of them
    could not be read (or, with `snap`, was not found in the snapshot)."""
    seen, stack = set(), [name]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        e = graph.get(m)
        if e is None or "error" in e or not str(e.get("olean", "")).endswith(".olean"):
            return None
        if snap is not None and not in_snapshot(e, m, snap):
            return None
        stack.extend(tuple(i) for i in e["imports"])
    return sorted(seen)


def clone(src, dst):
    with open(src, "rb") as s, open(dst, "xb") as d:
        try:
            fcntl.ioctl(d.fileno(), FICLONE, s.fileno())
            return
        except OSError as e:
            if e.errno not in (errno.EOPNOTSUPP, errno.ENOTTY, errno.EXDEV, errno.EINVAL,
                               errno.ENOSYS, errno.EPERM):
                raise
        shutil.copyfileobj(s, d, 1 << 20)


def link(src, dst):
    try:
        os.link(src, dst)
    except OSError as e:
        if e.errno not in (errno.EXDEV, errno.EPERM, errno.EMLINK, errno.ENOTSUP):
            raise
        clone(src, dst)


def snapshot(deps_file, snap):
    _, graph, roots = load_deps(deps_file)
    needed = set()
    for _, name in roots:
        c = closure_of(graph, name)
        if c:
            needed.update(c)
    for m in sorted(needed):
        try:
            rel = rel_path(m)
        except ValueError:
            continue  # the modules importing it get no key
        src_stem = stem(graph[m]["olean"])
        dst_stem = os.path.join(snap, rel)
        os.makedirs(os.path.dirname(dst_stem), exist_ok=True)
        for ext in EXTS:
            try:
                link(src_stem + ext, dst_stem + ext)
            except FileNotFoundError:
                # A missing part is absent from the snapshot too (and the
                # key records it); a dangling link or a vanished .olean is
                # an error.
                if ext == ".olean" or os.path.lexists(src_stem + ext):
                    raise


def keys(deps_file, snap, jobs, files):
    deps, graph, roots = load_deps(deps_file)
    snap = os.path.abspath(snap)
    file_hashes = [(f, sha256(f)) for f in files]
    if any(h == "absent" for _, h in file_hashes):
        raise SystemExit(f"audit-cache: missing input file among {files}")
    base = [VERSION, deps["allowedAxioms"], deps["lean"], file_hashes]
    closures = {arg: closure_of(graph, name, snap) for arg, name in roots}
    needed = sorted({m for c in closures.values() if c for m in c})
    paths = [stem(graph[m]["olean"]) + ext for m in needed for ext in EXTS]
    with ThreadPoolExecutor(jobs) as ex:
        hashed = dict(zip(paths, ex.map(stable_hash, paths)))
    out, graph_files = {}, {}
    for arg, name in roots:
        closure = closures[arg]
        if closure is None:
            out[arg] = None
            continue
        files = [stem(graph[m]["olean"]) + ext for m in closure for ext in EXTS]
        material = base + [arg, list(name), [
            (list(m), graph[m]["imports"], [hashed[stem(graph[m]["olean"]) + ext][1] for ext in EXTS])
            for m in closure]]
        out[arg] = hashlib.sha256(json.dumps(material).encode()).hexdigest()
        graph_files[arg] = files
    json.dump({"keys": out, "graphs": graph_files,
               "files": {p: [st, d] for p, (st, d) in hashed.items()}}, sys.stdout)


def entry_path(cache, m):
    return os.path.join(cache, quote(m, safe="") + ".json")


def read_entry(cache, m, k):
    try:
        with open(entry_path(cache, m)) as h:
            e = json.load(h)
        if (isinstance(e, dict) and e.get("module") == m and e.get("key") == k
                and isinstance(e.get("out"), str) and e.get("rc") in (0, 1)):
            out = e["out"].encode("latin-1")
            if cacheable(out, e["rc"]):
                return out, e["rc"]
    except (OSError, ValueError, UnicodeError):
        pass
    return None


def lookup(cache, keys_file, out_dir, snap_todo, mirror_todo):
    with open(keys_file) as h:
        ks = json.load(h)["keys"]
    with open(snap_todo, "w") as s, open(mirror_todo, "w") as r:
        for m, k in ks.items():
            hit = read_entry(cache, m, k) if k is not None else None
            if hit is None:
                (s if k is not None else r).write(m + "\0")
                continue
            with open(os.path.join(out_dir, m + ".out"), "wb") as h:
                h.write(hit[0])
            with open(os.path.join(out_dir, m + ".rc"), "w") as h:
                h.write(f"{hit[1]}\n")


def cacheable(out, rc):
    """A completed run: exactly one summary line, as the tool prints it, and
    an exit status that agrees with its problem count (a crash or a kill is
    never cached)."""
    lines = [l for l in out.splitlines() if l.startswith(b"audit: checked ")]
    s = SUMMARY.match(lines[0]) if len(lines) == 1 else None
    return s is not None and rc == (0 if s.group(2) == b"0" else 1)


def unchanged(path, recorded):
    st, digest = recorded
    now = status(path)
    if now == st:
        return True
    # The change time alone (a new link to the file): compare the content.
    return (now is not None and st is not None and now[:4] == st[:4]
            and sha256(path) == digest and status(path) == now)


def store(cache, keys_file, out_dir, modules):
    with open(keys_file) as h:
        data = json.load(h)
    ks, graphs, files = data["keys"], data["graphs"], data["files"]
    os.makedirs(cache, exist_ok=True)
    verdict = {}
    for m in modules:
        k = ks.get(m)
        if k is None:
            continue
        ok = True
        for p in graphs[m]:
            if p not in verdict:
                verdict[p] = unchanged(p, files[p])
            ok = ok and verdict[p]
        if not ok:
            print(f"audit-cache: not storing {m}: its graph changed during the check", file=sys.stderr)
            continue
        try:
            with open(os.path.join(out_dir, m + ".out"), "rb") as h:
                out = h.read()
            with open(os.path.join(out_dir, m + ".rc")) as h:
                rc = int(h.read().strip())
        except (OSError, ValueError):
            continue
        if not cacheable(out, rc):
            continue
        fd, tmp = tempfile.mkstemp(dir=cache, prefix=".tmp-")
        try:
            with os.fdopen(fd, "w") as h:
                json.dump({"module": m, "key": k, "rc": rc, "out": out.decode("latin-1")}, h)
                h.flush()
                os.fsync(h.fileno())
            os.replace(tmp, entry_path(cache, m))
        except BaseException:
            os.unlink(tmp)
            raise


def prune(cache, modules):
    keep = {os.path.basename(entry_path(cache, m)) for m in modules}
    try:
        names = os.listdir(cache)
    except FileNotFoundError:
        return
    for f in names:
        # A concurrent run's temporary file is about to be renamed.
        if f not in keep and not f.startswith(".tmp-"):
            try:
                os.unlink(os.path.join(cache, f))
            except FileNotFoundError:
                pass


def main(argv):
    cmd, args = argv[1], argv[2:]
    if cmd == "snapshot":
        snapshot(*args)
    elif cmd == "keys":
        keys(args[0], args[1], int(args[2]), args[3:])
    elif cmd == "lookup":
        lookup(*args)
    elif cmd == "store":
        store(args[0], args[1], args[2], args[3:])
    elif cmd == "prune":
        prune(args[0], args[1:])
    else:
        raise SystemExit(f"audit-cache: unknown command {cmd}")


main(sys.argv)
