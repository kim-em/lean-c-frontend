"""The per-module result cache of scripts/audit.sh (issue #426).

A module's audit result (the output and exit status of `audit MODULE`) is a
function of the module data that `importModules` loads for it, and of the
audit tool. The module data is the module's own files and those of every
module it imports, transitively: the constants it checks use constants of
those modules, whose axioms `collectAxioms` follows, and the attributes it
reads are their environment extension entries. For each module and each of
its transitive imports (toolchain modules included), the key covers the
SHA-256 of every file `importModules` may read for it: `.olean`,
`.olean.server`, `.olean.private`, `.ir.sig` and `.ir`, or their absence.
It also covers the import graph itself (each module's imports; not the
paths, which name a fresh temporary mirror on every run), the allowed axioms and the Lean version the tool reports, and the
SHA-256 of the given files: the tool's sources and binary, the scripts that
run it and the toolchain file. No timestamps, sizes or paths stand in for
contents.

Subcommands (paths are files or directories; MODULE lists are arguments):
  keys DEPS_JSON JOBS FILE...   print the keys, as JSON, from the output of
                                `audit --deps MODULE...`; a module whose
                                import graph has an unreadable module gets
                                no key (it is always checked)
  lookup CACHE KEYS OUT         copy every cached result whose key matches
                                into OUT (as MODULE.out and MODULE.rc, as
                                the audit writes them), and print the other
                                modules, NUL-terminated
  store CACHE BEFORE AFTER OUT  store the results in OUT of the modules in
                                AFTER whose key is the same in BEFORE (the
                                inputs did not change while they were
                                checked), and that ran to completion
  prune CACHE MODULE...         delete the entries of every other module
The cache holds one file per module, replaced atomically (a temporary file
in the same directory, then os.replace), so concurrent runs at worst redo
work: an entry is used only if its recorded module and key match.
"""
import hashlib, json, os, re, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote

VERSION = "audit-cache-v1"
# The files `importModules` (Lean/Environment.lean: readModuleDataPartsOfMod,
# readIRPartsOfMod) may read for a module, next to its `.olean`.
EXTS = (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")
SUMMARY = re.compile(r"^audit: checked ([0-9]+) constants in 1 modules, ([0-9]+) problems$")


def sha256(path):
    try:
        with open(path, "rb") as h:
            return hashlib.file_digest(h, "sha256").hexdigest()
    except FileNotFoundError:
        return "absent"


def keys(deps_file, jobs, files):
    with open(deps_file) as h:
        deps = json.load(h)
    graph = deps["modules"]
    roots = [tuple(r) for r in deps["roots"]]
    base = [VERSION, deps["allowedAxioms"], deps["lean"],
            [(f, sha256(f)) for f in files]]
    if any(h == "absent" for _, h in base[3]):
        raise SystemExit(f"audit-cache: missing input file among {files}")
    closures = {}
    for root, name in roots:
        seen, stack, ok = set(), [name], True
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen.add(m)
            e = graph.get(m)
            if not isinstance(e, dict) or "error" in e or not e.get("olean", "").endswith(".olean"):
                ok = False
                break
            stack.extend(e["imports"])
        closures[root] = sorted(seen) if ok else None
    needed = sorted({m for c in closures.values() if c for m in c})
    paths = [graph[m]["olean"][: -len(".olean")] + ext for m in needed for ext in EXTS]
    with ThreadPoolExecutor(jobs) as ex:
        digests = dict(zip(paths, ex.map(sha256, paths)))
    out = {}
    for root, name in roots:
        closure = closures[root]
        if closure is None:
            out[root] = None
            continue
        material = base + [root, name, [
            (m, graph[m]["imports"],
             [digests[graph[m]["olean"][: -len(".olean")] + ext] for ext in EXTS])
            for m in closure]]
        out[root] = hashlib.sha256(json.dumps(material).encode()).hexdigest()
    json.dump(out, sys.stdout)


def entry_path(cache, m):
    return os.path.join(cache, quote(m, safe="") + ".json")


def lookup(cache, keys_file, out_dir):
    with open(keys_file) as h:
        ks = json.load(h)
    for m, k in ks.items():
        hit = False
        if k is not None:
            try:
                with open(entry_path(cache, m)) as h:
                    e = json.load(h)
                hit = (isinstance(e, dict) and e.get("module") == m and e.get("key") == k
                       and isinstance(e.get("out"), str) and e.get("rc") in (0, 1))
            except (OSError, ValueError):
                pass
        if hit:
            with open(os.path.join(out_dir, m + ".out"), "w") as h:
                h.write(e["out"])
            with open(os.path.join(out_dir, m + ".rc"), "w") as h:
                h.write(f"{e['rc']}\n")
        else:
            sys.stdout.write(m + "\0")


def cacheable(out, rc):
    """A completed run: exactly one summary line, as the tool prints it, and
    an exit status that agrees with its problem count (a crash or a kill is
    never cached)."""
    lines = [l for l in out.splitlines() if l.startswith("audit: checked ")]
    s = SUMMARY.match(lines[0]) if len(lines) == 1 else None
    return s is not None and rc == (0 if s.group(2) == "0" else 1)


def store(cache, before_file, after_file, out_dir):
    with open(before_file) as h:
        before = json.load(h)
    with open(after_file) as h:
        after = json.load(h)
    os.makedirs(cache, exist_ok=True)
    n = 0
    for m, k in after.items():
        if k is None or before.get(m) != k:
            continue
        try:
            with open(os.path.join(out_dir, m + ".out")) as h:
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
                json.dump({"module": m, "key": k, "rc": rc, "out": out}, h)
                h.flush()
                os.fsync(h.fileno())
            os.replace(tmp, entry_path(cache, m))
            n += 1
        except BaseException:
            os.unlink(tmp)
            raise
    print(n)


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
    if cmd == "keys":
        keys(args[0], int(args[1]), args[2:])
    elif cmd == "lookup":
        lookup(*args)
    elif cmd == "store":
        store(*args)
    elif cmd == "prune":
        prune(args[0], args[1:])
    else:
        raise SystemExit(f"audit-cache: unknown command {cmd}")


main(sys.argv)
