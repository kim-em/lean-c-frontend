"""Make the .olean files of a Lake build importable when the Lake artifact
cache (LAKE_ARTIFACT_CACHE) is on.

With the cache on, Lake may leave a module's outputs only in the cache: the
build directory has the module's .trace, whose "outputs" name the cached
files, but no .olean. Lean's import search (LEAN_PATH) takes the first
search directory that has the module's top-level name and expects the file
there, so a directory holding only the missing files would never be
searched. This script therefore mirrors each library directory LIBDIR as a
tree of symbolic links under DEST: every .olean file the build directory
has, and every one it lacks from the cache. It prints the mirrors, one per
line, to replace the library directories in LEAN_PATH.
Arguments: DEST CACHE_DIR LIBDIR... (CACHE_DIR may be empty: no cache).
"""
import json, os, sys

dest, cache, libdirs = sys.argv[1], sys.argv[2], sys.argv[3:]
artifacts = os.path.join(os.path.abspath(cache), "artifacts") if cache else ""
for n, lib in enumerate(libdirs):
    out_root = os.path.join(dest, str(n))
    os.makedirs(out_root, exist_ok=True)
    print(out_root)
    for root, _, files in os.walk(lib):
        for f in files:
            if ".olean" in f:
                target = os.path.join(out_root, os.path.relpath(os.path.join(root, f), lib))
                os.makedirs(os.path.dirname(target), exist_ok=True)
                if not os.path.lexists(target):
                    os.symlink(os.path.realpath(os.path.join(root, f)), target)
                continue
            if not f.endswith(".trace"):
                continue
            stem = os.path.join(root, f[: -len(".trace")])
            try:
                with open(os.path.join(root, f)) as h:
                    outs = json.load(h).get("outputs", {})
            except (OSError, ValueError):
                continue
            names = outs.get("o", []) if isinstance(outs, dict) else []
            for name in names if isinstance(names, list) else []:
                # "6e86c41d685ac038.olean" -> extension ".olean"; also
                # ".olean.server" and ".olean.private".
                ext = name[name.index("."):] if "." in name else ""
                if not ext.startswith(".olean") or os.path.exists(stem + ext):
                    continue
                src = os.path.join(artifacts, name)
                if not artifacts or not os.path.exists(src):
                    continue
                target = os.path.join(out_root, os.path.relpath(stem, lib) + ext)
                os.makedirs(os.path.dirname(target), exist_ok=True)
                if not os.path.exists(target):
                    os.symlink(src, target)
