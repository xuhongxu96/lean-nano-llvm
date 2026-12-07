#!/usr/bin/env python3
"""Package exact-build Lean artifacts for the browser, which loads them into WASM memory."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
from tempfile import TemporaryDirectory


PACK_SIZE = 16 * 1024 * 1024


def library_files(core, project):
    for base, modules in ((core, ("Init", "Lean", "Std")), (project, ("LeanNanoLlvm",))):
        for module in modules:
            for path in [*base.glob(module + ".*"), *(base / module).rglob("*")]:
                if path.name.endswith((".olean", ".olean.server", ".olean.private", ".ir")) and path.is_file():
                    yield path.relative_to(base).as_posix(), path


OLEAN_PARTS = (".olean", ".olean.server", ".olean.private")
BASE_ADDRESS = struct.Struct("<I")  # `olean_header.base_addr` on wasm32, after 80 header bytes
GROUP_ALIGNMENT = 16


def file_groups(files):
    """Group each module's .olean parts, laid out at their saved base-address offsets.

    Lean reads a module's parts into one allocation that preserves these offsets, since
    pointers can cross parts. The worker places packs in WASM memory as they are, so Lean
    reads each module in place. `.ir` files have a single part.
    """
    modules = {}
    for name, path in files:
        stem = next((name[:-len(part)] for part in OLEAN_PARTS if name.endswith(part)), name)
        modules.setdefault(stem, []).append((name, path))
    for stem in sorted(modules):
        parts = []
        for name, path in modules[stem]:
            with path.open("rb") as stream:
                header = stream.read(84)
            parts.append((BASE_ADDRESS.unpack_from(header, 80)[0], name, path))
        parts.sort()
        first = parts[0][0]
        yield [(base - first, name, path) for base, name, path in parts]


def plan_packs(files):
    """Lay out the module groups in packs of about PACK_SIZE bytes, keeping each group whole."""
    packs = []
    pack = None
    position = 0
    for group in file_groups(files):
        last_offset, _, last_path = group[-1]
        group_size = last_offset + last_path.stat().st_size
        position += -position % GROUP_ALIGNMENT
        if pack is None or (position + group_size > PACK_SIZE and position > 0):
            # The worker inflates these packs. A .gz URL can trigger HTTP gzip decoding.
            pack = {"file": f"library-{len(packs):03}.bin", "size": 0, "files": [], "paths": []}
            packs.append(pack)
            position = 0
        for offset, name, path in group:
            size = path.stat().st_size
            pack["files"].append([name, position + offset, size])
            pack["paths"].append(path)
            pack["size"] = position + offset + size
        position = pack["size"]
    return packs


def write_pack(destination, pack):
    """Write one pack: its files at their offsets, zeros between, gzipped."""
    with gzip.GzipFile(destination / pack["file"], "wb", compresslevel=5, mtime=0) as out:
        written = 0
        for (_, offset, size), path in zip(pack["files"], pack["paths"]):
            out.write(bytes(offset - written))
            with path.open("rb") as src:
                shutil.copyfileobj(src, out)
            written = offset + size


def pack_library(destination, files):
    """Write gzip packs of raw file data and return their manifest entries.

    zlib releases Python's lock while it compresses, so the packs compress in parallel threads.
    """
    packs = plan_packs(files)
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda pack: write_pack(destination, pack), packs))
    for pack in packs:
        del pack["paths"]
        # The download size lets the page show progress in bytes.
        pack["compressed"] = (destination / pack["file"]).stat().st_size
    return packs


def hash_file(stream):
    digest = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        digest.update(chunk)
    return digest.digest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core_library", type=Path, help="lib/lean of the WASM Lean build")
    parser.add_argument("project_library", type=Path, help="this project's .lake/build/lib/lean")
    parser.add_argument("runtime", type=Path, help="lean.js and lean.wasm from build-server.sh")
    parser.add_argument("output", type=Path)
    parser.add_argument("lean_commit")
    args = parser.parse_args()
    core = args.core_library
    for required in (core / "Init.olean", args.project_library / "LeanNanoLlvm/Refinement/WebSyntax.olean",
                     args.runtime / "lean.js", args.runtime / "lean.wasm"):
        if not required.is_file():
            parser.error(f"Missing build artifact: {required}")

    args.output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".staging-", dir=args.output) as staging:
        staging = Path(staging)
        release = staging / "release"
        release.mkdir()
        for name in ("lean.js", "lean.wasm"):
            shutil.copyfile(args.runtime / name, release / name)
        packs = pack_library(release, library_files(core, args.project_library))
        content = hashlib.sha256()
        for path in sorted(release.iterdir()):
            with path.open("rb") as stream:
                content.update(path.name.encode("utf-8") + b"\0")
                content.update(hash_file(stream))
        version = content.hexdigest()[:24]
        # The runtime's size lets the page show how far its download is.
        # Read it before the rename below moves the release folder away.
        runtime_size = (release / "lean.wasm").stat().st_size
        published = args.output / version
        if not published.is_dir():
            release.rename(published)
        manifest = staging / "manifest.json"
        manifest.write_text(json.dumps({"version": version, "leanCommit": args.lean_commit, "format": 2,
                                        "runtimeSize": runtime_size, "packs": packs},
                                       separators=(",", ":")) + "\n")
        manifest.replace(args.output / "manifest.json")
    # Only the manifest's build is served. Older builds would only make the page's build copy
    # gigabytes; browsers that still cache one drop it once they see the new manifest.
    for old in args.output.iterdir():
        if old.is_dir() and old.name != version and re.fullmatch(r"[0-9a-f]{24}", old.name):
            shutil.rmtree(old)
    print(f"Packed Lean WASM {version} into {args.output} ({len(packs)} library packs)")


if __name__ == "__main__":
    main()
