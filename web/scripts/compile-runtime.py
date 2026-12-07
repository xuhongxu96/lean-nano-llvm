#!/usr/bin/env python3
"""Recompile Lean's runtime and libraries as plain WASM objects for the browser runtime.

The upstream build compiles them position-independent for its dynamically linked command-line
tool. The browser runtime is one static module (see build-server.sh), where position-independent
code only adds indirections, so this recompiles the C++ runtime (libleanrt, libleancpp) with
CMake's own flags and the C that stage1 generated for Init, Std and Lean, and archives them.

Like make, it skips objects that are up to date: their compile command is unchanged, and no file
they were compiled from, headers included (from the compiler's -MD dependency files), is newer.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shlex
import subprocess

CXX_ARCHIVES = {
    "libleanrt.a": "runtime/CMakeFiles/leanrt.dir",
    "libleancpp.a": "CMakeFiles/leancpp.dir",
}
LEAN_LIBRARIES = ("Init", "Std", "Lean")
CXX_DROPPED = {"-flto", "-fPIC"}
CXX_OPT = "-O3"
# Browsers run Lean's threads in workers with small, fixed stacks (Chromium: about 500 KB).
# Tail calls let closure applications and boxing wrappers reuse their caller's frame, which
# keeps deep tactic recursion, such as `grind`'s, within that stack.
TAIL_CALLS = "-mtail-call"
LEAN_CFLAGS = ["-O2", TAIL_CALLS, "-DNDEBUG", "-pthread", "-fwasm-exceptions", "-DLEAN_EXPORTING"]
# The browser cannot start processes. web/host/web-host.c defines these functions: it runs the
# SAT solver `bv_decide` asks for in-process and passes everything else to Lean's own versions,
# which keep their code under these names.
PROCESS_RENAMES = [f"-D{name}=lean_web_upstream_{name[len('lean_io_'):]}" for name in (
    "lean_io_process_spawn", "lean_io_process_child_wait", "lean_io_process_child_try_wait",
    "lean_io_process_child_kill")]


def compile_flags(flags):
    """Drop Emscripten `-s KEY=VALUE` settings: they only apply to links, and compiles warn."""
    kept = []
    for flag in flags:
        if kept and kept[-1] == "-s":
            kept.pop()  # the value of `-s KEY=VALUE`
        elif not re.fullmatch(r"-s[A-Z_]+=.*", flag):
            kept.append(flag)
    return kept


def cxx_jobs(source, stage, out):
    emsdk = Path(os.environ["EMSDK"])
    for archive, target in CXX_ARCHIVES.items():
        target = stage / target
        link = (target / "link.txt").read_text().split("\n")[0].split()
        for obj in (word for word in link if word.endswith(".o")):
            # Archives collect objects of other targets, so read each object's own target flags.
            path = (target.parents[1] / obj).resolve()
            owner = next(parent for parent in path.parents if parent.name.endswith(".dir"))
            cwd = owner.parents[1]
            flags = (owner / "flags.make").read_text()
            setting = lambda key: (re.search(rf"^{key} = (.*)$", flags, re.M) or [None, ""])[1]
            cxxflags = [CXX_OPT if re.fullmatch(r"-O[0-3s]", flag) else flag
                        for flag in compile_flags(shlex.split(setting("CXX_FLAGS"))) if flag not in CXX_DROPPED]
            relative = path.relative_to(owner).as_posix()[:-len(".o")]
            src = source / "src" / cwd.relative_to(stage) / relative
            dest = out / f"{archive[:-2]}-{owner.name[:-4]}-{relative.replace('/', '_')}.o"
            renames = PROCESS_RENAMES if src.name == "process.cpp" else []
            command = [str(emsdk / "upstream/emscripten/em++"), *shlex.split(setting("CXX_DEFINES")), *renames,
                       *shlex.split(setting("CXX_INCLUDES")), *cxxflags, TAIL_CALLS, "-c", str(src), "-o", str(dest)]
            yield archive, command, cwd, dest


def lean_jobs(stage, out):
    emsdk = Path(os.environ["EMSDK"])
    temp = stage / "lib/temp"
    for library in LEAN_LIBRARIES:
        sources = [temp / f"{library}.c", *sorted((temp / library).rglob("*.c"))]
        for index, src in enumerate(sources):
            dest = out / f"{library}-{index}.o"
            command = [str(emsdk / "upstream/emscripten/emcc"), "-c", str(src), "-o", str(dest),
                       f"-I{stage / 'include'}", *LEAN_CFLAGS]
            yield f"lib{library}.a", command, stage, dest


def up_to_date(command, cwd, dest):
    """Whether dest was compiled by this command from files none of which changed since."""
    record, deps = Path(f"{dest}.cmd"), Path(f"{dest}.d")
    if not (dest.is_file() and record.is_file() and deps.is_file()):
        return False
    if record.read_text() != shlex.join(command):
        return False
    built = dest.stat().st_mtime
    # make syntax: "target: dep dep \\\n dep ..."
    _, _, listed = deps.read_text().replace("\\\n", " ").partition(": ")
    for dep in listed.split():
        try:
            if (Path(cwd) / dep).stat().st_mtime > built:
                return False
        except FileNotFoundError:
            return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="patched Lean source tree")
    parser.add_argument("stage", type=Path, help="the upstream build's stage1 directory")
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    args = parser.parse_args()
    objects = args.output / "objects"
    objects.mkdir(parents=True, exist_ok=True)
    jobs = [*cxx_jobs(args.source.resolve(), args.stage.resolve(), objects), *lean_jobs(args.stage.resolve(), objects)]
    # Write a dependency file beside each object, for up_to_date.
    jobs = [(archive, [*command, "-MD", "-MF", f"{dest}.d"], cwd, dest) for archive, command, cwd, dest in jobs]

    archives = {}
    for archive, _, _, dest in jobs:
        archives.setdefault(archive, []).append(str(dest))
    stale = [job for job in jobs if not up_to_date(job[1], job[2], job[3])]
    print(f"{len(jobs) - len(stale)} of {len(jobs)} objects are up to date; compiling {len(stale)}.", flush=True)

    def run(job):
        archive, command, cwd, dest = job
        Path(f"{dest}.cmd").unlink(missing_ok=True)
        subprocess.run(command, cwd=cwd, check=True)
        Path(f"{dest}.cmd").write_text(shlex.join(command))
        return archive, command

    changed = set()
    with ThreadPoolExecutor(args.jobs) as pool:
        for done, (archive, command) in enumerate(pool.map(run, stale), 1):
            changed.add(archive)
            print(f"[{done}/{len(stale)}] {Path(command[command.index('-c') + 1]).name}", flush=True)
    emar = Path(os.environ["EMSDK"]) / "upstream/emscripten/emar"
    for archive, members in archives.items():
        path, listing = args.output / archive, args.output / f"{archive}.members"
        if archive not in changed and path.is_file() and listing.is_file() and listing.read_text() == "\n".join(members):
            continue
        path.unlink(missing_ok=True)
        subprocess.run([str(emar), "rcs", str(path), *members], check=True)
        listing.write_text("\n".join(members))
    print("Runtime archives: " + ", ".join(
        f"{archive} ({len(members)} objects{', rebuilt' if archive in changed else ''})"
        for archive, members in sorted(archives.items())), flush=True)


if __name__ == "__main__":
    main()
