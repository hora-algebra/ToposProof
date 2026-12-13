"""Recompile a ToposProof track and audit every project declaration it imports."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from check import ROOT, dependency_paths, sha

TRACKS = ("metatheory", "representation", "gravity", "comparison")
LOCAL = (*TRACKS, "GR")
IMPORT = re.compile(r"^import ([A-Za-z0-9_.]+)", re.M)


def sources(tracks):
    roots = {f"{t}.{p.stem}" for t in tracks for p in (ROOT / t).glob("*.lean")}
    if not roots:
        raise ValueError("no modules")
    graph = {}
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        imports = IMPORT.findall((ROOT / source(name)).read_text())
        graph[name] = [d for d in imports if d.split(".")[0] in LOCAL]
        todo.extend(graph[name])
    return sorted(roots), graph


def source(name):
    return Path(*name.split(".")).with_suffix(".lean")


def verify(tracks, work, jobs):
    roots, graph = sources(tracks)
    inputs = [source(m) for m in graph] + [Path(n) for n in
              ("lean-toolchain", "TrackAudit.lean", "lake-manifest.json", "verification.txt")]
    hashes = {p: sha(ROOT / p) for p in inputs}
    gr = (ROOT / "verification.txt").read_text().split("SHA-256\n")[1].splitlines()
    reference = {Path(p): h for h, p in (line.split() for line in gr)}
    for p in inputs:
        if p.parts[0] == "GR" or p.name in {"lake-manifest.json", "lean-toolchain"}:
            if hashes[p] != reference[p]:
                raise ValueError(f"changed GR input {p}")
        (work / p).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / p, work / p)
        if sha(work / p) != hashes[p]:
            raise ValueError(f"source changed during copy: {p}")
    paths = [] if tracks == ["metatheory"] else dependency_paths(ROOT / ".lake/packages")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]))

    def lean(*args):
        res = subprocess.run(["lean", "-j2", "-s65536", "-DwarningAsError=true", *args],
                             cwd=work, text=True, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        if res.returncode:
            raise RuntimeError(f"{args} (exit {res.returncode})\n{res.stdout}")
        return res.stdout.strip()

    version = lean("--version")
    pin = (work / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pin}," not in version:
        raise ValueError(version)
    print(version, flush=True)
    topo = TopologicalSorter(graph)
    topo.prepare()
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while topo.is_active():
            for name in topo.get_ready():
                p = source(name)
                pending[pool.submit(lean, "-o", p.with_suffix(".olean"), p)] = name
            for task in wait(pending, return_when=FIRST_COMPLETED).done:
                name = pending.pop(task)
                print(name, task.result(), flush=True)
                topo.done(name)

    # Lean's loaded module count must agree with the source dependency closure.
    imports = "".join(f"import {m}\n" for m in roots)
    audit = (work / "TrackAudit.lean").read_text()
    (work / "RunAudit.lean").write_text(imports + audit)
    out = lean("RunAudit.lean")
    if f"TOPOSPROOF AUDIT PASS modules={len(graph)} " not in out:
        raise RuntimeError(out)
    if (roots, graph) != sources(tracks) or any(sha(ROOT / p) != h for p, h in hashes.items()):
        raise RuntimeError("inputs changed during verification")
    print(out, flush=True)
    # Each negative fixture lives only in the temporary directory. Neither
    # declaration is used by any theorem, exercising whole-module coverage.
    for name, decl, message in (
        ("Extra", "axiom extraAssumption : False", "added axiom extraAssumption"),
        ("Unchecked", "unsafe def unaudited : Nat := 0", "unsafe declaration unaudited"),
    ):
        p = source(f"metatheory.{name}")
        (work / p).write_text(decl + "\n")
        lean("-o", p.with_suffix(".olean"), p)
        (work / "Reject.lean").write_text(f"import metatheory.{name}\n" + audit)
        try:
            lean("Reject.lean")
        except RuntimeError as error:
            if message not in str(error):
                raise
            print("REJECT", message, flush=True)
        else:
            raise RuntimeError("accepted " + decl)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tracks", nargs="+", choices=TRACKS)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="toposproof-") as dest:
        verify(args.tracks, Path(dest), args.jobs)


if __name__ == "__main__":
    main()
