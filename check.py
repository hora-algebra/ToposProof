#!/usr/bin/env python3
"""Compile a fresh copy of every module and audit its imported declarations."""
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent
CFG = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "check.py", "Audit.lean", "GR.lean"]


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def dependency_paths(packages):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    paths = []
    for p in manifest["packages"]:
        directory = packages / p["name"]
        rev = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
        if rev != p["rev"]:
            raise SystemExit(f"Incorrect dependency {p['name']} at {rev}, expected {p['rev']}")
        paths.append(str(directory / ".lake/build/lib/lean"))
    return paths


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packages", default=ROOT / ".lake/packages", type=Path)
    ap.add_argument("--refresh", action="store_true", help="regenerate the GR import list")
    ap.add_argument("--jobs", type=int, default=3)
    args = ap.parse_args()
    files = sorted((ROOT / "GR").glob("*.lean"))
    if not files or set(files) != set((ROOT / "GR").rglob("*.lean")):
        raise SystemExit("Expected one flat GR source directory")
    expected = "".join(f"import GR.{p.stem}\n" for p in files)
    if args.refresh:
        (ROOT / "GR.lean").write_text(expected)
    if (ROOT / "GR.lean").read_text() != expected:
        raise SystemExit("GR.lean is out of date; inspect files and run with --refresh")
    deps = dependency_paths(args.packages.resolve())
    inp = [Path(p) for p in CFG] + [p.relative_to(ROOT) for p in files]
    fingerprints = {p: sha(ROOT / p) for p in inp}
    with tempfile.TemporaryDirectory(prefix="synthetic-gr-") as temp:
        wd = Path(temp)
        (wd / "GR").mkdir()
        for p in inp:
            shutil.copy2(ROOT / p, wd / p)
            assert sha(wd / p) == fingerprints[p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(wd), *deps]))
        def run(*args):
            proc = subprocess.run(["lean", *args], cwd=wd, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, env=env)
            if proc.returncode:
                raise RuntimeError(f"{' '.join(args)}\n{proc.stdout}")
            return proc.stdout.strip()
        version = run("--version")
        toolchain = (wd / "lean-toolchain").read_text().strip().split(":v")[-1]
        if f"version {toolchain}," not in version:
            raise SystemExit(f"Expected Lean {toolchain} but got {version}")
        graph = TopologicalSorter()
        for p in files:
            src = (wd / "GR" / p.name).read_text()
            graph.add(p.stem, *re.findall(r"^import GR\.(\w+)", src, re.M))
        graph.prepare()
        def build(name):
            return run("-j2", "-DwarningAsError=true", "-o", f"GR/{name}.olean", f"GR/{name}.lean")
        jobs = {}
        with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while graph.is_active():
                for mod in graph.get_ready():
                    jobs[pool.submit(build, mod)] = mod
                for job in futures.wait(jobs, return_when=futures.FIRST_COMPLETED).done:
                    name = jobs.pop(job)
                    out = job.result()
                    print(name, out, flush=True)
                    graph.done(name)
        run("-DwarningAsError=true", "-o", "GR.olean", "GR.lean")
        audit = run("-DwarningAsError=true", "Audit.lean")
        if f"GR AUDIT PASS modules={len(files)+1} " not in audit:
            raise SystemExit(audit)
        if any(sha(ROOT / p) != old for p, old in fingerprints.items()) or sorted((ROOT / "GR").glob("*.lean")) != files:
            raise SystemExit("Sources changed during verification. Run again.")
        record = [version, f"Recompiled all {len(files)} GR files and umbrella in an empty directory.",
                  audit, "", "SHA-256"] + [f"{fingerprints[p]}  {p}" for p in inp]
        (ROOT / "verification.txt").write_text("\n".join(record)+"\n")
        print(audit, flush=True)


if __name__ == "__main__":
    main()
