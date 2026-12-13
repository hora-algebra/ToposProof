"""Recheck the representation examples against the pinned local mathlib build."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from metatheory.check import build
from representation.signature import generate

MODULES = ("Signature", "Linear", "Interpretation", "Internal", "Models", "ScalarLine",
           "LineFailure", "Parallel", "Shear", "ShearExistence", "ShearExact")


def dependencies():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    paths = []
    for package in manifest["packages"]:
        name = package["name"]
        source = ROOT / manifest["packagesDir"] / name
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
        if rev != package["rev"]:
            raise SystemExit(f"{name}: expected {package['rev']}, found {rev}")
        print(name, rev, flush=True)
        paths.append(source / ".lake/build/lib/lean")
    return paths


def check(tmp):
    paths = dependencies()
    if (ROOT / "representation/Signature.lean").read_text() != generate():
        raise SystemExit("signature differs from the ToposProof vector-space theory")
    build(tmp)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(str(p) for p in [tmp, *paths])}
    (tmp / "representation").mkdir()
    for mod in MODULES:
        source = Path("representation", mod + ".lean")
        print(source, flush=True)
        proc = subprocess.run(["lean", "-j2", "-s65536", "-DwarningAsError=true",
                               "-o", str(tmp / source.with_suffix(".olean")), str(source)],
                              cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", proc.stdout)
        if "sorryAx" in proc.stdout:
            raise SystemExit("admission in host proof")
        for name, axioms in rows:
            if not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(f"unexpected assumptions in {name}")
    print("PASS representation", len(MODULES), "modules", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
