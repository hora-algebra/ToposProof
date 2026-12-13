"""Rebuild the portable replay artifacts in a fresh temporary directory."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from hosts import exercise


def prepare(host, extension, dest):
    base = ROOT / "hosts" / host
    for source in sorted(base.rglob("*." + extension)):
        target = dest / source.relative_to(base)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
    for name in ("Image", "KL", "Split"):
        mod = "Wire" + name
        wire = ROOT / "certificates" / (name.lower() + ".tpw")
        generated = subprocess.check_output([sys.executable, "-I", "-S", "-B",
                                             str(ROOT / "portable.py"), host, str(wire), mod],
                                            cwd=dest)
        if generated != (dest / (mod + "." + extension)).read_bytes():
            raise SystemExit(f"regeneration mismatch for {host}/{mod}")
        print(f"{host} {wire.name} {wire.stat().st_size} octets, witness matches", flush=True)


def agda(dest):
    prepare("agda", "agda", dest)
    subprocess.run(["agda", "--version"], cwd=dest, check=True)
    cmd = ["agda", "--safe", "--without-K", "--no-libraries", "-W", "error", "-i", "."]
    subprocess.run([*cmd, "Examples.agda"], cwd=dest, check=True)
    exercise.agda(dest, cmd)


def rocq(dest):
    prepare("rocq", "v", dest)
    subprocess.run(["rocq", "--version"], cwd=dest, check=True)
    for mod in ("Calculus", "Semantics", "Packet", "Replay", "WireImage", "WireKL", "WireSplit",
                "Examples", "ToposCategory", "ToposArrows", "ToposLogic", "ToposExistence",
                "ToposSyntax", "ToposEvaluation", "ToposSoundness", "ToposReplay", "ToposLocal"):
        print(f"Checking {mod}.v", flush=True)
        subprocess.run(["rocq", "compile", "-q", mod + ".v"], cwd=dest, check=True)
    exercise.rocq(dest)
    rocq_audit(dest, ["Examples", "CheckAll"])


def rocq_audit(dest, modules):
    checker = ["rocqchk"] if shutil.which("rocqchk") else ["rocq", "check"]
    result = subprocess.run([*checker, "-silent", "-o", *modules], cwd=dest, check=True,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    for subject in ("Axioms", "Constants/Inductives relying on type-in-type",
                    "Constants/Inductives relying on unsafe (co)fixpoints",
                    "Inductives whose positivity is assumed"):
        if f"* {subject}: <none>" not in result.stdout.splitlines():
            raise ValueError(f"failed Rocq audit for {subject}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", choices=["agda", "rocq"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        {"agda": agda, "rocq": rocq}[args.host](Path(tmp))
