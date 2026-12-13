"""Rebuild the portable replay artifacts in a fresh temporary directory."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def prepare(host, extension, dest):
    for source in sorted((ROOT / "hosts" / host).glob("*." + extension)):
        shutil.copyfile(source, dest / source.name)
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
    subprocess.run(["agda", "--safe", "--without-K", "--no-libraries", "-W", "error",
                    "-i", ".", "Examples.agda"], cwd=dest, check=True)


def rocq(dest):
    prepare("rocq", "v", dest)
    subprocess.run(["rocq", "--version"], cwd=dest, check=True)
    for mod in ("Calculus", "Semantics", "Packet", "Replay", "WireImage", "WireKL", "WireSplit", "Examples"):
        print(f"Checking {mod}.v", flush=True)
        subprocess.run(["rocq", "compile", "-q", mod + ".v"],
                       cwd=dest, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", choices=["agda", "rocq"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        {"agda": agda, "rocq": rocq}[args.host](Path(tmp))
