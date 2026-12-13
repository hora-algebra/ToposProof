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
    for name in ("Image", "KL"):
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", choices=["agda"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        agda(Path(tmp))
