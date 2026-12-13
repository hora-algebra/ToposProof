"""Rebuild TPW/2, pin the independent expectations and replay through leanchecker."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from backend.check import replay_kernel
from metatheory.check_links import reject
from metatheory.replay import run
from verify_lean import verify

PACKETS = {
    "Local": "086f503e83c1c9e96da3727fed7abb645a2197a47f6a30eb4b60929a92e92e8b",
    "Disk": "5b2191f2e957a04eb718a60c923ded81e23ab93cc0813bb3ce558e8394d38e2a",
}


def check(tmp):
    def invoke(*args):
        return subprocess.check_output(
            [sys.executable, "-I", "-S", "-B", ROOT / "tp.py", *args], cwd=tmp)

    for example, digest in PACKETS.items():
        name = "Pinned" + example
        path = ROOT / "examples/source" / (example + ".tp")
        independent = ROOT / "examples/expected" / (example + ".tp")
        data = invoke("build", path, "--emit", "wire2")
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"changed packet {example}")
        cert = tmp / (name + ".tpw2")
        cert.write_bytes(data)
        args = ("verify", cert, "--expect", independent)
        print(invoke(*args).decode(), end="", flush=True)
        proof = invoke(*args, "--lean", "--namespace", name).decode()
        audit = run(tmp, name, proof, save=True)
        if set(audit) != {name + ".accepted", name + ".interpreted"}:
            raise ValueError("missing certificate theorem")
        replay_kernel(tmp, name)
        print("PASS", name, len(data), digest, flush=True)
        if example == "Local":
            reject(tmp, "WrongKey", proof, "Wide.Identity := [123,", "Wide.Identity := [124,",
                   "Varint.unpack bytes")
            reject(tmp, "WrongBytes", proof, "Bytes := [84,", "Bytes := [85,",
                   "Varint.unpack bytes")
            app = (ROOT / "examples/replay/Local.lean").read_text()
            audit = run(tmp, "LocalTest", app, save=True)
            if set(audit) != {"LocalExample.local_diagonal", "LocalExample.swapped"}:
                raise ValueError("missing local existence or substitution test")
            replay_kernel(tmp, "LocalTest")
            print("PASS local existence without a global witness and simultaneous swap", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="toposproof-wide-") as work:
        dest = Path(work)
        verify(["metatheory"], dest, 2)
        check(dest)
