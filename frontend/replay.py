"""Clean replay of named proofs through the CLI, standalone kernel and Lean."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from backend.check import replay_kernel
from metatheory.replay import run
from verify_lean import verify
import typed


def check(tmp):
    def invoke(script, *args):
        return subprocess.check_output(
            [sys.executable, "-I", "-S", "-B", ROOT / script, *args], cwd=tmp)

    for source in ("Disk", "Split", "Curvature"):
        name = "Source" + source
        path = ROOT / "examples/source" / (source + ".tp")
        print(invoke("tp.py", "check", path).decode(), end="", flush=True)
        core = tmp / (name + ".core")
        core.write_bytes(invoke("tp.py", "build", path))
        invoke("toposproof.py", "check", core)
        data = invoke("tp.py", "build", path, "--emit", "wire")
        lean = invoke("tp.py", "build", path, "--emit", "lean", "--namespace", name).decode()
        if lean != typed.Writer().render(data, name):
            raise ValueError("Lean output differs from the wire translation")
        audit = run(tmp, name, lean, save=True)
        if set(audit) != {name + ".valid", name + ".reduced"}:
            raise ValueError("missing source theorem")
        replay_kernel(tmp, name)
        print("PASS", name, len(data), sha256(data).hexdigest(), flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="toposproof-source-") as work:
        dest = Path(work)
        verify(["metatheory"], dest, 2)
        check(dest)
