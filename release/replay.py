"""Offline replay of the pinned source snapshot. See docs/release.md."""
from hashlib import sha256
import json
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PINS = json.loads((ROOT / "release/toolchains.json").read_text())
PY = sys.executable


def require(ok, label):
    if not ok:
        raise SystemExit(f"failed check: {label}")


def run(cmd):
    p = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        sys.stderr.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def record(cmd):
    print("$", " ".join("python3" if x == PY else x for x in cmd), flush=True)
    text = run(cmd)
    text = text.replace(str(ROOT), "<checkout>")
    text = re.sub(re.escape(tempfile.gettempdir()) + r"/tmp[a-zA-Z0-9_-]+/", "<build>/", text)
    text = re.sub(r"(Ran [0-9]+ tests in )[0-9.]+s", r"\1<elapsed>", text)
    print(text.strip(), flush=True)
    return text


def versions():
    require(platform.python_implementation() == "CPython", "CPython")
    require(platform.python_version() == PINS["CPython"], "Python version")
    print("ToposProof", PINS["snapshot"], "CPython", platform.python_version())
    for name in ("Lean", "Agda", "Rocq"):
        lines = record([name.lower(), "--version"]).splitlines()
        require(lines[0] == PINS[name], name + " version")
        if name == "Rocq":
            require(lines[1] == PINS["RocqOCaml"], "Rocq compiler version")


def main():
    versions()
    for name, expected in PINS["inputs"].items():
        data = (ROOT / "certificates" / name).read_bytes()
        digest = sha256(data).hexdigest()
        require(digest == expected, name)
        print("SHA-256", digest, name)
    suite = record([PY, "-B", "-S", "-m", "unittest", "discover", "-v"])
    require("test_corpus" in suite and "test_remove_kl" in suite, "test discovery")
    print("OBJECT LANGUAGE")
    audit = record([PY, "-I", "-S", "-B", "release/object_audit.py"])
    require(audit == (ROOT / "release/object-audit.txt").read_text(), "object assumptions")
    print("HOST LANGUAGES")
    lean = record([PY, "-I", "-S", "-B", "metatheory/check.py"])
    wanted = {"ToposProof.Deriv.sound", "ToposProof.Wire.sound", "ToposProof.Wire.interpret",
              "ToposProof.Idempotent.arrow_image", "ToposProof.Cancellation.cancel"}
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", lean)
    require(wanted <= {k for k, _ in rows}, "Lean audit coverage")
    for k, assumptions in rows:
        allowed = {"propext", "Quot.sound", "Classical.choice"}
        if k == "ToposProof.Deriv.sound":
            allowed.remove("Classical.choice")
        require(set(assumptions.split(", ")) <= allowed, "host assumptions of " + k)
    require("sorryAx" not in lean, "admissions")
    agda = record([PY, "-I", "-S", "-B", "hosts/check.py", "agda"])
    require("Checking Examples" in agda, "Agda examples")
    rocq = record([PY, "-I", "-S", "-B", "hosts/check.py", "rocq"])
    require(rocq.count("Closed under the global context") >= 7, "Rocq audit")
    require("Axioms:" not in rocq, "Rocq assumptions")
    print("PASS ToposProof", PINS["snapshot"])


if __name__ == "__main__":
    main()
