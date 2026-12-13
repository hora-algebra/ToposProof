"""Generate and verify typed Lean proofs for selected TPW/1 applications."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from developments import complement, linear, line
from metatheory.check import build
from test_wire import pure_wires
import theory as th
import typed
import wire

BOOKS = {
    "ScalarLine": (line.field, line.book, "line_iff_em",
                   "103d1416cf3b2cb09e8c2b2a01d34e1baa67d607adc5302db2f624d96392d825"),
    "Decomposition": (linear.space, linear.book, "decomposition",
                      "e743d346181645b55959ce0f14abcbd0cb2aed454adbad86fad42761884f7067"),
    "Complement": (complement.theory, complement.book, "retract_iff_complement",
                   "f61a851c3052b036a7879c6a6bc34b5416f87414508b7b3d5559e62fe6e838bc"),
}


def packet(name):
    spec, src, target, want = BOOKS[name]
    t = th.Theory(spec())
    p, meta = wire.from_theory(t, th.compile_book(t, src(), target))
    data = wire.encode(p, meta["sorts"])
    actual = sha256(data).hexdigest()
    if actual != want:
        raise ValueError(f"{target} hash mismatch: {actual}")
    print(target, len(data), actual, meta, flush=True)
    return data


def corpus():
    proofs = [typed.Writer().render(data, f"Case{i}") for i, data in enumerate(pure_wires())]
    # Compare the full erasure with a mutation in the hypothesis position.
    data = (ROOT / "certificates/image.tpw").read_bytes()
    proofs.append(typed.Writer().render(data, "ImageCheck"))
    proofs.append(f"""
open ToposProof.Wire ImageCheck
example : putHeader statement (putProof checkedProof.proof []) ≠
    ({list(data[:-1] + bytes([1]))} : Bytes) := by decide
""")
    return proofs[0] + "".join(s.split("\n", 1)[1] for s in proofs[1:])


def run(tmp, name, proof, extra_paths=(), *, save=False):
    path = tmp / (name + ".lean")
    path.write_text(proof)
    search = os.pathsep.join(str(p) for p in [tmp, *extra_paths])
    args = ["-o", name + ".olean"] if save else []
    output = subprocess.run(["lean", "-j2", "-s524288", "-DwarningAsError=true", *args, path.name],
                            cwd=tmp, env={**os.environ, "LEAN_PATH": search}, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(output.stdout, end="", flush=True)
    output.check_returncode()
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",
                      output.stdout)
    if not rows or "sorryAx" in output.stdout:
        raise ValueError("missing audit or admission")
    for decl, axioms in rows:
        if not {a.strip() for a in axioms.split(",")} <= {"propext", "Quot.sound", "Classical.choice"}:
            raise ValueError(f"unexpected assumption in {decl}")
    return dict(rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("examples", nargs="*", help="Corpus or " + ", ".join(BOOKS))
    args = p.parse_args()
    examples = args.examples or ["Corpus", *BOOKS]
    if set(examples) - {"Corpus", *BOOKS}:
        p.error("unknown example")
    with tempfile.TemporaryDirectory() as dest:
        tmp = Path(dest)
        build(tmp)
        for name in examples:
            proof = corpus() if name == "Corpus" else typed.Writer().render(packet(name), name)
            run(tmp, name, proof)
            print("PASS", name, flush=True)


if __name__ == "__main__":
    main()
