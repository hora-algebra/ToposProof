"""Rebuild the smooth model and interpret selected ToposProof/1 certificates."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from check import dependency_paths
from developments import sdg
from metatheory.replay import run
import theory as th
import typed
from verify_lean import verify
import wire

TRACKS = ["gravity", "metatheory"]  # typed.Writer imports metatheory.Erasure
SCALAR = ("KL_cancel", "derivative_exists", "derivative_unique", "product_rule")
NAMES = {"KL": "kl", "square_zero": "square"}
DIGESTS = ROOT / "gravity/packets.sha256"


def packets(spec, book, targets):
    theory = th.Theory(spec)
    rows = [th.compiled_row(theory, r) for r in book["theorems"]]
    for name in targets:
        p, meta = wire.from_theory(theory, th.seal(theory, rows, name))
        data = wire.encode(p, meta["sorts"])
        yield name, data, meta["premises"]


def render(target, data, premises):
    namespace = "Packet" + target.replace("_", "")
    src = typed.Writer().render(data, namespace)
    cases = "\n".join("    rcases List.mem_cons.mp h with rfl | h\n"
                      f"    · exact {NAMES.get(k, k)}_valid" for k in premises)
    bridge = f"""
noncomputable section
namespace ToposProof.Gravity.Scalar
open Base Model {namespace}
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

def inputs_{target} : model.TheoryModel statement.premises where
  ops := ops
  laws := by
    intro p h
{cases}
    cases h

theorem interpreted_{target} : Law statement.goal :=
  checkedProof.interpreted inputs_{target}

#print axioms interpreted_{target}
end ToposProof.Gravity.Scalar
end
"""
    return "import gravity.Scalar\n" + src + bridge


def selected(targets):
    expected = {k: h for h, k in (s.split() for s in DIGESTS.read_text().splitlines())}
    for name, data, keys in packets(sdg.sdg(), sdg.book(), targets):
        digest = sha256(data).hexdigest()
        if digest != expected[name]:
            raise ValueError(f"{name} hash mismatch: {digest}")
        yield name, render(name, data, keys), (len(data), digest, keys)


def replay(tmp, paths, targets):
    for name, src, meta in selected(targets):
        print(name, *meta, flush=True)
        audit = run(tmp, "Smooth_" + name, src, paths)
        if "ToposProof.Gravity.Scalar.interpreted_" + name not in audit:
            raise ValueError(f"missing smooth-model theorem for {name}")
        print("PASS", name, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("targets", nargs="*", help=", ".join(SCALAR))
    p.add_argument("--jobs", type=int, default=3)
    args = p.parse_args()
    if set(args.targets) - set(SCALAR):
        p.error("unknown target")
    with tempfile.TemporaryDirectory(prefix="toposproof-smooth-") as dest:
        tmp = Path(dest)
        verify(TRACKS, tmp, args.jobs)
        replay(tmp, dependency_paths(ROOT / ".lake/packages"), args.targets or SCALAR)


if __name__ == "__main__":
    main()
