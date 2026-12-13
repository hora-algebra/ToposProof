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
from developments import sdg, tangent
from metatheory.replay import run
import theory as th
import typed
from verify_lean import verify
import wire

TRACKS = ["gravity", "metatheory"]  # typed.Writer imports metatheory.Erasure
SCALAR = ("KL_cancel", "derivative_exists", "derivative_unique", "product_rule")
TANGENT = ("sum_exists", "sum_unique", "sum_base", "sum_comm", "sum_zero",
           "scalar_base", "scalar_zero", "scalar_one", "scalar_assoc",
           "scalar_distributes", "scalar_sum", "sum_inverse", "sum_assoc")
TARGETS = SCALAR + TANGENT
GLUING = {"glue2", "glue3", "separate2"}
NAMES = {"KL": "kl", "square_zero": "square"}
DIGESTS = ROOT / "gravity/packets.sha256"


def packets(spec, book, targets):
    theory = th.Theory(spec)
    rows = [th.compiled_row(theory, r) for r in book["theorems"]]
    for name in targets:
        p, meta = wire.from_theory(theory, th.seal(theory, rows, name))
        data = wire.encode(p, meta["sorts"])
        yield name, data, meta["premises"]


def track(target):
    return "Scalar" if target in SCALAR else "Tangent"


def render(target, data, premises):
    namespace = "Packet" + target.replace("_", "")
    src = typed.Writer().render(data, namespace)
    theory = track(target)
    concrete = target in TANGENT
    scope = """open GR.Synthetic GR.Synthetic.Formal
open scoped ContDiff _root_.Manifold
variable (I : Type) [Fintype I] (M : Type) [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
""" if concrete else ""
    space = " (Spacetime.glued I M)" if concrete else ""
    args = " I M" if concrete else ""

    def discharge(k):
        proof = NAMES.get(k, k) + "_valid"
        param = " (Spacetime.glued_fan I M)" if k in GLUING else space
        return f"    refine Satisfies.cons ?_ ({proof}{param})"

    cases = "\n".join(map(discharge, premises))
    bridge = f"""
noncomputable section
namespace ToposProof.Gravity.{theory}
open Base Model {namespace}
{scope}set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

def inputs_{target} : (model{space}).TheoryModel statement.premises where
  ops := ops{space}
  laws := by
{cases}
    intro _ h
    cases h

theorem interpreted_{target} : Law{space} statement.goal :=
  checkedProof.interpreted (inputs_{target}{args})

#print axioms interpreted_{target}
end ToposProof.Gravity.{theory}
end
"""
    return f"import gravity.{theory}\n" + src + bridge


def raw_packets(targets):
    for group, spec, book in ((SCALAR, sdg.sdg, sdg.book),
                              (TANGENT, tangent.tangent, tangent.book)):
        chosen = [k for k in targets if k in group]
        if chosen:
            yield from packets(spec(), book(), chosen)


def selected(targets):
    expected = {k: h for h, k in (s.split() for s in DIGESTS.read_text().splitlines())}
    if set(targets) - set(TARGETS) or set(expected) != set(TARGETS):
        raise ValueError("unexpected target list")
    for name, data, keys in raw_packets(targets):
        digest = sha256(data).hexdigest()
        if digest != expected[name]:
            raise ValueError(f"{name} hash mismatch: {digest}")
        yield name, render(name, data, keys), (len(data), digest, keys)


def replay(tmp, paths, targets):
    for name, src, meta in selected(targets):
        print(name, *meta, flush=True)
        audit = run(tmp, "Smooth_" + name, src, paths)
        if f"ToposProof.Gravity.{track(name)}.interpreted_{name}" not in audit:
            raise ValueError(f"missing smooth-model theorem for {name}")
        print("PASS", name, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("targets", nargs="*", help=", ".join(TARGETS))
    p.add_argument("--jobs", type=int, default=3)
    args = p.parse_args()
    if set(args.targets) - set(TARGETS):
        p.error("unknown target")
    with tempfile.TemporaryDirectory(prefix="toposproof-smooth-") as dest:
        tmp = Path(dest)
        verify(TRACKS, tmp, args.jobs)
        replay(tmp, dependency_paths(ROOT / ".lake/packages"), args.targets or TARGETS)


if __name__ == "__main__":
    main()
