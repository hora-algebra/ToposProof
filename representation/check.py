"""Recheck the representation examples against the pinned local mathlib build."""
import argparse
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
from metatheory.replay import packet, run
from representation import finite_signature, mutations
from representation.signature import application, generate
import typed

MODULES = ("Signature", "Linear", "Interpretation", "Internal", "Models", "ScalarLine",
           "LineFailure", "Parallel", "Shear", "ShearExistence", "ShearExact",
           "Criterion", "ShearInternal", "ShearGlobal",
           "Categories", "GroupEquivalence", "QuiverEquivalence",
           "Biprod", "Decomposition", "Standard", "Classification",
           "Pencil", "Transfer", "Comparison", "Extension", "Classes",
           "Pointwise", "Slices", "FiniteSyntax", "FiniteCheck", "CodeFamily", "FreeFormula", "ArrowNotFree",
           "PrimitiveFormula", "IsoFormula", "SignLocal", "PencilLocal",
           "FiniteTypeFormula", "MatrixCodes", "CodeMeaning", "LocalFreeCollapse", "FormulaTests",
           "LineQuiver", "LineFlags", "LineFinite", "CycleInfinite", "ValenceTwo",
           "TreeCandidate", "ParallelCandidate", "LoopCandidate", "CandidateSummary",
           "Monodromy", "LocalGlobal", "TreeLimit",
           "SelfExtension", "FiniteRigid", "TitsForm", "MinimalEnd", "RigidFinite",
           "TitsFinite", "SplittingFormula", "SplittingCriterion",
           "DynkinShapes", "DynkinClassify", "Dynkin", "Gabriel", "RootCounts")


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


def bridge(tmp, paths):
    proof = typed.Writer().render(packet("Complement"), "Complement")
    source = "import representation.ShearInternal\n" + proof + """
namespace ToposProof.Representations.Shear
open Model Base
theorem verifiedComplement : Holds (eval VectorSyntax.complements params) :=
  fromCriterion Complement.checkedProof.proof
#print axioms verifiedComplement
end ToposProof.Representations.Shear
"""
    rows = run(tmp, "ShearReplay", source, paths)
    if "ToposProof.Representations.Shear.verifiedComplement" not in rows:
        raise SystemExit("missing complement audit")
    print("PASS shear replay", flush=True)


def check(tmp, *, with_bridge=False, with_mutations=False):
    paths = dependencies()
    if (ROOT / "representation/Signature.lean").read_text() != generate():
        raise SystemExit("signature differs from the ToposProof vector-space theory")
    if (ROOT / "representation/Criterion.lean").read_text() != application():
        raise SystemExit("incorrect complement sequent")
    if (ROOT / "representation/FiniteCheck.lean").read_text() != finite_signature.generate():
        raise SystemExit("finite-dimension formulas differ from the object language")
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
    if with_mutations:
        mutations.check(tmp, paths)
    if with_bridge:
        bridge(tmp, paths)
    print("PASS representation", len(MODULES), "modules", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bridge", action="store_true",
                        help="also replay the full R1 complement proof in the shear model")
    parser.add_argument("--mutations", action="store_true",
                        help="also compile altered statements, each of which must fail")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(Path(work), with_bridge=args.bridge, with_mutations=args.mutations)
