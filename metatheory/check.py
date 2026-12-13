"""Build the standalone Lean metatheory from source in a temporary directory."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = ("Substitution", "Category", "Logic", "Existence", "Semantics",
           "Deduction", "Soundness", "Sequent", "Presheaf", "Classifier", "Actions", "LocalWitness",
           "WireTerms", "WireProof", "Certificate", "ReplayImage", "ReplayKL", "ReplaySplit",
           "Readback", "PresheafLogic", "Description", "DescriptionExample", "Erasure", "Link", "Splitting", "Summands", "ModelFailure", "Corpus",
           "Families", "BaseChange", "Gluing", "Functional", "Projections", "Tuples", "Several",
           "WireBounds", "RoundTerms", "RoundProof", "RoundHeader", "Varint", "Wide", "WideExamples")


def build(tmp):
    env = {**os.environ, "LEAN_PATH": str(tmp)}
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pin}," not in version:
        raise SystemExit(f"expected Lean {pin}, got {version.strip()}")
    print(version.strip(), flush=True)
    (tmp / "metatheory").mkdir()
    for name in MODULES:
        source = Path("metatheory", name + ".lean")
        print(source, flush=True)
        subprocess.run(["lean", "-j2", "-s65536", "-DwarningAsError=true",
                        "-o", str(tmp / source.with_suffix(".olean")), str(source)],
                       cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        build(Path(work))
