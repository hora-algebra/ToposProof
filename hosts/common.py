"""Check the same pinned higher-order corpus in Lean, Agda and Rocq."""
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from backend.check import replay_kernel
from frontend import interchange
from hosts import check, exercise
from metatheory.replay import run
from verify_lean import verify
import wire


def lean(dest):
    cases = list(exercise.corpus())
    print("Lean", len(cases), "cases covering", exercise.coverage(cases), "core rules", flush=True)
    print("Lean TPW/1 digest", exercise.corpus_digest(cases), flush=True)
    proofs = [wire.lean(b, f"ProofCase{i}") for i, b in enumerate(cases)]
    combined = proofs[0] + "".join(p.split("\n", 1)[1] for p in proofs[1:])
    audit = run(dest, "CheckAll", combined, save=True)
    if set(audit) != {f"ProofCase{i}.interpreted" for i in range(len(cases))}:
        raise ValueError("incomplete Lean corpus")
    replay_kernel(dest, "CheckAll")
    interchange.check(dest)


def compare(lean_dir, host_dir):
    for name in interchange.PACKETS:
        source = lean_dir / ("Pinned" + name + ".tpw2")
        replayed = host_dir / ("Wide" + name + ".tpw2")
        if source.read_bytes() != replayed.read_bytes():
            raise ValueError("different certificate for " + name)


def all_hosts(lean_dir):
    lean(lean_dir)
    for build in [check.agda, check.rocq]:
        with tempfile.TemporaryDirectory(prefix="toposproof-" + build.__name__ + "-") as work:
            dest = Path(work)
            build(dest)
            compare(lean_dir, dest)
    print("PASS common Lean / Agda / Rocq replay", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="toposproof-common-") as tmp:
        base = Path(tmp)
        verify(["metatheory"], base, 2)
        all_hosts(base)
