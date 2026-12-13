"""Rebuild and check linked TPW/1 proofs, including corrupted links and bytes."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from developments import sdg
import link
from metatheory.replay import run
import theory as th
from verify_lean import verify


def reject(tmp, name, good, old, new, diagnostic):
    if old not in good:
        raise ValueError("missing mutation site")
    path = tmp / (name + ".lean")
    path.write_text(good.replace(old, new, 1))
    proc = subprocess.run(["lean", "-j2", "-s65536", "-DwarningAsError=true", path.name],
                          cwd=tmp, env=dict(os.environ, LEAN_PATH=str(tmp)), text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != 1 or diagnostic not in proc.stdout:
        raise RuntimeError(proc.stdout)
    print("REJECT", name, flush=True)


def check(tmp):
    bundle = link.plan(th.Theory(sdg.sdg()), sdg.book(), ["product_rule", "KL_cancel"])
    print(bundle.digest(), len(bundle.steps), "packets", flush=True)
    audit = run(tmp, "Calculus", link.render(bundle, "Calculus"))
    if any(f"Calculus.interpreted_{k}" not in audit for k in bundle.targets):
        raise RuntimeError("missing target")
    # The two predecessors are individually provable but have distinct types.
    book = {"theorems": [
        {"name": "one", "goal": ["top"], "proof": ["truth"]},
        {"name": "two", "goal": ["eq", ["top"], ["top"]], "proof": ["refl"]},
        {"name": "pair", "goal": ["conj", ["top"], ["eq", ["top"], ["top"]]],
         "proof": ["both", ["use", "one"], ["use", "two"]]},
    ]}
    tiny = link.plan(th.Theory(dict(sorts=[], operations={}, axioms={})), book)
    src = link.render(tiny)
    run(tmp, "Clean", src)
    reject(tmp, "WrongLink", src, ".cons proof_one", ".cons proof_two",
           "Application type mismatch")
    reject(tmp, "ChangedByte", src, "bytes0 : Bytes := [84,", "bytes0 : Bytes := [85,",
           "Tactic `rfl` failed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="toposproof-link-") as dest:
        work = Path(dest)
        verify(["metatheory"], work, 3)
        check(work)
