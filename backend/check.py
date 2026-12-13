"""Replay constructor graphs and require Lean to reject corruptions after generation."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from backend.graph import build
from developments import sdg
import link
from metatheory.check_links import reject
from metatheory.replay import run
from test_wire import pure_wires
import theory as th
from verify_lean import verify


def corpus():
    items = [link.Step("case" + str(i), (), data) for i, data in enumerate(pure_wires())]
    return link.Plan((), (), (), tuple(items), tuple(s.name for s in items))


def replay_kernel(tmp, module):
    # Replay declarations from the olean without re-running the term elaborator.
    subprocess.run(["leanchecker", "-v", module], cwd=tmp, check=True,
                   env=dict(os.environ, LEAN_PATH=str(tmp)))


def check_parts(tmp):
    src = {"theorems": [
        {"name": "one", "goal": ["top"], "proof": ["truth"]},
        {"name": "two", "goal": ["eq", ["top"], ["top"]], "proof": ["refl"]},
        {"name": "pair", "goal": ["conj", ["top"], ["eq", ["top"], ["top"]]],
         "proof": ["both", ["use", "one"], ["use", "two"]]},
    ]}
    p = link.plan(th.Theory(dict(sorts=[], operations={}, axioms={})), src, ["pair"])
    parts = link.modules(p, "Series", packed=True, budget=1)
    if len(parts) != 3:
        raise ValueError("missing split")
    for name, text in parts:
        audit = run(tmp, name, text, save=True)
        replay_kernel(tmp, name)
    if "Series.interpreted_pair" not in audit:
        raise ValueError("missing linked theorem")
    reject(tmp, "CrossLink", parts[2][1], ".cons proof_one", ".cons proof_two",
           "Application type mismatch")
    reject(tmp, "CrossByte", parts[1][1], 'tpBytes% "84 ', 'tpBytes% "85 ', "type mismatch")
    print("PASS Series", len(parts), "modules", flush=True)
    # Recheck all three old witnesses and a fresh consumer in a new book.
    src["theorems"].append({"name": "first", "goal": ["top"],
        "proof": ["first", ["eq", ["top"], ["top"]], ["use", "pair"]]})
    q = link.plan(th.Theory(dict(sorts=[], operations={}, axioms={})), src, ["first"])
    [(name, shared)] = link.modules(q, "Shared", packed=True, predecessors=[("Series", p)])
    if shared.count(":= Series.packet") != 3 or shared.count("tpWitness%") != 1:
        raise ValueError("unexpected sharing")
    audit = run(tmp, name, shared, save=True)
    replay_kernel(tmp, name)
    if "Shared.interpreted_first" not in audit:
        raise ValueError("missing imported theorem")
    reject(tmp, "SharedByte", shared, 'tpBytes% "84 ', 'tpBytes% "85 ', "Type mismatch")
    reject(tmp, "SharedPacket", shared, "Series.packet0", "Series.packet1", "Type mismatch")
    reject(tmp, "SharedEdge", shared, ".cons proof_one", ".cons proof_two",
           "Application type mismatch")
    print("PASS Shared 3 reused and 1 fresh", flush=True)


def check(tmp):
    # Both the original beta equality and top are theorems. The identity
    # annotation must still compare the *exact* intermediate formula.
    beta = link.plan(th.Theory(dict(sorts=[], operations={}, axioms={})), {"theorems": [
        {"name": "identity", "goal": ["eq", ["app", ["lam", "x", "Prop", "x"], ["top"]], ["top"]],
         "proof": ["beta"]}]})
    src = link.render(beta, "Annotated", packed=True)
    run(tmp, "Annotated", src, save=True)
    replay_kernel(tmp, "Annotated")
    reject(tmp, "WrongFormula", src, "Deriv.ascribe,1,3,17,10", "Deriv.ascribe,1,3,9,10",
           "type mismatch")

    check_parts(tmp)
    bundle = link.plan(th.Theory(sdg.sdg()), sdg.book(), ["product_rule", "KL_cancel"])
    for label, p in (("GraphCases", corpus()), ("GraphCalculus", bundle)):
        src = link.render(p, label, packed=True)
        audit = run(tmp, label, src, save=True)
        if any(f"{label}.interpreted_{k}" not in audit for k in p.targets):
            raise ValueError("missing audit")
        replay_kernel(tmp, label)
        print("PASS", label, len(p.steps), flush=True)
    tiny = link.plan(th.Theory(dict(sorts=[], operations={}, axioms={})), {"theorems": [
        {"name": "truth", "goal": ["top"], "proof": ["truth"]},
        {"name": "dup", "goal": ["conj", ["top"], ["top"]],
         "proof": ["both", ["use", "truth"], ["use", "truth"]]},
    ]})
    src = link.render(tiny, packed=True)
    run(tmp, "TinyGraph", src)
    reject(tmp, "WrongOctet", src, 'tpBytes% "84 ', 'tpBytes% "85 ', "type mismatch")
    # Both rules prove ⊤ from ⊤. The new derivation must fail the byte check.
    reject(tmp, "OtherProof", src, "Deriv.hyp,1,7,5,11,10", "Deriv.truth,1,7", "type mismatch")
    reject(tmp, "TooLarge", src, 'tpBytes% "84 ', 'tpBytes% "256 ', "Byte out of range")
    reject(tmp, "BadNode", src, "Deriv.truth", "Deriv.missing", "Unknown constructor")
    reject(tmp, "BadEdge", src, "Deriv.truth,", "Deriv.truth,999,", "Undeclared node")
    reject(tmp, "BadRule", src, "Deriv.truth", "Deriv.absurd", "type mismatch")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="toposproof-graph-") as dest:
        path = Path(dest)
        verify(["metatheory"], path, 3)
        build(path)
        check(path)
