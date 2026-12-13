"""Shared higher-order replay corpus and host-side negative checks."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from frontend.compiler import compile_module
from frontend.expectation import read
from frontend.interchange import PACKETS
from hosts.emit import Agda
from test_wire import pure_wires
import toposproof as tp
import wire
import wire2

ROOT = Path(__file__).resolve().parents[1]


def corpus():
    yield from pure_wires()
    x, y = ["var", 0], ["var", 1]
    # Substitution of equal propositions is equality elimination at Ω.
    yield wire.encode(wire.Packet(["Prop", "Prop"], [["eq", x, y], x], y,
                      ["rewrite", x, y, x, ["hyp", 0], ["hyp", 1]]), [])
    # Beta with a classifier argument and both product projections.
    app = ["app", ["lam", "Prop", x], ["top"]]
    yield wire.encode(wire.Packet([], [], ["eq", app, ["top"]], ["beta"]), [])
    pair = ["pair", ["bot"], ["top"]]
    for proj, result in (("fst", ["bot"]), ("snd", ["top"])):
        yield wire.encode(wire.Packet([], [], ["eq", [proj, pair], result], ["proj"]), [])


def coverage(data):
    used = set()

    def visit(d):
        op, *xs = d
        used.add(op)
        for kind, x in zip(tp.RULES[op], xs, strict=True):
            if kind in ("b", "p"):
                visit(x)

    for b in data:
        visit(wire.decode(b).proof)
    if used != set(tp.RULES) or len(used) != 23:
        raise ValueError("missing core rule")
    return len(used)


def generate(dest, renderer, host, ext):
    cases = list(corpus())
    print(host, len(cases), "cases covering", coverage(cases), "core rules", flush=True)
    modules = []
    for i, data in enumerate(cases):
        name = "ProofCase" + str(i)
        (dest / (name + ext)).write_text(renderer.render(data, name))
        modules.append(name)
    for example, digest in PACKETS.items():
        name = "Wide" + example
        result = compile_module(ROOT / "examples/source" / (example + ".tp"))
        declaration = ROOT / "examples/expected" / (example + ".tp")
        expected = read(declaration)[0]
        data = wire2.build(result)
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"changed TPW/2 packet {name}")
        cert = dest / (name + ".tpw2")
        cert.write_bytes(data)
        src = subprocess.check_output([sys.executable, "-I", "-S", "-B", ROOT / "hosts/emit.py",
                                       host, cert, name, "--expect", declaration], cwd=dest)
        if src != renderer.render(data, name, expected).encode():
            raise ValueError("CLI replay mismatch")
        (dest / (name + ext)).write_bytes(src)
        modules.append(name)
        print(host, name, len(data), digest, flush=True)
    return modules


def mutation(dest, source, old, new, cmd, expected):
    path = dest / cmd[-1]
    if source.count(old) != 1:
        raise ValueError(f"unexpected mutation site {old}")
    path.write_text(source.replace(old, new))
    p = subprocess.run(cmd, cwd=dest, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode <= 0 or any(s not in p.stdout for s in expected):
        raise RuntimeError(f"mutation {path.name} ({p.returncode})\n{p.stdout[:1000]}")
    print("REJECT", path.name, flush=True)


def probe():
    return wire.encode(wire.Packet([], [["top"]], ["top"], ["truth"]), [])


def agda(dest, cmd):
    renderer = Agda()
    modules = generate(dest, renderer, "agda", ".agda")
    src = """{-# OPTIONS --safe --without-K #-}
module CheckAll where
open import Topos.Replay
import Topos.Local as L
""" + "".join(f"import {name}\n" for name in modules) + """
-- This statement is fixed independently of the generated term.
pinned : Accept WideLocal.mode WideLocal.bytes (L.cover ∷ []) L.diagonal
pinned = WideLocal.accepted

module At {o h} (E : Elementary o h) (atoms : Nat → Elementary.Obj E) where
  open Interpret E atoms
  interpreted-cover : Epi (bang {atoms 0}) → Holds (denote L.diagonal)
  interpreted-cover = L.Test.closed E atoms L.diagonal pinned
"""
    (dest / "CheckAll.agda").write_text(src)
    subprocess.run([*cmd, "CheckAll.agda"], cwd=dest, check=True)
    for name, old, new, diag in (
        ("OtherProof", "  truthI", "  (hyp here)", "stream mode bytes"),
        ("MorePremises", "  (top ∷ [])", "  (top ∷ top ∷ [])", "stream mode bytes"),
        ("FalseGoal", "conclusion =\n  top", "conclusion =\n  bot", "Proof laws conclusion"),
        ("WrongByte", "84 ∷ 80", "85 ∷ 80", "stream mode bytes"),
    ):
        mutation(dest, renderer.render(probe(), name), old, new, [*cmd, name+".agda"],
                 ["[UnequalTerms]", diag])
    print("PASS Agda full semantics and replay", flush=True)
