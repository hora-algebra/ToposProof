"""Shared higher-order replay corpus and host-side negative checks."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from frontend.compiler import compile_module
from frontend.expectation import read
from frontend.interchange import PACKETS
from hosts.emit import Agda, Rocq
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


def corpus_digest(cases):
    framed = b"".join(len(b).to_bytes(4, "big") + b for b in cases)
    digest = sha256(framed).hexdigest()
    if digest != "325d753ea1c3ac79af1fc0599627540d53d11524dbaf31adeef9094fb5bc5b51":
        raise ValueError(f"changed TPW/1 corpus {digest}")
    return digest



def generate(dest, renderer, host, ext):
    cases = list(corpus())
    digest = corpus_digest(cases)
    print(host, "TPW/1 digest", digest, flush=True)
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


def wide_mutations(dest, renderer, cmd, ext):
    data = (dest / "WideLocal.tpw2").read_bytes()
    expected = read(ROOT / "examples/expected/Local.tp")[0]
    agda = ext == ".agda"
    cons = " ∷ " if agda else " :: "
    mode = "wide" if agda else "Wide"
    key = f"({mode} (appendBytes (123{cons}34"
    # 84 has the redundant encoding 212 0 as a variable-length integer.
    for name, old, new in (
        ("WrongKey", key, key.replace("123", "124")),
        ("Overlong", "84" + cons + "80", cons.join(["212", "0", "80"])),
        ("ExtraToken", cons.join(["84", "80", "2"]), cons.join(["84", "80", "2", "0"])),
    ):
        mutation(dest, renderer.render(data, name, expected), old, new, [*cmd, name+ext],
                 ["[UnequalTerms]" if agda else "Error", "stream mode bytes"])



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
    wide_mutations(dest, renderer, cmd, ".agda")
    print("PASS Agda full semantics and replay", flush=True)


def rocq(dest):
    renderer = Rocq()
    modules = generate(dest, renderer, "rocq", ".v")
    src = """Require Import ToposLocal.
""" + "".join(f"Require {name}.\n" for name in modules) + """
Set Universe Polymorphism.
Open Scope list_scope.

(* Fix the formula independently of the generated proof. *)
Definition pinned : Accept WideLocal.mode WideLocal.bytes (cover :: nil) diagonal :=
  WideLocal.accepted.

Theorem interpretedCover {E : Base} {T : Topos E} (atoms : nat -> Ob E) :
    Epi (@bang E (atoms 0)) -> Holds (denote atoms diagonal).
Proof. exact (closed atoms diagonal pinned). Qed.
Print Assumptions interpretedCover.
"""
    (dest / "CheckAll.v").write_text(src)
    cmd = ["rocq", "compile", "-q"]
    for name in [*modules, "CheckAll"]:
        print(f"Checking {name}.v", flush=True)
        subprocess.run([*cmd, name + ".v"], cwd=dest, check=True)
    for name, old, new, diag in (
        ("OtherProof", "(DTruth (H := laws))", "(DHyp (H := laws) Here)", "stream mode bytes"),
        ("MorePremises", "(TopF :: nil)", "(TopF :: TopF :: nil)", "stream mode bytes"),
        ("FalseGoal", "conclusion : Fm gamma :=\n  TopF", "conclusion : Fm gamma :=\n  BotF",
         "Deriv laws conclusion"),
        ("WrongByte", "84 :: 80", "85 :: 80", "stream mode bytes"),
    ):
        mutation(dest, renderer.render(probe(), name), old, new, [*cmd, name+".v"], ["Error", diag])
    wide_mutations(dest, renderer, cmd, ".v")
    print("PASS Rocq full semantics and replay", flush=True)
