"""Untrusted exporter of typed replay witnesses for the predicative profile."""
import argparse
from pathlib import Path
import re
import sys
import textwrap

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
import toposproof as tp
import wire


def node(name, *args):
    return f"({name} {' '.join(args)})" if args else name


class Renderer:
    def __init__(self, target):
        self.target = target

    def sequence(self, xs):
        return "(" + " ∷ ".join([*xs, "[]"]) + ")"

    def arg(self, k, x):
        return "{" + k + " = " + x + "}"

    def ty(self, a):
        if a == "One":
            return "one"
        if a == "Prop":
            raise ValueError("predicative profile has no Prop data sort")
        if a[0] == "atom":
            return node("atom", str(int(a[1][1:])))
        return node(a[0], self.ty(a[1]), self.ty(a[2]))

    def term(self, t, ctx):
        op, *xs = t
        if op == "var":
            return node("var", "(vs " * xs[0] + "vz" + ")" * xs[0])
        if op == "lam":
            raise ValueError("lambda is outside the portable fragment")
        if op in ("all", "ex"):
            return node(op, self.arg("a", self.ty(xs[0])), self.term(xs[1], [xs[0]] + ctx))
        if op == "eq" and tp.infer(xs[0], ctx) == "Prop":
            op = "iff"
        name = {"fst": "leftProj", "snd": "rightProj"}.get(op, op)
        return node(name, *(self.term(x, ctx) for x in xs))

    def proof(self, p, goal, ctx):
        op, *xs = p
        arg = self.arg

        def term(x):
            return self.term(x, ctx)

        def prove(d, g, a=None):
            return self.proof(d, g, ctx if a is None else [a] + ctx)

        if op == "hyp":
            return node("hyp", "(there " * xs[0] + "here" + ")" * xs[0])
        if op == "truth":
            return "truth"
        if op == "absurd":
            return node(op, prove(xs[0], ["bot"]))
        if op == "intro":
            return node(op, prove(xs[0], goal[2]))
        if op == "mp":
            x, d, e = xs
            return node(op, arg("p", term(x)), prove(d, ["imp", x, goal]), prove(e, x))
        if op == "both":
            return node(op, prove(xs[0], goal[1]), prove(xs[1], goal[2]))
        if op == "first":
            return node(op, arg("q", term(xs[0])), prove(xs[1], ["conj", goal, xs[0]]))
        if op == "second":
            return node(op, arg("p", term(xs[0])), prove(xs[1], ["conj", xs[0], goal]))
        if op in ("left", "right"):
            return node(op, prove(xs[0], goal[1 if op == "left" else 2]))
        if op == "cases":
            t, d, l, r = xs
            return node(op, arg("p", term(t[1])), arg("q", term(t[2])),
                        prove(d, t), prove(l, goal), prove(r, goal))
        if op == "gen":
            return node(op, prove(xs[0], goal[2], goal[1]))
        if op == "inst":
            t, x, d = xs
            return node(op, arg("a", self.ty(t[1])), self.term(t[2], [t[1]] + ctx),
                        term(x), prove(d, t))
        if op == "witness":
            return node(op, term(xs[0]), prove(xs[1], tp.replace(goal[2], xs[0])))
        if op == "unpack":
            t, d, e = xs
            return node(op, arg("a", self.ty(t[1])), arg("p", self.term(t[2], [t[1]] + ctx)),
                        prove(d, t), prove(e, tp.replace(goal), t[1]))
        if op == "refl" and tp.infer(goal[1], ctx) != tp.PROP:
            return "same"
        if op == "rewrite" and tp.infer(xs[0], ctx) != tp.PROP:
            x, y, t, d, e = xs
            a = tp.infer(x, ctx)
            return node("transport", arg("a", self.ty(a)), arg("x", term(x)), arg("y", term(y)),
                        self.term(t, [a] + ctx), prove(d, ["eq", x, y]), prove(e, tp.replace(t, x)))
        if op == "proj":
            return "projL" if goal[1][0] == "fst" else "projR"
        if op == "eta":
            return "productEta"
        if op == "unique":
            return "unique"
        if op == "iff":
            return node("equiv", prove(xs[0], ["imp", goal[1], goal[2]]),
                        prove(xs[1], ["imp", goal[2], goal[1]]))
        raise ValueError(f"unsupported {op} in portable profile")

    def render(self, data, name):
        tp.require(re.fullmatch("[A-Z][A-Za-z0-9]*", name), "module name")
        pkt = wire.decode(data)
        ctx = pkt.context
        header = self.sequence(self.ty(a) for a in ctx)
        axioms = self.sequence(self.term(x, ctx) for x in pkt.premises)
        goal = self.term(pkt.goal, ctx)
        proof = self.proof(pkt.proof, pkt.goal, ctx)
        raw = self.sequence(map(str, data))

        def wrap(s):
            return textwrap.fill(s, 104, initial_indent="  ", subsequent_indent="  ",
                                 break_long_words=False)

        return f"""{{-# OPTIONS --safe --without-K #-}}
module {name} where

-- Generated from TPW/1. Agda independently checks the proof and its complete erasure.
open import Calculus
open import Packet
open import Replay
open import Semantics

Γ : Ctx
Γ =
{wrap(header)}

laws : List (Fm Γ)
laws =
{wrap(axioms)}

conclusion : Fm Γ
conclusion =
{wrap(goal)}

bytes : Bytes
bytes =
{wrap(raw)}

derivation : Proof laws conclusion
derivation =
{wrap(proof)}

accepted : Accept bytes laws conclusion
accepted = checked derivation refl

interpreted : (I : Nat → Set) (ρ : Model.Env I Γ) →
  Model.Satisfies I laws ρ → Model.TrueAt I conclusion ρ
interpreted = interpret accepted
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=["agda"])
    parser.add_argument("input", type=Path)
    parser.add_argument("module")
    args = parser.parse_args()
    sys.stdout.write(Renderer(args.target).render(args.input.read_bytes(), args.module))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RecursionError) as err:
        sys.exit(f"rejected: {err}")
