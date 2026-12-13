"""Generate a typed full-language replay in an elementary topos."""
import argparse
from pathlib import Path
import re
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from frontend.expectation import read
from portable import Renderer, node, rocq_syntax
import toposproof as tp
import wire
import wire2


class Higher(Renderer):
    higher_order = True

    def ty(self, a):
        return "prop" if a == tp.PROP else super().ty(a)

    def term(self, t, ctx):
        op, *xs = t
        if op == "var":
            return node("var", "(vs " * xs[0] + "vz" + ")" * xs[0])
        if op in tp.BIND:
            return node(op, self.arg("a", self.ty(xs[0])), self.term(xs[1], [xs[0]] + ctx))
        name = {"fst": "leftProj", "snd": "rightProj", "pair": "pairT", "app": "appT"}.get(op, op)
        return node(name, *(self.term(x, ctx) for x in xs))

    def numbers(self, data):
        # Bound the parser depth without omitting any byte from the literal.
        size = 96
        parts = [self.sequence(map(str, data[i:i+size])) for i in range(0, len(data), size)]
        if not parts:
            return self.sequence([])
        while len(parts) > 1:
            parts = [node("appendBytes", *parts[i:i+2]) if i+1 < len(parts) else parts[i]
                     for i in range(0, len(parts), 2)]
        return parts[0]

    def render(self, data, name, expected=None):
        tp.require(re.fullmatch("[A-Z][A-Za-z0-9]*", name), "module name")
        if data.startswith(wire2.MAGIC):
            tp.require(expected is not None, "TPW/2 requires an independent expectation")
            packet = wire2.indexed(data, expected)
            mode = node("wide", self.numbers(expected.key()))
        else:
            tp.require(expected is None, "expectations require TPW/2")
            packet = wire.decode(data)
            mode = "small"
        self.environments.clear()
        g = packet.context
        ctx = self.sequence(self.ty(a) for a in g)
        stack = self.sequence(self.term(p, g) for p in packet.premises)
        goal = self.term(packet.goal, g)
        derivation = self.proof(packet.proof, packet.goal, g)
        raw = self.numbers(data)
        return self.output(name, ctx, stack, goal, mode, raw, derivation)


def wrap(s):
    return textwrap.fill(s, 104, initial_indent="  ", subsequent_indent="  ", break_long_words=False)


class Agda(Higher):
    def __init__(self):
        super().__init__("agda")

    def output(self, name, ctx, stack, goal, mode, raw, derivation):
        names = {"leftProj": "proj₁", "rightProj": "proj₂", "truth": "truthI",
                 "mp": "applyI", "left": "leftI", "right": "rightI", "unique": "uniqueI"}

        def agda(s):
            return wrap(re.sub("[a-zA-Z]+", lambda m: names.get(m[0], m[0]), s))

        return f"""{{-# OPTIONS --safe --without-K #-}}
module {name} where

open import Topos.Replay

appendBytes : Bytes → Bytes → Bytes
appendBytes = put _∷_

gamma : Ctx
gamma =
{agda(ctx)}

laws : List (Form gamma)
laws =
{agda(stack)}

conclusion : Form gamma
conclusion =
{agda(goal)}

mode : Mode
mode =
{agda(mode)}

bytes : Bytes
bytes =
{agda(raw)}

tree : Proof laws conclusion
tree =
{agda(derivation)}

accepted : Accept mode bytes laws conclusion
accepted = checked tree refl

module In {{o h}} (E : Elementary o h) (atoms : Nat → Elementary.Obj E) where
  module T = Interpret E atoms

  theorem : T.Entails laws conclusion
  theorem = T.sound (Accept.derivation accepted)
"""


class Rocq(Higher):
    def __init__(self):
        super().__init__("rocq")

    def output(self, name, ctx, stack, goal, mode, raw, derivation):
        def rocq(s):
            return rocq_syntax(s, wrap)

        stacks = "\n".join(f"Definition {k} : list (Fm {rocq(g)}) :=\n{rocq(h)}."
                           for k, g, h in self.environments)
        return f"""Require Import ToposReplay.
Set Universe Polymorphism.
Open Scope list_scope.

Definition gamma : Ctx :=
{rocq(ctx)}.

Definition laws : list (Fm gamma) :=
{rocq(stack)}.

Definition conclusion : Fm gamma :=
{rocq(goal)}.

Definition mode : Mode :=
{rocq(mode)}.

Definition bytes : Bytes :=
{rocq(raw)}.

{stacks}

Definition tree : Deriv laws conclusion :=
{rocq(derivation)}.

Definition accepted : Accept mode bytes laws conclusion.
Proof. refine (checked tree _). reflexivity. Defined.

Theorem interpreted {{E : Base}} {{T : Topos E}} (atoms : nat -> Ob E) :
    Entails atoms laws conclusion.
Proof. exact (semantic accepted atoms). Qed.
Print Assumptions interpreted.
"""



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", choices=["agda", "rocq"])
    parser.add_argument("certificate", type=Path)
    parser.add_argument("module")
    parser.add_argument("--expect", type=Path)
    args = parser.parse_args()
    expected = read(args.expect)[0] if args.expect else None
    renderer = {"agda": Agda, "rocq": Rocq}[args.host]()
    sys.stdout.write(renderer.render(args.certificate.read_bytes(), args.module, expected))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as err:
        sys.exit(f"rejected: {err}")
