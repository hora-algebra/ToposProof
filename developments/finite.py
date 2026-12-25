"""Finite dimension, indecomposability, isomorphism and finite type as formulas.

The dimension and the number of classes are external natural numbers.
"""
import argparse
import json
from typing import NamedTuple

from prooflib import app, arr, atom, eq, exists, forall, imp
from .linear import conj
from .ring import R
from .splitting import V

W, U = atom("W"), atom("U")
FALSE = ["bot"]


class Space(NamedTuple):
    """The names of the data entering the formulas. Scalars always have sort R."""
    sort: list = V
    zero: str = "vzero"
    plus: str = "plus"
    smul: str = "smul"

    def sum(self, x, y):
        return app(self.plus, x, y)

    def scale(self, a, x):
        return app(self.smul, a, x)


FIRST = Space()
SECOND = Space(W, "wzero", "wplus", "wsmul")
LINE = Space(R, "zero", "add", "mul")


def fst(p):
    return ["fst", p]


def snd(p):
    return ["snd", p]


def disj(p, q):
    return ["disj", p, q]


def power(a, n):
    """The n-fold product, associated to the left."""
    return "One" if n == 0 else ["prod", power(a, n - 1), a]


def combination(n, a, v, s=FIRST):
    if n == 0:
        return s.zero
    return s.sum(combination(n - 1, fst(a), fst(v), s), s.scale(snd(a), snd(v)))


def coordinates(n, x, v, s=FIRST):
    """x has exactly one tuple of coordinates with respect to v."""
    a, b = "a", "b"
    unique = forall([(b, power(R, n))], imp(eq(x, combination(n, b, v, s)), eq(b, a)))
    return exists(a, power(R, n), conj(eq(x, combination(n, a, v, s)), unique))


def basis(n, v, s=FIRST):
    return forall([("x", s.sort)], coordinates(n, "x", v, s))


def finite_free(n, s=FIRST):
    return exists("v", power(s.sort, n), basis(n, "v", s))


def respects(f, s=FIRST, t=FIRST):
    x, y, a = "x", "y", "a"
    adds = forall([(x, s.sort), (y, s.sort)],
                  eq(app(f, s.sum(x, y)), t.sum(app(f, x), app(f, y))))
    scales = forall([(a, R), (x, s.sort)],
                    eq(app(f, s.scale(a, x)), t.scale(a, app(f, x))))
    return conj(adds, scales)


def idempotent(f, s=FIRST):
    return forall([("x", s.sort)], eq(app(f, app(f, "x")), app(f, "x")))


def is_zero(f, s=FIRST):
    return forall([("x", s.sort)], eq(app(f, "x"), s.zero))


def is_identity(f, s=FIRST):
    return forall([("x", s.sort)], eq(app(f, "x"), "x"))


def primitive(s=FIRST):
    """Every linear idempotent is zero or the identity. The zero space qualifies."""
    f = "f"
    return forall([(f, arr(s.sort, s.sort))],
                  imp(conj(respects(f, s, s), idempotent(f, s)),
                      disj(is_zero(f, s), is_identity(f, s))))


def vanishes(s=FIRST):
    return forall([("x", s.sort)], eq("x", s.zero))


def nonzero(s=FIRST):
    return imp(vanishes(s), FALSE)


def indecomposable(s=FIRST):
    return conj(nonzero(s), primitive(s))


def cancels(f, h, s):
    """h after f is the identity of s."""
    return forall([("x", s.sort)], eq(app(h, app(f, "x")), "x"))


def inverse_pair(f, h, s=FIRST, t=SECOND):
    return conj(respects(f, s, t), conj(cancels(f, h, s), cancels(h, f, t)))


def isomorphic(s=FIRST, t=SECOND):
    f, h = "f", "h"
    return exists(f, arr(s.sort, t.sort), exists(h, arr(t.sort, s.sort),
                                               inverse_pair(f, h, s, t)))


def listed(n, x, c):
    if n == 0:
        return FALSE
    return disj(listed(n - 1, x, fst(c)), app("iso", x, snd(c)))


def finite_type(n):
    """Some list of n codes meets every class of primitive codes."""
    c, x = "c", "x"
    return exists(c, power(U, n), forall([(x, U)], imp(app("prim", x), listed(n, x, c))))


def iso_signature():
    ops = {s.plus: arr(s.sort, s.sort, s.sort) for s in (FIRST, SECOND)}
    ops.update({s.smul: arr(R, s.sort, s.sort) for s in (FIRST, SECOND)})
    return dict(sorts=["R", "V", "W"], operations=ops, axioms={})


def code_signature():
    return dict(sorts=["U"], axioms={},
                operations={"iso": arr(U, U, "Prop"), "prim": arr(U, "Prop")})


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("formula", choices=["free", "indecomposable", "isomorphic", "type"])
    p.add_argument("-n", type=int, default=1)
    args = p.parse_args()
    print(json.dumps({"free": finite_free(args.n), "indecomposable": indecomposable(),
                      "isomorphic": isomorphic(), "type": finite_type(args.n)}[args.formula]))
