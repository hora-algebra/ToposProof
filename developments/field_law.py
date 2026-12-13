"""Einstein balance on an arbitrary object of tests, including based path pairs."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam
from . import algebra
from .einstein import component
from .koszul import J, V, ext, signature, sub
from .ring import O, mul, neg, vars_r
from .vectors import ZERO

NAMES = ("A", "B", "z", "l", "c", "S")
FIELDS = tuple((n, V) for n in NAMES)


def sides(A, B, z, l, c, S, i):
    return (component(app(A, i), app(B, i), app(z, i), app(l, i)),
            mul(app(c, i), app(S, i)))


def pointwise(*maps):
    return forall([("j", J)], eq(*sides(*maps, "j")))


def residual(*maps):
    return lam("j", J, sub(*sides(*maps, "j")))


def vanishes(*maps):
    return eq(residual(*maps), ZERO)


def prove_equivalence(b):
    x, y = "x", "y"
    h = eq(sub(x, y), O)
    zero = hyp(0, h).then(b["add_neg_right"].at(y).symm())
    recover = b.add("recover_equation", b["cancel_right"].at(x, y, neg(y)).apply(
        zero).intro(h).generalize(*vars_r(x, y)))

    j, map0 = "j", residual(*NAMES)
    left, right = sides(*NAMES, j)
    section, each = vanishes(*NAMES), pointwise(*NAMES)
    value = beta(map0, j).symm().then(
        hyp(0, section).under(lambda p: app(p, j)), beta(ZERO, j))
    point = recover.at(left, right).apply(value).generalize((j, J))
    step = hyp(0, each).at(j).under(lambda a: sub(a, right))
    at = beta(map0, j).then(step, b["add_neg_right"].at(right), beta(ZERO, j).symm())
    equivalence = point.intro(section).both(ext(j, at).intro(each))
    b.add("residual_iff", equivalence.generalize(*FIELDS))


def book():
    b = Book(signature()["axioms"])
    algebra.develop(b)
    prove_equivalence(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
