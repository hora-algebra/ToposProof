"""Ring formulas for timelike observers. Existence of a local observer
does not orient spacetime or choose a global section."""
import argparse
import json

from prooflib import Book, app, binder, eq, exists, hyp, witness
from . import algebra
from .koszul import V, signature
from .metric import FRAME, PAIR, lorentz
from .ring import I, R, mul, neg, vars_r


def square(x):
    return mul(x, x)


def negative(x):
    t = binder("t", x)
    return exists(t, R, eq(mul(square(t), neg(x)), I))


def unit_square(x):
    a = binder("a", x)
    b = binder("b", x, a)
    return exists(a, R, exists(b, R, ["conj", eq(mul(b, a), I), eq(square(a), neg(x))]))


def cooriented(q, v, w):
    return negative(app(q, v, w))


def observer(q, v):
    return cooriented(q, v, v)


def prove_square(b):
    x, y = "x", "y"
    assoc, one = b["mul_assoc"], b["mul_one"]
    swap = assoc.at(x, y, x).then(
        b["mul_comm"].at(y, x).under(lambda z: mul(x, z)), assoc.at(x, x, y).symm())
    prod = assoc.at(mul(x, y), x, y).symm().then(
        swap.under(lambda z: mul(z, y)), assoc.at(square(x), y, y))
    rule = b.add("square_product", prod.generalize(*vars_r(x, y)))

    a, t = "a", "t"
    sign, factored = negative(x), unit_square(x)
    # t²(-x) = 1 gives a = t(-x), with ta = 1 and a² = -x.
    z = neg(x)
    h = hyp(0, sign[3])
    inverse = assoc.at(t, t, z).symm().then(h)
    sq = rule.at(t, z).then(assoc.at(square(t), z, z).symm(),
        h.under(lambda u: mul(u, z)), one.at(z))
    forward = witness(factored, mul(t, z), witness(factored[3], t, inverse.both(sq)))
    left = hyp(0, sign).unpack(t, forward).intro(sign)
    # With ba = 1 and a² = -x, choose t = b.
    rhs = hyp(0, factored[3][3])
    back = rhs.second().symm().under(lambda u: mul(square("b"), u)).then(
        rule.at("b", a).symm(), rhs.first().under(square), one.at(I))
    right = hyp(0, factored).unpack(a, hyp(0, factored[3]).unpack(
        "b", witness(sign, "b", back))).intro(factored)
    b.add("negative_iff_unit_square", left.both(right).generalize((x, R)))


def prove_local_observer(b):
    q = "B"
    premise = lorentz(q)
    steps = [premise]
    for _ in FRAME:
        steps.append(steps[-1][3])
    length = hyp(0, steps[-1]).first().first()
    negated = length.under(neg).then(b["neg_neg"].at(I))
    product = b["mul_one"].at(I).under(lambda y: mul(y, neg(app(q, FRAME[0], FRAME[0]))))
    unit = product.then(b["mul_one"].at(neg(app(q, FRAME[0], FRAME[0]))), negated)
    target = exists("v", V, observer(q, "v"))
    proof = witness(target, FRAME[0], witness(observer(q, FRAME[0]), I, unit))
    for i in reversed(range(len(FRAME))):
        proof = hyp(0, steps[i]).unpack(FRAME[i], proof)
    b.add("local_observer", proof.intro(premise).generalize((q, PAIR)))


def book():
    b = Book(signature()["axioms"])
    algebra.develop(b)
    prove_square(b)
    prove_local_observer(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
