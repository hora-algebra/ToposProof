"""Existence of edge derivatives and divergence of a variable scalar multiple."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, lam, witness
from . import differential, partial, trace_field
from .connection import FIELD
from .contracted import BASIS_PAIR, PAIR_RATE, div_terms
from .holonomy import PAIRING
from .identities import unique
from .jets import SLOPE, beta_args, has_slopes, signature
from .koszul import J, V, ext
from .metric import vector_vars
from .parallel import outward
from .ring import O, add, mul
from .sdg import D, affine, i
from .summation import congr
from .trace import COV, combination, linear
from .trace_field import pair_jet, scalar_jet
from .transport import advance
from .variation import abstract

FIELD_POINT = (("F", FIELD), ("A", PAIRING), ("x", V))
PRODUCT = (("F", FIELD), ("c", COV), ("S", PAIRING), ("E", PAIRING), ("x", V),
           ("u", COV), ("W", PAIR_RATE), ("Y", PAIR_RATE))


def product(c, S, E):
    x, v, w = "x", "v", "w"
    return forall(vector_vars(x, v, w), eq(app(E, x, v, w), mul(app(c, x), app(S, x, v, w))))


def weighted_terms(e, f, u, A, w):
    return lam("j", J, mul(app(u, app(e, "j")), app(A, app(f, "j"), w)))


def weighted(s, e, f, u, A, w):
    return app(s, weighted_terms(e, f, u, A, w))


def prove_scalars(b):
    c, x, u, k, d = "c", "x", "u", "k", "d"
    source = b["unique_differential"].at(c, x)
    laws = hyp(0, source.goal[3]).first()
    ray = differential.chart_ray(c, x)
    point = beta_args(ray, k, d).symm().then(laws.first().at(k, d))
    proof = point.generalize((k, V), (d, D)).both(laws.second())
    target = exists(u, COV, ["conj", scalar_jet(c, x, u), linear(u)])
    b.add("linear_scalar_jet", source.unpack("p", witness(target, "p", proof)).generalize(
        (c, COV), (x, V)))


def prove_pair(b):
    F, A, x, o, h, k, d, v, w = "F", "A", "x", "o", "h", "k", "d", "v", "w"
    data, base = has_slopes(h), eq(i(o), O)
    L = app(F, x, k)
    P = outward(L, d)
    curve = lam(d, D, app(A, advance(x, d, k), app(P, v), app(P, w)))
    value = abstract(vector_vars(k, v, w), app(h, curve))
    held = b["slope_at_origin"].at(h, o, curve).apply(hyp(1, data), hyp(0, base))
    same = b["edge_based"].at(o, L).apply(hyp(0, base))
    origin = beta(curve, o).then(congr(lambda p, a, c: app(A, p, a, c),
        b["advance_zero"].at(o, x, k).apply(hyp(0, base)), same.at(v), same.at(w)))
    point = beta(curve, d).symm().then(held.at(d),
        congr(lambda a, z: affine(a, z, d), origin, beta_args(value, k, v, w).symm()))
    proof = point.generalize((k, V), (d, D), *vector_vars(v, w))
    found = b.add("pair_derivative", proof.intro(data, base).generalize(
        *FIELD_POINT, (h, SLOPE), (o, D)))
    target = unique("U", PAIR_RATE, "W", lambda t: pair_jet(F, A, x, t))
    valid = found.at(F, A, x, h, o).apply(hyp(1, data), hyp(0, base))
    known = b["unique_pair_jet"].at(F, A, x, value).apply(valid)
    proved = witness(target, value, known)
    zero = b["covers"].at(O).apply(b["mul_zero"].at(O))
    b.add("covariant_pair_exists", b["slope_map"].unpack(h, zero.unpack(o, proved)).generalize(
        *FIELD_POINT))


def prove_scale(b):
    F, c, S, E, x, u, W, Y = (n for n, _ in PRODUCT)
    k, d, v, w = "k", "d", "v", "w"
    h, g = product(c, S, E), scalar_jet(c, x, u)
    source, dest = pair_jet(F, S, x, W), pair_jet(F, E, x, Y)
    P, y = outward(app(F, x, k), d), advance(x, d, k)
    value, slope = app(c, x), app(u, k)
    a, p = app(S, x, v, w), app(W, k, v, w)
    step = hyp(0, dest).at(k, d, v, w).symm().then(
        hyp(3, h).at(y, app(P, v), app(P, w)),
        congr(mul, hyp(2, g).at(k, d), hyp(1, source).at(k, d, v, w)),
        b["affine_product"].at(value, slope, a, p, d))
    comparison = b["slope_unique"].at(app(E, x, v, w), app(Y, k, v, w),
        mul(value, a), add(mul(slope, a), mul(value, p))).apply(step.generalize((d, D)))
    formula = b.add("covariant_product", comparison.generalize(*vector_vars(k, v, w)).intro(
        h, g, source, dest).generalize(*PRODUCT))

    s, e, f, j = "s", "e", "f", "j"
    q = weighted_terms(e, f, u, app(S, x), w)
    a, t = div_terms(e, f, W, w), div_terms(e, f, Y, w)
    at = formula.at(F, c, S, E, x, u, W, Y).apply(
        hyp(3, h), hyp(2, g), hyp(1, source), hyp(0, dest))
    # Here the coefficient is the scalar c(x), with no nilpotence requirement.
    point = beta(t, j).then(at.at(app(e, j), app(f, j), w),
        congr(lambda z, r: add(z, mul(value, r)), beta(q, j).symm(), beta(a, j).symm()),
        beta(combination(q, value, a), j).symm())
    linearity = linear(s)
    total = ext(j, point).under(lambda z: app(s, z)).then(hyp(4, linearity).at(q, value, a))
    b.add("divergence_product", total.generalize((w, V)).intro(
        linearity, h, g, source, dest).generalize(*BASIS_PAIR, *PRODUCT))


def develop(b):
    b.include(partial.book())
    b.include(trace_field.book())
    prove_scalars(b)
    prove_pair(b)
    prove_scale(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
