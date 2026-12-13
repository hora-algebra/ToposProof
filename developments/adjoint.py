"""Differentiating metric skew by pulling along an isometric edge."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam
from . import carried, holonomy, parallel as pa
from .carried import variation
from .connection import FIELD
from .holonomy import PAIRING, bilinear, metric_skew, parallel
from .identities import DERIVATIVE, FIELDS, correction, covariant_field
from .isometry import skew
from .jets import signature
from .koszul import V
from .metric import PAIR, vector_vars
from .multilinear import multilinear
from .parallel import outward
from .ring import O, add, mul
from .sdg import D, LINE, affine, i
from .summation import congr
from .trace import END
from .transport import advance
from .variation import NEXT, curvature_field, field_jet

BASE = (("B", PAIR), ("H", PAIR), ("P", END), ("d", D))
COMPARE = (*BASE, ("A", END), ("N", END), ("T", END))
RAY = (("B", PAIRING), ("F", FIELD), *vector_vars("x", "k"))
METRIC = (("B", PAIRING), *FIELDS, ("T", NEXT))


def preserves(B, H, P):
    return forall(vector_vars("v", "w"), eq(
        app(H, app(P, "v"), app(P, "w")), app(B, "v", "w")))


def compare(P, d, A, N, T):
    return forall(vector_vars("v"), eq(app(N, app(P, "v")),
        advance(app(P, app(A, "v")), d, app(T, "v"))))


def coefficient(H, P, T, v, w):
    return add(app(H, app(T, v), app(P, w)), app(H, app(P, v), app(T, w)))


def trilinear(C):
    return forall(vector_vars("x"), multilinear(app(C, "x"), 3))


def adjoint(B, C):
    return forall(vector_vars("x"), metric_skew(app(B, "x"), app(C, "x")))


def transported(F, C, T):
    x, k, d = "x", "k", "d"
    return forall([*vector_vars(x, k), (d, D)], variation(
        outward(app(F, x, k), d), d, app(C, x), app(C, advance(x, d, k)), app(T, x, k)))


def prove_compare(bk):
    B, H, P, d, A, N, T = "B", "H", "P", "d", "A", "N", "T"
    v, w = "v", "w"
    h, g = multilinear(H, 2, False), preserves(B, H, P)
    left, right, rate = skew(B, A), skew(H, N), compare(P, d, A, N, T)
    U = lambda t: app(P, app(A, t))
    first = hyp(0, rate).at(v).under(lambda t: app(H, t, app(P, w))).then(
        hyp(4, h).first().at(app(P, w), U(v), i(d), app(T, v)),
        hyp(3, g).at(app(A, v), w).under(lambda t: affine(t, app(H, app(T, v), app(P, w)), d)))
    last = hyp(0, rate).at(w).under(lambda t: app(H, app(P, v), t)).then(
        hyp(4, h).second().at(app(P, v), U(w), i(d), app(T, w)),
        hyp(3, g).at(v, app(A, w)).under(lambda t: affine(t, app(H, app(P, v), app(T, w)), d)))
    z = coefficient(H, P, T, v, w)
    answer = hyp(1, right).at(app(P, v), app(P, w)).symm().then(
        congr(add, first, last), bk["affine_sum"].at(
            app(B, app(A, v), w), app(H, app(T, v), app(P, w)),
            app(B, v, app(A, w)), app(H, app(P, v), app(T, w)), d),
        hyp(2, left).at(v, w).under(lambda t: affine(t, z, d)), bk["add_zero"].at(mul(i(d), z)))
    bk.add("first_order_skew", answer.symm().generalize(*vector_vars(v, w)).intro(
        h, g, left, right, rate).generalize(*COMPARE))

    o, f = "o", "f"
    base = eq(i(o), O)
    premise = forall([(d, D)], eq(mul(i(d), app(f, d)), O))
    zero = bk["freeze"].at(o, f).apply(hyp(1, base)).at(d).symm().then(
        hyp(0, premise).at(d), bk["mul_zero"].at(i(d)).symm())
    read = bk["coefficient_unique"].at(app(f, o), O).apply(zero.generalize((d, D)))
    bk.add("read_vanishing", read.intro(base, premise).generalize((o, D), (f, LINE)))


def prove_parallel(bk):
    B, F, x, k, v, w, d, o = "B", "F", "x", "k", "v", "w", "d", "o"
    isometric = parallel(B, F)
    G, H = app(F, x, k), app(B, advance(x, d, k))
    P = outward(G, d)
    change = congr(lambda a, c: app(H, a, c), beta(P, v), beta(P, w))
    point = change.then(hyp(0, isometric).at(x, k, d, v, w))
    bk.add("edge_isometry", point.generalize(*vector_vars(v, w)).intro(isometric).generalize(
        *RAY, (d, D)))
    base = eq(i(o), O)
    point = beta(outward("L", o), v).then(
        bk["stationary_move"].at(o, v, app("L", v)).apply(hyp(0, base)))
    bk.add("edge_based", point.generalize((v, V)).intro(base).generalize((o, D), ("L", END)))


def prove_transport(bk):
    F, C, Y, T, x, k, d = "F", "C", "Y", "T", "x", "k", "d"
    y = advance(x, d, k)
    h, g, p = trilinear(C), field_jet(C, Y, 3), correction(F, C, Y, T)
    smooth = hyp(2, h).at(y)
    point = bk["carried_curvature"].at(app(F, x, k), d, app(C, x), app(C, y),
        app(Y, x, k), app(T, x, k)).apply(smooth, hyp(1, g).at(x, k, d), hyp(0, p).at(x, k))
    along = bk.add("covariant_along_edge", point.generalize(*vector_vars(x, k), (d, D)).intro(
        h, g, p).generalize(*DERIVATIVE))
    given = covariant_field(F, C, T)
    data = hyp(0, given[3])
    result = along.at(F, C, Y, T).apply(hyp(2, h), data.first(), data.second())
    bk.add("transported_derivative", hyp(0, given).unpack(Y, result).intro(
        h, given).generalize(*FIELDS, (T, NEXT)))


def prove_skew(bk):
    B, F, C, T, x, k, d, o = "B", "F", "C", "T", "x", "k", "d", "o"
    a, b, v, w = "a", "b", "v", "w"
    h, g, s, u = bilinear(B), parallel(B, F), adjoint(B, C), transported(F, C, T)
    L = app(F, x, k)
    P, y = outward(L, d), advance(x, d, k)
    H, A, N = app(B, y), app(C, x, a, b), app(C, y, app(P, a), app(P, b))
    S = app(T, x, k, a, b)
    narrow = hyp(0, u).at(x, k, d, a, b)
    motion = bk["edge_isometry"].at(B, F, x, k, d).apply(hyp(2, g))
    near = bk["first_order_skew"].at(app(B, x), H, P, d, A, N, S).apply(
        hyp(3, h).at(y), motion, hyp(1, s).at(x, a, b),
        hyp(1, s).at(y, app(P, a), app(P, b)), narrow)
    curve = lam(d, D, coefficient(H, P, S, v, w))
    q = beta(curve, d).under(lambda z: mul(i(d), z)).then(near.at(v, w))
    args = vector_vars(x, k, a, b, v, w)
    vanishes = bk.add("skew_on_edge", q.generalize(*args, (d, D)).intro(h, g, s, u).generalize(
        *METRIC))

    vanish = vanishes.at(B, F, C, T).apply(hyp(4, h), hyp(3, g), hyp(2, s), hyp(1, u))
    origin = hyp(0, eq(i(o), O))
    value = bk["read_vanishing"].at(o, curve).apply(origin, vanish.at(x, k, a, b, v, w))
    based = bk["edge_based"].at(o, L).apply(origin)
    base = bk["advance_zero"].at(o, x, k).apply(origin)
    here = beta(curve, o).then(congr(
        lambda z, p, r: add(app(B, z, app(S, v), r), app(B, z, p, app(S, w))),
        base, based.at(v), based.at(w)))
    zero = bk["covers"].at(O).apply(bk["mul_zero"].at(O))
    answer = zero.unpack(o, here.symm().then(value))
    bk.add("propagate_adjoint", answer.generalize(*args).intro(h, g, s, u).generalize(*METRIC))


def prove_field(bk):
    B, F, C, T, x = "B", "F", "C", "T", "x"
    h, g = bilinear(B), parallel(B, F)
    linear, observed, given = trilinear(C), curvature_field(F, C), covariant_field(F, C, T)
    data = bk["curvature_skew_adjoint"].at(B, F, x, app(C, x)).apply(
        hyp(2, h), hyp(1, g), hyp(0, observed).at(x))
    law = bk.add("curvature_adjoint_field", data.generalize((x, V)).intro(
        h, g, observed).generalize(*METRIC[:-1]))
    skew = law.at(B, F, C).apply(hyp(4, h), hyp(3, g), hyp(1, observed))
    travel = bk["transported_derivative"].at(F, C, T).apply(hyp(2, linear), hyp(0, given))
    result = bk["propagate_adjoint"].at(B, F, C, T).apply(hyp(4, h), hyp(3, g), skew, travel)
    bk.add("derivative_skew_adjoint", result.intro(h, g, linear, observed, given).generalize(*METRIC))


def develop(b):
    holonomy.develop(b)
    pa.prove_scalar(b)
    pa.prove_step(b)
    carried.prove_output(b)
    carried.prove_inputs(b)
    carried.prove_variation(b)
    prove_compare(b)
    prove_parallel(b)
    prove_transport(b)
    prove_skew(b)
    prove_field(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
