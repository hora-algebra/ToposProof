"""Higher derivatives and the variation of curvature on a coordinate chart."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, exists, forall, hyp, lam, witness
from . import bianchi, connection, directions, partial, transport
from .bianchi import seed
from .connection import FIELD, along, field_bilinear
from .jets import beta_args, signature
from .koszul import J, V, ext, sub
from .metric import vector_vars
from .partial import DIFF
from .ring import R, add, mul, vars_r
from .sdg import D, affine, i
from .second import RATE2, dseed
from .summation import congr
from .tensorial import formula
from .transport import RATE, advance
from .observed import measures

TENSOR = arr(V, RATE)
NEXT = arr(V, RATE2)
SCOPE = (("F", FIELD), ("P", TENSOR), ("Z", NEXT))
COMPONENT = (*vector_vars("x", "k"), ("d", D), *vector_vars("a", "b", "r"), ("j", J))


def abstract(vs, value):
    for name, typ in reversed(vs):
        value = lam(name, typ, value)
    return value


def tensor_type(n, scalar):
    return arr(*([V] * n), R if scalar else V)


def slots(n, scalar=False):
    if not 0 <= n <= 3:
        raise ValueError("expected at most three slots")
    vs = vector_vars(*("a", "b", "r")[3 - n:])
    return tuple(vs) if scalar else (*vs, ("j", J))


def field_jet(F, P, n, scalar=False):
    args = slots(n, scalar)
    xs = [v for v, _ in args]
    x, k, d = "x", "k", "d"
    return forall([*vector_vars(x, k), (d, D), *args], eq(
        app(F, advance(x, d, k), *xs),
        affine(app(F, x, *xs), app(P, x, k, *xs), d)))


def curvature_field(F, C):
    return forall(vector_vars("x"), measures(app(F, "x"), along(F, "x"), app(C, "x")))


def calculated(F, P, C):
    return forall(vector_vars("x"), formula(app(F, "x"), app(P, "x"), app(C, "x")))


def prove_jet(bk, name, n, scalar=False):
    """Take componentwise partials. The expansion determines the entire field."""
    L, F, P, Q, x, k, d = "L", "F", "P", "Q", "x", "k", "d"
    args = slots(n, scalar)
    xs = [v for v, _ in args]
    source, target = tensor_type(n + 1, scalar), tensor_type(n + 2, scalar)
    ray = lam("z", V, app(F, "z", *xs))
    body = app(L, k, ray, x)
    value = abstract((*vector_vars(x, k), *args), body)
    selected = bk["coordinate_operator"]
    law = hyp(0, selected.goal[3]).first()
    start = beta(ray, advance(x, d, k)).symm().then(law.at(k, ray, x, d))
    point = start.then(congr(lambda a, u: affine(a, u, d),
        beta(ray, x), beta_args(value, x, k, *xs).symm()))
    holds = point.generalize(*vector_vars(x, k), (d, D), *args)
    found = witness(exists(P, target, field_jet(F, P, n, scalar)), value, holds)
    bk.add(name + "_exists", selected.unpack(L, found).generalize((F, source)))
    h, g = (field_jet(F, K, n, scalar) for K in (P, Q))
    same = hyp(0, g).at(x, k, d, *xs).symm().then(hyp(1, h).at(x, k, d, *xs))
    base = app(F, x, *xs)
    only = bk["slope_unique"].at(base, app(Q, x, k, *xs), base, app(P, x, k, *xs)).apply(
        same.generalize((d, D)))
    for v in reversed((x, k, *xs)):
        only = ext(v, only)
    bk.add(name + "_unique", only.intro(h, g).generalize((F, source), (P, target), (Q, target)))


def prove_hessian(bk):
    F, P, Z, x, k, a, b, r, j, d, e = "F", "P", "Z", "x", "k", "a", "b", "r", "j", "d", "e"
    first, second = field_jet(F, P, 2), field_jet(P, Z, 3)
    args = (*vector_vars(x, k, a, b, r), (j, J))
    f, p = hyp(1, first), hyp(0, second)
    point = f.at(advance(x, d, k), a, e, b, r, j).then(
        congr(lambda u, w: affine(u, w, e), f.at(x, k, d, b, r, j), p.at(x, k, d, a, b, r, j)))
    opened = bk.add("connection_cell", point.generalize(
        *args, (d, D), (e, D)).intro(first, second).generalize(*SCOPE))
    cells = opened.at(F, P, Z).apply(f, p)
    same = cells.at(x, k, a, b, r, j, d, e).symm().then(
        bk["advance_commutes"].at(x, k, a, d, e).under(lambda t: app(F, t, b, r, j)),
        cells.at(x, a, k, b, r, j, e, d))
    read = bk["cell_unique"].at(app(F, x, b, r, j), app(P, x, k, b, r, j),
        app(P, x, a, b, r, j), app(Z, x, k, a, b, r, j), app(Z, x, a, k, b, r, j))
    answer = ext(j, read.apply(same.generalize((d, D), (e, D))))
    bk.add("hessian_symmetric", answer.generalize(*args[:-1]).intro(
        first, second).generalize(*SCOPE))


def prove_measured(bk):
    F, P, C, x, k, b, r, j, d = "F", "P", "C", "x", "k", "b", "r", "j", "d"
    K = along(F, x)
    h = field_jet(F, P, 2)
    start = beta_args(K, k, d).under(lambda t: app(t, b, r, j))
    step = start.then(hyp(0, h).at(x, k, d, b, r, j))
    at = bk.add("jet_along", step.generalize((k, V), (d, D), *vector_vars(b, r), (j, J)).intro(
        h).generalize(("F", FIELD), ("P", TENSOR), (x, V)))
    field, obs = field_bilinear(F), curvature_field(F, C)
    jet = at.at(F, P, x).apply(hyp(1, h))
    linear = bk["field_bilinear"].at(F, x).apply(hyp(2, field))
    point = bk["observed_formula"].at(app(F, x), app(P, x), K, app(C, x)).apply(
        jet, linear, hyp(0, obs).at(x))
    bk.add("curvature_coefficients", point.generalize((x, V)).intro(
        field, h, obs).generalize(("F", FIELD), ("P", TENSOR), ("C", TENSOR)))


def prove_action(bk):
    F, P, x, k, d, a, b, r, j = "F", "P", "x", "k", "d", "a", "b", "r", "j"
    y = advance(x, d, k)
    G, N = app(F, x), app(P, x, k)
    v, w = app(G, b, r), app(N, b, r)
    field, h = field_bilinear(F), field_jet(F, P, 2)
    jet = hyp(0, h).at(x, k, d)
    shifted = ext(j, jet.at(b, r, j).then(beta(advance(v, d, w), j).symm()))
    move = hyp(1, field).at(y).second().at(a, v, i(d), w)
    expression = shifted.under(lambda z: app(F, y, a, z, j)).then(
        move.under(lambda t: app(t, j)), beta(move.goal[2], j))
    fixed = jet.at(a, w, j).under(lambda t: mul(i(d), t)).then(
        bk["affine_fixed"].at(d, app(G, a, w, j), app(N, a, w, j)))
    z, t, u = app(G, a, v, j), app(N, a, v, j), app(G, a, w, j)
    # Bilinearity at the new point is essential for the varying inner argument.
    point = expression.then(congr(add, jet.at(a, v, j), fixed),
        bk["add_assoc"].at(z, mul(i(d), t), mul(i(d), u)),
        bk["dist"].at(i(d), t, u).symm().under(lambda c: add(z, c)))
    bk.add("nested_variation", point.generalize(*COMPONENT).intro(
        field, h).generalize(*SCOPE[:2]))


def prove_seed(bk):
    F, P, Z = "F", "P", "Z"
    x, k, d, a, b, r, j = "x", "k", "d", "a", "b", "r", "j"
    field, h, g = field_bilinear(F), field_jet(F, P, 2), field_jet(P, Z, 3)
    shifted = bk["nested_variation"].at(F, P).apply(hyp(2, field), hyp(1, h))
    pair = congr(add, hyp(0, g).at(x, k, d, a, b, r, j), shifted.at(x, k, d, a, b, r, j))
    G, N = app(F, x), app(P, x)
    p, q = app(N, a, b, r, j), app(Z, x, k, a, b, r, j)
    v, w = app(G, b, r), app(N, k, b, r)
    z, t, u = app(G, a, v, j), app(N, k, a, v, j), app(G, a, w, j)
    read = pair.then(bk["affine_sum"].at(p, q, z, add(t, u), d),
        bk["add_assoc"].at(q, t, u).symm().under(lambda s: affine(add(p, z), s, d)))
    bk.add("seed_variation", read.generalize(*COMPONENT).intro(
        field, h, g).generalize(*SCOPE))


def prove_subtract(bk):
    a, u, c, w, d = "a", "u", "c", "w", "d"
    point = bk["difference_pair"].at(a, mul(i(d), u), c, mul(i(d), w)).then(
        bk["mul_sub"].at(i(d), u, w).symm().under(lambda z: add(sub(a, c), z)))
    bk.add("affine_sub", point.generalize(*vars_r(a, u, c, w), (d, D)))


def prove_derivative(bk):
    F, P, Z, C, Y = "F", "P", "Z", "C", "Y"
    x, k, d, a, b, r, j = "x", "k", "d", "a", "b", "r", "j"
    field, h, g = field_bilinear(F), field_jet(F, P, 2), field_jet(P, Z, 3)
    spec, rate = calculated(F, P, C), field_jet(C, Y, 3)
    scope = (*SCOPE, (C, TENSOR), (Y, NEXT))
    y = advance(x, d, k)
    values = bk["seed_variation"].at(F, P, Z).apply(
        hyp(4, field), hyp(3, h), hyp(2, g)).at(x, k, d)
    known = bk["seed_difference"].at(app(F, y), app(P, y), app(C, y)).apply(hyp(1, spec).at(y))
    G, N, H = app(F, x), app(P, x), app(Z, x)
    def parts(a, b):
        return seed(G, N, a, b, r, j), dseed(G, N, H, k, a, b, r, j)

    v, p = parts(a, b)
    w, q = parts(b, a)
    same = hyp(0, rate).at(x, k, d, a, b, r, j).symm().then(
        known.at(a, b, r, j), congr(sub, values.at(a, b, r, j), values.at(b, a, r, j)),
        bk["affine_sub"].at(v, p, w, q, d))
    fixed = bk["slope_unique"].at(app(C, x, a, b, r, j), app(Y, x, k, a, b, r, j),
        sub(v, w), sub(p, q)).apply(same.generalize((d, D)))
    args = (*vector_vars(x, k, a, b, r), (j, J))
    bk.add("curvature_derivative", fixed.generalize(*args).intro(
        field, h, g, spec, rate).generalize(*scope))


def develop(b):
    partial.develop(b)
    transport.prove_routes(b)
    transport.prove_along(b)
    transport.prove_square(b)
    transport.prove_measurement(b)
    directions.prove_rate(b)
    directions.prove_shifts(b)
    connection.prove_field(b)
    bianchi.prove_telescope(b)
    bianchi.prove_first(b)
    bianchi.prove_measured(b)
    prove_jet(b, "connection_derivative", 2)
    prove_jet(b, "tensor_derivative", 3)
    prove_hessian(b)
    prove_measured(b)
    prove_action(b)
    prove_seed(b)
    prove_subtract(b)
    prove_derivative(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
