"""Metric skew of measured curvature, by composing four parallel edges."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, exists, forall, hyp, lam, witness
from . import isometry, partial, transport as tr
from .connection import FIELD, along
from .isometry import CORNERS, METRICS, ROUTES, skew
from .jets import beta_args, signature
from .koszul import J, V, ext, sub
from .metric import PAIR, vector_vars
from .multilinear import multilinear
from .observed import measures
from .ring import O, add, mul
from .sdg import D, i
from .summation import congr
from .transport import RATE, advance, move
from .infinitesimal import mixed
from .trace import combination
from .vectors import ZERO

PAIRING = arr(V, PAIR)
BASE = (("F", FIELD), *vector_vars("x", "a", "b"))
PATH = (*BASE, ("U", ROUTES))
ENDPOINT = (("B", PAIRING), *vector_vars("x", "a", "b"), ("H", METRICS))


def edge(F, x, a, d, v):
    return move(v, d, app(F, x, a, v))


def two(F, x, a, b, d, e, v):
    return edge(F, advance(x, d, a), b, e, edge(F, x, a, d, v))


def bilinear(B):
    return forall(vector_vars("x"), multilinear(app(B, "x"), 2, False))


def parallel(B, F):
    x, a, v, w, d = "x", "a", "v", "w", "d"
    return forall([*vector_vars(x, a), (d, D), *vector_vars(v, w)], eq(
        app(B, advance(x, d, a), edge(F, x, a, d, v), edge(F, x, a, d, w)),
        app(B, x, v, w)))


def corner(B, x, a, b, H):
    return forall(CORNERS, eq(app(H, "d", "e"), app(
        B, advance(advance(x, "d", a), "e", b))))


def route(F, x, a, b, U):
    return forall([*CORNERS, ("v", V)], eq(app(U, "d", "e", "v"),
        two(F, x, a, b, "d", "e", "v")))


def reverse(W):
    return lam("d", D, lam("e", D, app(W, "e", "d")))


def metric_skew(B, C):
    return forall(vector_vars("a", "b"), skew(B, app(C, "a", "b")))


def prove_routes(bk):
    F, x, a, b, d, e, v, U = "F", "x", "a", "b", "d", "e", "v", "U"
    o, j, w, B, H = "o", "j", "w", "B", "H"
    path = lam(d, D, lam(e, D, lam(v, V, two(F, x, a, b, d, e, v))))
    definition = beta_args(path, d, e, v).generalize(*CORNERS, (v, V))
    bk.add("two_edge_map", witness(exists(U, ROUTES, route(F, x, a, b, U)),
        path, definition).generalize(*BASE))
    family = lam(d, D, lam(e, D, app(B, advance(advance(x, d, a), e, b))))
    bk.add("metric_at_corner", witness(exists(H, METRICS, corner(B, x, a, b, H)),
        family, beta_args(family, d, e).generalize(*CORNERS)).generalize(*ENDPOINT[:-1]))

    h = eq(i(o), O)
    start = beta(move(v, o, w), j)
    point = start.then(hyp(0, h).under(lambda z: sub(app(v, j), mul(z, app(w, j)))),
        bk["zero_mul"].at(app(w, j)).under(lambda z: sub(app(v, j), z)),
        bk["neg_zero"].under(lambda t: add(app(v, j), t)), bk["add_zero_right"].at(app(v, j)))
    still = bk.add("stationary_move", ext(j, point).intro(h).generalize(
        (o, D), *vector_vars(v, w)))
    first = edge(F, x, a, o, v)
    condition = route(F, x, a, b, U)
    fixed = hyp(0, condition).at(o, o, v).then(
        still.at(o, first, app(F, advance(x, o, a), b, first)).apply(hyp(1, h)),
        still.at(o, v, app(F, x, a, v)).apply(hyp(1, h)))
    bk.add("stationary_route", fixed.generalize((v, V)).intro(h, condition).generalize(
        (o, D), *PATH))
    both = beta_args(reverse(U), o, o).under(lambda t: app(t, v)).then(
        hyp(0, isometry.based(o, U)).at(v))
    bk.add("reverse_based", both.generalize((v, V)).intro(isometry.based(o, U)).generalize(
        (o, D), (U, ROUTES)))

    # Only the zero mixed velocity is needed to read metric symmetry.
    keep = beta(advance(b, d, ZERO), j).then(
        beta(ZERO, j).under(lambda t: add(app(b, j), mul(i(d), t))),
        bk["mul_zero"].at(i(d)).under(lambda t: add(app(b, j), t)),
        bk["add_zero_right"].at(app(b, j)))
    unchanged = bk.add("zero_velocity", ext(j, keep).generalize((d, D), (b, V)))
    f, K = app(F, x), along(F, x)
    start = hyp(0, condition).at(d, e, v).under(lambda z: app(z, j)).then(
        beta(two(F, x, a, b, d, e, v), j))
    endpoint = congr(lambda g, t: app(g, t, edge(F, x, a, d, v), j),
                     beta_args(K, a, d).symm(), unchanged.at(d, b).symm())
    point = start.then(congr(lambda l, r: sub(l, mul(i(e), r)),
        beta(edge(F, x, a, d, v), j), endpoint))
    assert point.goal[2] == tr.route(f, K, a, b, ZERO, v, d, e, j)
    bk.add("transport_coordinates", point.generalize(
        *CORNERS, (v, V), (j, J)).intro(condition).generalize(*PATH))


def prove_corner(bk):
    F, x, a, b, d, e, U, W = "F", "x", "a", "b", "d", "e", "U", "W"
    o, B, H, v, w = "o", "B", "H", "v", "w"
    h, field = corner(B, x, a, b, H), bilinear(B)
    center = hyp(0, h).at(o, o)
    zero = eq(i(o), O)
    here = bk["advance_zero"].at(o, x, a).apply(hyp(1, zero))
    there = bk["advance_zero"].at(o, advance(x, o, a), b).apply(hyp(1, zero))
    bk.add("corner_base", center.then(there.then(here).under(lambda z: app(B, z))).intro(
        zero, h).generalize((o, D), *ENDPOINT))
    value = hyp(0, h).at(d, e)
    point = value.symm().transport(lambda z: multilinear(z, 2, False),
        hyp(1, field).at(advance(advance(x, d, a), e, b)))
    bk.add("corner_bilinear", point.generalize(*CORNERS).intro(field, h).generalize(*ENDPOINT))

    first = route(F, x, a, b, U)
    isometric = parallel(B, F)
    y = advance(x, d, a)
    law = hyp(1, isometric)
    apply = hyp(0, first).at(d, e)
    across = congr(lambda u, t: app(B, advance(y, e, b), u, t), apply.at(v), apply.at(w))
    corrected = across.then(law.at(y, b, e, edge(F, x, a, d, v), edge(F, x, a, d, w)),
                            law.at(x, a, d, v, w))
    equal = bk.add("two_edge_isometry", corrected.generalize(
        *CORNERS, *vector_vars(v, w)).intro(isometric, first).generalize((B, PAIRING), *PATH))
    other = route(F, x, b, a, W)
    flip = beta_args(reverse(W), d, e)
    switch = bk["advance_commutes"].at(x, a, b, d, e).under(lambda t: app(B, t))
    agree = hyp(2, h).at(d, e)
    same = congr(lambda g, t: app(g, app(t, v), app(t, w)), agree.then(switch), flip).then(
        equal.at(B, F, x, b, a, W).apply(hyp(3, isometric), hyp(0, other)).at(e, d, v, w),
        equal.at(B, F, x, a, b, U).apply(hyp(3, isometric), hyp(1, first)).at(d, e, v, w).symm(),
        agree.symm().under(lambda g: app(g, app(U, d, e, v), app(U, d, e, w))))
    bk.add("isometries_agree", same.generalize(*CORNERS, *vector_vars(v, w)).intro(
        isometric, h, first, other).generalize((B, PAIRING), *PATH, (W, ROUTES), (H, METRICS)))


def prove_observation(bk):
    F, x, a, b, d, e, U, W = "F", "x", "a", "b", "d", "e", "U", "W"
    C, v, j = "C", "v", "j"
    spec = measures(app(F, x), along(F, x), C)
    first, second = route(F, x, a, b, U), route(F, x, b, a, W)
    read = bk["transport_coordinates"]
    forward = read.at(F, x, a, b, U).apply(hyp(1, first)).at(d, e, v, j)
    backward = beta_args(reverse(W), d, e).under(lambda t: app(t, v, j)).then(
        read.at(F, x, b, a, W).apply(hyp(0, second)).at(e, d, v, j))
    obs = hyp(2, spec).at(a, b, ZERO, v, j, d, e)
    same = congr(sub, backward, forward).then(obs)
    p, q = app(reverse(W), d, e, v, j), app(U, d, e, v, j)
    retained = mixed(d, e, app(C, a, b, v, j))
    point = bk["recover_change"].at(p, q, retained).apply(same)
    value = combination(app(U, d, e, v), mul(i(d), i(e)), app(C, a, b, v))
    diff = ext(j, point.then(beta(value, j).symm()))
    bk.add("route_displacement", diff.generalize(*CORNERS, (v, V)).intro(
        spec, first, second).generalize(*PATH, (W, ROUTES), (C, RATE)))


def prove_skew(bk):
    F, x, a, b, B, H, U, W = "F", "x", "a", "b", "B", "H", "U", "W"
    C, o = "C", "o"
    h, g, s = bilinear(B), parallel(B, F), measures(app(F, x), along(F, x), C)
    z, c = eq(i(o), O), corner(B, x, a, b, H)
    p, q = route(F, x, a, b, U), route(F, x, b, a, W)
    start, family, fwd, back = hyp(3, z), hyp(2, c), hyp(1, p), hyp(0, q)
    based = bk["stationary_route"]
    first = based.at(o, F, x, a, b, U).apply(start, fwd)
    second = based.at(o, F, x, b, a, W).apply(start, back)
    other = bk["reverse_based"].at(o, W).apply(second)
    both = bk["corner_bilinear"].at(B, x, a, b, H).apply(hyp(6, h), family)
    same = bk["isometries_agree"].at(B, F, x, a, b, U, W, H).apply(
        hyp(5, g), family, fwd, back)
    move_by = bk["route_displacement"].at(F, x, a, b, U, W, C).apply(hyp(4, s), fwd, back)
    found = bk["skew_from_square"].at(o, H, U, reverse(W), app(C, a, b)).apply(
        start, first, other, both, same, move_by)
    base = bk["corner_base"].at(o, B, x, a, b, H).apply(start, family)
    result = base.transport(lambda t: skew(t, app(C, a, b)), found)
    scope = ((B, PAIRING), *BASE, (C, RATE), (o, D), (H, METRICS), (U, ROUTES), (W, ROUTES))
    local = bk.add("skew_from_routes", result.intro(h, g, s, z, c, p, q).generalize(*scope))
    zero = bk["covers"].at(O).apply(bk["mul_zero"].at(O))
    left, right = (bk["two_edge_map"].at(F, x, u, v) for u, v in ((a, b), (b, a)))
    chosen = local.at(B, F, x, a, b, C, o, H, U, W).apply(
        hyp(6, h), hyp(5, g), hyp(4, s), start, family, fwd, back)
    metric = bk["metric_at_corner"].at(B, x, a, b)
    close = zero.unpack(o, metric.unpack(H, left.unpack(U, right.unpack(W, chosen))))
    bk.add("curvature_skew_adjoint", close.generalize((a, V), (b, V)).intro(h, g, s).generalize(
        (B, PAIRING), (F, FIELD), (x, V), (C, RATE)))


def develop(b):
    partial.develop(b)
    isometry.prove_changes(b)
    isometry.prove_square(b)
    prove_routes(b)
    prove_corner(b)
    prove_observation(b)
    prove_skew(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
