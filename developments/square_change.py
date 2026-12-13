"""Recover the transformation law of curvature from compatible transport squares.

The two coordinate squares may have different mixed velocities. Both routes
are compared by the same *varying* endpoint map. No transformation formula
for the curvature or its contractions is an input.
"""
import argparse
import json

from prooflib import Book, app, arr, assumptions, beta, eq, exists, forall, hyp, imp, lam
from . import isometry
from .fans import conjunction
from .infinitesimal import mixed
from .jets import beta_args
from .koszul import J, V, ext, signature, sub
from .metric import vector_vars
from .multilinear import part
from .observed import measures
from .ring import O, add, mul
from .sdg import D, i
from .summation import congr
from .trace import END, combination, linear
from .transport import GAMMA, NEARBY, RATE, observed, route

SURFACE = arr(D, D, V)
TRANSPORT = arr(D, D, END)
SIDES = (("d", D), ("h", D))
ROUTES = (("U", SURFACE), ("W", SURFACE), ("U1", SURFACE), ("W1", SURFACE))
SQUARE = (*ROUTES, ("P", END), ("T", TRANSPORT))
CORNERS = tuple(vector_vars("a", "b", "c", "r"))
PATH = (("G", GAMMA), ("K", NEARBY))
BOTH = (*PATH, ("C", RATE), ("G1", GAMMA), ("K1", NEARBY), ("C1", RATE), ("P", END))


def step(U, W, v):
    d, h = "d", "h"
    return forall(SIDES, eq(app(W, d, h), combination(app(U, d, h), mul(i(d), i(h)), v)))


def corner(P, T):
    o = "o"
    valid = forall(SIDES, linear(app(T, "d", "h"), True))
    return ["conj", valid, forall([(o, D)], imp(eq(i(o), O), eq(app(T, o, o), P)))]


def relates(U, W, U1, W1, P, T):
    def carries(a, b):
        return forall(SIDES, eq(app(b, "d", "h"), app(T, "d", "h", app(a, "d", "h"))))
    return conjunction([corner(P, T), carries(U, U1), carries(W, W1)])


def paths(G, K, a, b, c, r):
    d, h, j = "d", "h", "j"
    def path(v, w, p, q):
        return lam(d, D, lam(h, D, lam(j, J, route(G, K, v, w, c, r, p, q, j))))
    return path(a, b, d, h), path(b, a, h, d)


def compatible(G, K, G1, K1, P):
    a, b, c, r = "a", "b", "c", "r"
    # A mixed velocity is available on either side. This is local existence
    # for each pair of directions. Neither correction depends on r.
    lhs = paths(G, K, a, b, c, r)
    rhs = paths(G1, K1, app(P, a), app(P, b), "c1", app(P, r))
    rule = forall([(r, V)], relates(*lhs, *rhs, P, "T"))
    return forall(vector_vars(a, b), exists(c, V, exists("c1", V, exists("T", TRANSPORT, rule))))


def tensor(C, C1, P):
    a, b, r = "a", "b", "r"
    return forall(vector_vars(a, b, r), eq(
        app(C1, app(P, a), app(P, b), app(P, r)), app(P, app(C, a, b, r))))


def prove_steps(b):
    d, h, j, x, y = "d", "h", "j", "x", "y"
    U, W, U1, W1, P, T = (k for k, _ in SQUARE)
    step0 = step(U, W, x)
    def test(index, z):
        term = combination(app(U, d, h), mul(i(d), i(h)), z)
        return hyp(index, step(U, W, z)).at(d, h).under(
            lambda u: app(u, j)).then(beta(term, j))
    base = app(U, d, h, j)
    a, c = mixed(d, h, app(x, j)), mixed(d, h, app(y, j))
    swap = b["add_comm"]
    same = swap.at(a, base).then(test(1, x).symm(), test(0, y), swap.at(base, c))
    equal = b["cancel_right"].at(a, c, base).apply(same)
    result = b["mixed_unique"].at(app(x, j), app(y, j)).apply(equal.generalize(*SIDES))
    b.add("square_unique", ext(j, result).intro(
        step0, step(U, W, y)).generalize(*ROUTES[:2], *vector_vars(x, y)))

    o = "o"
    chart = corner(P, T)
    z = eq(i(o), O)
    f = lam("p", D, lam("q", D, app(T, "p", "q", x, j)))
    def at(p, q):
        return beta_args(f, p, q).under(lambda v: mixed(d, h, v))
    freeze = b["freeze_square"].at(o, f).apply(hyp(0, z)).at(d, h)
    fixed = hyp(1, chart).second().at(o).apply(hyp(0, z))
    point = at(d, h).symm().then(freeze, at(o, o), fixed.under(
        lambda u: mixed(d, h, app(u, x, j))))
    source = b["covers"].at(O).apply(b["mul_zero"].at(O))
    b.add("endpoint_freeze", source.unpack(o, point).generalize(
        (j, J), *SIDES).intro(chart).generalize(*SQUARE[4:], (x, V)))

    given = relates(U, W, U1, W1, P, T)
    link, data = hyp(1, given), hyp(0, step0)
    chart = part(link, 0)
    first, last = part(link, 1).at(d, h), part(link, 2).at(d, h)
    m = mul(i(d), i(h))
    before = combination(app(U1, d, h), m, app(T, d, h, x))
    after = combination(app(U1, d, h), m, app(P, x))
    at_j = b["endpoint_freeze"].at(P, T, x).apply(chart).at(j, d, h)
    coeff = beta(before, j).then(at_j.under(lambda t: add(app(U1, d, h, j), t)),
                                 beta(after, j).symm())
    flow = last.then(data.at(d, h).under(lambda u: app(T, d, h, u)),
        chart.first().at(d, h, app(U, d, h), m, x),
        first.symm().under(lambda u: combination(u, m, app(T, d, h, x))), ext(j, coeff))
    b.add("square_change", flow.generalize(*SIDES).intro(given, step0).generalize(
        *SQUARE, (x, V)))


def prove_routes(b):
    G, K, C, G1, K1, C1, P = (k for k, _ in BOTH)
    a, t, c, r, v, d, h, j = "a", "b", "c", "r", "v", "d", "h", "j"
    forward, backward = paths(G, K, a, t, c, r)
    # Beta conversion of the two routes exposes exactly the scalar
    # difference used by the internal curvature predicate.
    known = observed(G, K, a, t, c, r, v)
    def coord(u):
        partial = beta_args(u, d, h)
        return partial.under(lambda k: app(k, j)).then(beta(partial.goal[2], j))
    last = coord(backward)
    first = coord(forward)
    converted = congr(sub, last, first)
    delta = converted.then(hyp(0, known).at(j, d, h))
    p, q = app(backward, d, h, j), app(forward, d, h, j)
    recover = b["recover_change"].at(p, q, mixed(d, h, app(v, j))).apply(delta)
    total = combination(app(forward, d, h), mul(i(d), i(h)), v)
    read = ext(j, recover.then(beta(total, j).symm()))
    extract = b.add("read_square", read.generalize(*SIDES).intro(known).generalize(
        *PATH, *CORNERS, (v, V)))

    U, W, U1, W1, _, T = (k for k, _ in SQUARE)
    x, y = "x", "y"
    changed = b["square_change"].at(U, W, U1, W1, P, T, x)
    relation, left = changed.goal[1], changed.goal[2][1]
    right = step(U1, W1, y)
    answer = b["square_unique"].at(U1, W1, y, app(P, x)).apply(
        hyp(0, right), changed.apply(hyp(2, relation), hyp(1, left)))
    compare = b.add("compare_squares", answer.intro(relation, left, right).generalize(
        *SQUARE, *vector_vars(x, y)))

    c1 = "c1"
    laws = measures(G, K, C), measures(G1, K1, C1), compatible(G, K, G1, K1, P)
    actual, target, _ = assumptions(laws, 3)
    available = hyp(0, laws[-1]).at(a, t)
    some = hyp(0, available.goal[3])
    more = hyp(0, some.goal[3])
    witness = hyp(0, more.goal[3]).at(r)
    pa, pt, pr = (app(P, u) for u in (a, t, r))
    x, y = app(C, a, t, r), app(C1, pa, pt, pr)
    first = extract.at(G, K, a, t, c, r, x).apply(actual.at(a, t, c, r))
    second = extract.at(G1, K1, pa, pt, c1, pr, y).apply(target.at(pa, pt, c1, pr))
    transformed = paths(G1, K1, pa, pt, c1, pr)
    eqn = compare.at(forward, backward, *transformed, P, T, x, y).apply(witness, first, second)
    closed = available.unpack(c, some.unpack(c1, more.unpack(T, eqn.generalize((r, V)))))
    b.add("curvature_change", closed.generalize(*vector_vars(a, t)).intro(*laws).generalize(*BOTH))


def book():
    b = Book(signature()["axioms"])
    b.include(isometry.book())
    prove_steps(b)
    prove_routes(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
