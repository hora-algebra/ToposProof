"""Bilinear extension and uniqueness from an array of coordinate vectors."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, imp, lam, witness
from . import algebra
from .contraction import projections
from .jets import beta_args
from .koszul import CONNECTION, J, V, ext, signature, slots
from .metric import SUM, vector_vars
from .multilinear import multilinear
from .ring import R, add, mul
from .summation import congr
from .trace import (BASIS, COV, END, combination, compose, frame, linear, prove_composite,
                    resolution)
from .transport import GAMMA

SCALARS = (("x", V), ("k", R), ("y", V))


def products(x, y):
    return lam("n", J, mul(app(x, "n"), app(y, "n")))


def dot(s, x, y):
    return app(s, products(x, y))


def kronecker(s, e):
    return forall([("i", J), ("v", V)], eq(dot(s, app(e, "i"), "v"), app("v", "i")))


def standard(s, e):
    return ["conj", kronecker(s, e), frame(s, e, projections())]


def row(C, i, j):
    return lam("col", J, app(C, i, "col", j))


def partial(s, C, v, j):
    return lam("row", J, dot(s, v, row(C, "row", j)))


def extension(s, C):
    return lam("u", V, lam("v", V, lam("j", J, dot(
        s, "u", partial(s, C, "v", "j")))))


def restrict(e, G):
    return lam("i", J, lam("j", J, app(G, app(e, "i"), app(e, "j"))))


def represents(e, C, G):
    return ["conj", multilinear(G, 2), eq(restrict(e, G), C)]


def prove_dot(b):
    s, x, y, i, k, v = "s", "x", "y", "i", "k", "v"
    u, w = combination(x, k, y), app(v, i)
    z, t = app(x, i), app(y, i)
    h = linear(s)
    for pos, name in enumerate(("dot_left", "dot_right")):
        def p(x):
            return products(v, x) if pos else products(x, v)

        if pos:
            step = beta(u, i).under(lambda a: mul(w, a)).then(
                b["dist"].at(w, z, mul(k, t)),
                b["swap_factor"].at(w, k, t).under(lambda a: add(mul(w, z), a)))
        else:
            step = beta(u, i).under(lambda a: mul(a, w)).then(
                b["dist_right"].at(z, mul(k, t), w),
                b["mul_assoc"].at(k, t, w).under(lambda a: add(mul(z, w), a)))
        point = beta(p(u), i).then(
            step, congr(lambda a, c: add(a, mul(k, c)), beta(p(x), i).symm(), beta(p(y), i).symm()),
            beta(combination(p(x), k, p(y)), i).symm())
        folded = ext(i, point).under(lambda z: app(s, z)).then(hyp(0, h).at(p(x), k, p(y)))
        b.add(name, folded.generalize((v, V), *SCALARS).intro(h).generalize((s, SUM)))


def prove_extension(b):
    s, C, e, j, i = "s", "C", "e", "j", "i"
    H = extension(s, C)
    h = linear(s)
    x, y, k, w = "x", "y", "k", "w"
    z = combination(x, k, y)
    for pos, name in enumerate(("extension_left", "extension_right")):
        def at(v):
            return app(H, w, v) if pos else app(H, v, w)

        def evaluate(v):
            return beta_args(H, w, v, j) if pos else beta_args(H, v, w, j)

        left = b["dot_left"].at(s).apply(hyp(0, h))
        if pos == 0:
            middle = left.at(partial(s, C, w, j), x, k, y)
        else:
            def col(v):
                return partial(s, C, v, j)
            step = beta(col(z), i).then(
                left.at(row(C, i, j), x, k, y),
                congr(lambda u, v: add(u, mul(k, v)), beta(col(x), i).symm(), beta(col(y), i).symm()),
                beta(combination(col(x), k, col(y)), i).symm())
            middle = ext(i, step).under(lambda a: dot(s, w, a)).then(
                b["dot_right"].at(s).apply(hyp(0, h)).at(w, col(x), k, col(y)))
        point = evaluate(z).then(middle, congr(lambda u, v: add(u, mul(k, v)),
            evaluate(x).symm(), evaluate(y).symm()), beta(combination(at(x), k, at(y)), j).symm())
        b.add(name, ext(j, point).generalize((w, V), *SCALARS).intro(h).generalize(
            (s, SUM), (C, CONNECTION)))

    both = b["extension_left"].at(s, C).apply(hyp(0, h)).both(
        b["extension_right"].at(s, C).apply(hyp(0, h)))
    b.add("extension_bilinear", both.intro(h).generalize((s, SUM), (C, CONNECTION)))
    p = "p"
    delta = kronecker(s, e)
    ei, ep = app(e, i), app(e, p)
    a = partial(s, C, ep, j)
    recover = beta_args(restrict(e, H), i, p).under(lambda z: app(z, j)).then(
        beta_args(H, ei, ep, j), hyp(0, delta).at(i, a), beta(a, i),
        hyp(0, delta).at(p, row(C, i, j)), beta(row(C, i, j), p))
    b.add("extension_restrict", ext(i, ext(p, ext(j, recover))).intro(delta).generalize(
        (s, SUM), (e, BASIS), (C, CONNECTION)))


def prove_resolution(b):
    s, e, f, g, j, x, k, y, v = "s", "e", "f", "g", "j", "x", "k", "y", "v"
    q = projections()
    dual, l, r = frame(s, e, q), linear(f), linear(g)
    same = forall(slots("i"), eq(app(f, app(e, "i")), app(g, app(e, "i"))))
    system = hyp(3, dual).second()
    left = system.at(f).apply(hyp(2, l)).at(v)
    right = system.at(g).apply(hyp(1, r)).at(v)
    lhs, rhs = resolution(e, q, f, v), resolution(e, q, g, v)
    step = beta(lhs, j).then(hyp(0, same).at(j).under(
        lambda z: mul(app(q, j, v), z)), beta(rhs, j).symm())
    together = left.then(ext(j, step).under(lambda z: app(s, z)), right.symm())
    scalar = b.add("form_determined", ext(v, together).intro(dual, l, r, same).generalize(
        (s, SUM), (e, BASIS), (f, COV), (g, COV)))

    l, r = linear(f, True), linear(g, True)
    a, z = compose(app(q, j), f), compose(app(q, j), g)
    duality = hyp(3, dual)
    qj = duality.first().at(j)
    first = b["compose_linear"].at(app(q, j), f).apply(qj, hyp(2, l))
    second = b["compose_linear"].at(app(q, j), g).apply(qj, hyp(1, r))
    ex = app(e, x)
    values = beta(a, ex).then(hyp(0, same).at(x).under(lambda v: app(q, j, v)), beta(z, ex).symm())
    scalar_eq = scalar.at(s, e, a, z).apply(
        duality, first, second, values.generalize((x, J)))
    point = beta_args(q, j, app(f, v)).symm().then(beta(a, v).symm(),
        scalar_eq.under(lambda t: app(t, v)), beta(z, v), beta_args(q, j, app(g, v)))
    b.add("map_determined", ext(v, ext(j, point)).intro(dual, l, r, same).generalize(
        (s, SUM), (e, BASIS), (f, END), (g, END)))

    G, w = "G", "w"
    h = multilinear(G, 2)
    fixed = lam("u", V, app(G, "u", w))
    step = beta(fixed, combination(x, k, y)).then(
        hyp(0, h).first().at(w, x, k, y),
        congr(lambda a, z: combination(a, k, z), beta(fixed, x).symm(), beta(fixed, y).symm()))
    b.add("left_argument", step.generalize(*SCALARS).generalize((w, V)).intro(h).generalize(
        (G, GAMMA)))


def prove_unique(b):
    s, e, G, H, i, j, v, w = "s", "e", "G", "H", "i", "j", "v", "w"
    dual = frame(s, e, projections())
    l, r = multilinear(G, 2), multilinear(H, 2)
    same = eq(restrict(e, G), restrict(e, H))
    guard = (dual, l, r, same)
    scope = ((s, SUM), (e, BASIS), (G, GAMMA), (H, GAMMA))
    ei = app(e, i)
    eqn = beta_args(restrict(e, G), i, j).symm().then(
        hyp(0, same).under(lambda t: app(t, i, j)), beta_args(restrict(e, H), i, j))
    point = b["map_determined"].at(s, e, app(G, ei), app(H, ei)).apply(
        hyp(3, dual), hyp(2, l).second().at(ei), hyp(1, r).second().at(ei), eqn.generalize((j, J)))
    rows = b.add("rows_determined", point.generalize((i, J)).intro(*guard).generalize(*scope))
    f, g = [lam("u", V, app(t, "u", w)) for t in (G, H)]
    previous = rows.at(s, e, G, H).apply(*(hyp(3-n, h) for n, h in enumerate(guard))).at(i)
    agree = beta(f, ei).then(previous.under(lambda t: app(t, w)), beta(g, ei).symm())
    op = b["left_argument"]
    edges = b["map_determined"].at(s, e, f, g).apply(hyp(3, dual),
        op.at(G).apply(hyp(2, l)).at(w), op.at(H).apply(hyp(1, r)).at(w), agree.generalize((i, J)))
    point = beta(f, v).symm().then(edges.under(lambda t: app(t, v)), beta(g, v))
    b.add("bilinear_determined", ext(v, ext(w, point)).intro(*guard).generalize(*scope))


def prove_existence(b):
    s, e, C, G = "s", "e", "C", "G"
    total, basis = linear(s), standard(s, e)
    H = extension(s, C)
    scope = ((s, SUM), (e, BASIS), (C, CONNECTION))
    bilinear = b["extension_bilinear"].at(s, C).apply(hyp(1, total))
    inside = b["extension_restrict"].at(s, e, C).apply(hyp(0, basis).first())
    found = b.add("extension_law", bilinear.both(inside).intro(total, basis).generalize(*scope))
    condition = represents(e, C, G)
    known = hyp(0, condition)
    candidate = found.at(s, e, C).apply(hyp(2, total), hyp(1, basis))
    same = known.second().then(candidate.second().symm())
    comparison = b["bilinear_determined"].at(s, e, G, H).apply(
        hyp(1, basis).second(), known.first(), candidate.first(), same)
    only = comparison.intro(condition).generalize((G, GAMMA))
    answer = exists("B", GAMMA, ["conj", represents(e, C, "B"),
        forall([(G, GAMMA)], imp(condition, eq(G, "B")))])
    pair = found.at(s, e, C).apply(hyp(1, total), hyp(0, basis)).both(only)
    b.add("unique_extension", witness(answer, H, pair).intro(total, basis).generalize(*scope))


def develop(b):
    algebra.develop(b)
    prove_dot(b)
    prove_extension(b)
    prove_composite(b)
    prove_resolution(b)
    prove_unique(b)
    prove_existence(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
