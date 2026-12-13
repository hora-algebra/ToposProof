"""Linear dependence of a connection jet on the direction and both arguments."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, forall, hyp, lam
from . import differential as df
from .directions import based, bilinear_along
from .jets import beta_args, signature
from .koszul import J, V, ext
from .metric import vector_vars
from .multilinear import multilinear, part
from .ring import O, R, add, mul, vars_r
from .sdg import D, affine, i
from .summation import congr
from .trace import combination
from .transport import GAMMA, NEARBY, SECTION, advance, first_order

FIELD = arr(V, GAMMA)


def component_rays(K, b, r, j):
    return lam("u", V, lam("t", D, app(K, "u", "t", b, r, j)))


def joint(o, K):
    return forall([("b", V), ("r", V), ("j", J)], df.extends(
        o, component_rays(K, "b", "r", "j")))


def along(F, x):
    return lam("a", V, lam("d", D, app(F, advance(x, "d", "a"))))


def field_bilinear(F):
    return forall(vector_vars("x"), multilinear(app(F, "x"), 2))


def prove_field(bk):
    o, F, x, a, d, b, r, j = "o", "F", "x", "a", "d", "b", "r", "j"
    origin = eq(i(o), O)
    scope = ((o, D), (F, FIELD), (x, V))
    K = along(F, x)
    at_zero = beta_args(K, a, o).then(
        bk["advance_zero"].at(o, x, a).apply(hyp(0, origin)).under(lambda z: app(F, z)))
    bk.add("field_based", at_zero.generalize((a, V)).intro(origin).generalize(*scope))
    valid = field_bilinear(F)
    both = beta_args(K, a, d).symm().transport(
        lambda z: multilinear(z, 2), hyp(0, valid).at(advance(x, d, a)))
    bk.add("field_bilinear", both.generalize((a, V), (d, D)).intro(valid).generalize(
        (F, FIELD), (x, V)))
    f = lam("z", V, app(F, "z", b, r, j))
    H = df.chart_ray(f, x)
    rays = component_rays(K, b, r, j)
    same = beta_args(H, a, d).then(
        beta(f, advance(x, d, a)), beta_args(K, a, d).symm().under(lambda t: app(t, b, r, j)),
        beta_args(rays, a, d).symm())
    smooth = bk["chart_extends"].at(o, f, x).apply(hyp(0, origin))
    extended = ext(a, ext(d, same)).transport(lambda z: df.extends(o, z), smooth)
    bk.add("field_joint", extended.generalize(
        (b, V), (r, V), (j, J)).intro(origin).generalize(*scope))


def prove_direction(bk):
    o, G, P, K = "o", "G", "P", "K"
    a, d, b, r, j = "a", "d", "b", "r", "j"
    x, k, y = "x", "k", "y"
    origin, first, smooth = eq(i(o), O), first_order(G, P, K), joint(o, K)
    H, z = component_rays(K, b, r, j), app(G, b, r, j)
    f = lam("v", V, app(P, "v", b, r, j))
    law = beta_args(H, a, d).then(
        hyp(1, first).at(a, d, b, r, j), beta(f, a).symm().under(lambda t: affine(z, t, d)))
    linear = bk["linear_differential"].at(o, H, z, f).apply(hyp(2, origin),
        law.generalize((a, V), (d, D)), hyp(0, smooth).at(b, r, j))
    point = beta(f, combination(x, k, y)).symm().then(
        linear.at(x, k, y), congr(lambda u, v: add(u, mul(k, v)), beta(f, x), beta(f, y)),
        beta(combination(app(P, x, b, r), k, app(P, y, b, r)), j).symm())
    bk.add("rate_direction", ext(j, point).generalize(
        (b, V), (r, V), (x, V), (k, R), (y, V)).intro(origin, first, smooth).generalize(
        (o, D), *SECTION))


def prove_arguments(bk):
    a, k, c, p, q, d = "a", "k", "c", "p", "q", "d"
    # (a + d p) + k (c + d q) = (a + k c) + d (p + k q).
    folded = affine(a, p, d)
    rearrange = bk["dist"].at(k, c, mul(i(d), q)).then(
        bk["swap_factor"].at(k, i(d), q).under(lambda z: add(mul(k, c), z)))
    result = rearrange.under(lambda z: add(folded, z)).then(
        bk["shuffle"].at(a, mul(i(d), p), mul(k, c), mul(i(d), mul(k, q))),
        bk["dist"].at(i(d), p, mul(k, q)).symm().under(lambda z: add(add(a, mul(k, c)), z)))
    collect = bk.add("affine_combination", result.generalize(*vars_r(a, p, k, c, q), (d, D)))

    G, P, K, x, y, u, j = "G", "P", "K", "x", "y", "u", "j"
    first, along_K = first_order(G, P, K), bilinear_along(K)
    expansion = hyp(1, first)
    for pos, name in enumerate(("rate_left", "rate_right")):
        def args(t):
            return (t, u) if pos == 0 else (u, t)

        def data(t):
            return app(G, *args(t), j), app(P, a, *args(t), j)

        def step(t):
            return expansion.at(a, d, *args(t), j)

        joined = combination(x, k, y)
        linear = part(hyp(0, along_K).at(a, d), pos).at(u, x, k, y)
        point = step(joined).symm().then(
            linear.under(lambda z: app(z, j)), beta(linear.goal[2], j),
            congr(lambda u, v: add(u, mul(k, v)), step(x), step(y)),
            collect.at(*data(x), k, *data(y), d))
        X, U = data(x)
        Y, W = data(y)
        which = bk["slope_unique"].at(*data(joined), add(X, mul(k, Y)), add(U, mul(k, W)))
        rhs = combination(app(P, a, *args(x)), k, app(P, a, *args(y)))
        same = which.apply(point.generalize((d, D))).then(beta(rhs, j).symm())
        bk.add(name, ext(j, same).generalize(
            (a, V), (u, V), (x, V), (k, R), (y, V)).intro(first, along_K).generalize(*SECTION))


def prove_jet(bk):
    o, G, P, K = "o", "G", "P", "K"
    origin, first = eq(i(o), O), first_order(G, P, K)
    smooth, along_K = joint(o, K), bilinear_along(K)
    left = bk["rate_left"].at(G, P, K).apply(hyp(2, first), hyp(0, along_K))
    right = bk["rate_right"].at(G, P, K).apply(hyp(2, first), hyp(0, along_K))
    direction = bk["rate_direction"].at(o, G, P, K).apply(
        hyp(3, origin), hyp(2, first), hyp(1, smooth))
    all_three = direction.both(left.both(right))
    bk.add("rate_trilinear", all_three.intro(origin, first, smooth, along_K).generalize(
        (o, D), *SECTION))
    base = based(o, G, K)
    zero = lam("n", J, O)
    value = hyp(1, base).at(zero)
    derived = value.transport(lambda z: multilinear(z, 2), hyp(0, along_K).at(zero, o))
    bk.add("base_bilinear", derived.intro(base, along_K).generalize(
        (o, D), ("G", GAMMA), ("K", NEARBY)))


def develop(b):
    df.develop(b)
    prove_field(b)
    prove_direction(b)
    prove_arguments(b)
    prove_jet(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
