"""Coordinate derivations commute, with derivation laws proved from KL."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, exists, forall, hyp, lam, witness
from . import differential as df
from .infinitesimal import mixed
from .jets import SLOPE, beta_args, has_slopes, signature
from .koszul import J, V, ext
from .metric import vector_vars
from .ring import O, add, mul, vars_r
from .sdg import D, affine, i, prove_affine_product
from .summation import congr
from .trace import COV
from .transport import advance

DIFF = arr(V, COV, COV)
SCOPE = (("L", DIFF), ("v", V), ("f", COV), ("x", V))


def operator(s):
    return lam("v", V, lam("f", COV, lam("x", V,
               app(s, app(df.chart_ray("f", "x"), "v")))))


def expansion(L):
    v, f, x, d = "v", "f", "x", "d"
    return forall([(v, V), (f, COV), (x, V), (d, D)], eq(
        app(f, advance(x, d, v)), affine(app(f, x), app(L, v, f, x), d)))


def prove_operator(b):
    L, K, v, f, x, d, o, s = "L", "K", "v", "f", "x", "d", "o", "s"
    origin, slopes = eq(i(o), O), has_slopes(s)
    source = b["chart_expansion"].at(s, o, f, x).apply(hyp(1, slopes), hyp(0, origin)).at(v, d)
    ray = df.chart_ray(f, x)
    at = beta(df.differential(s, ray), v).then(beta_args(operator(s), v, f, x).symm())
    point = beta_args(ray, v, d).symm().then(
        source, at.under(lambda z: affine(app(f, x), z, d)))
    construct = b.add("operator_expansion", point.generalize(
        *SCOPE[1:], (d, D)).intro(slopes, origin).generalize((s, SLOPE), (o, D)))
    left, right = expansion(L), expansion(K)
    eqn = hyp(0, right).at(v, f, x, d).symm().then(hyp(1, left).at(v, f, x, d))
    z = app(f, x)
    same = b["slope_unique"].at(z, app(K, v, f, x), z, app(L, v, f, x)).apply(
        eqn.generalize((d, D)))
    unique = ext(v, ext(f, ext(x, same))).intro(right).generalize((K, DIFF))
    only = b.add("operator_unique", hyp(0, left).both(unique).intro(left).generalize((L, DIFF)))
    law = construct.at(s, o).apply(hyp(0, slopes), hyp(1, origin))
    data = only.at(operator(s)).apply(law)
    some = witness(exists(L, DIFF, only.at(L).goal[2]), operator(s), data)
    zero = b["covers"].at(O).apply(b["mul_zero"].at(O))
    b.add("coordinate_operator", zero.unpack(o, b["slope_map"].unpack(s, some)))


def pair(op, f, g):
    return lam("x", V, op(app(f, "x"), app(g, "x")))


def prove_partial(b):
    L, v, f, g, x, d = "L", "v", "f", "g", "x", "d"
    a, c, u, w = "a", "c", "u", "w"
    h = expansion(L)
    law = hyp(0, h)
    F, G = app(f, x), app(g, x)
    P, Q = app(L, v, f, x), app(L, v, g, x)
    merge = b["shuffle"].at(a, mul(i(d), u), c, mul(i(d), w)).then(
        b["dist"].at(i(d), u, w).symm().under(lambda z: add(add(a, c), z)))
    merge = b.add("affine_sum", merge.generalize(*vars_r(a, u, c, w), (d, D)))
    for op, name, lemma in ((add, "sum", merge), (mul, "product", b["affine_product"])):
        fn = pair(op, f, g)
        left = app(L, v, fn, x)
        right = add(P, Q) if op == add else add(mul(P, G), mul(F, Q))
        together = congr(op, law.at(v, f, x, d), law.at(v, g, x, d))
        same = law.at(v, fn, x, d).symm().then(
            beta(fn, advance(x, d, v)), together, lemma.at(F, P, G, Q, d))
        answer = b["slope_unique"].at(app(fn, x), left, op(F, G), right).apply(
            same.generalize((d, D)))
        b.add("partial_" + name, answer.generalize(
            (v, V), (f, COV), (g, COV), (x, V)).intro(h).generalize((L, DIFF)))


def cell(a, x, y, m, d, e):
    return affine(affine(a, x, d), affine(y, m, d), e)


def prove_cells(b):
    a, x, y, m, n, d, e = "a", "x", "y", "m", "n", "d", "e"
    dx, ey = mul(i(d), x), mul(i(e), y)
    collect = b["dist"].at(i(e), y, mul(i(d), m)).then(
        b["commute_first"].at(i(e), i(d), m).under(lambda z: add(ey, z)))
    normalize = collect.under(lambda z: add(add(a, dx), z)).then(
        b["add_assoc"].at(add(a, dx), ey, mixed(d, e, m)).symm())
    normal = b.add("collect_cell", normalize.generalize(
        *vars_r(a, x, y, m), (d, D), (e, D)))
    agree = forall([(d, D), (e, D)], eq(cell(a, x, y, m, d, e), cell(a, y, x, n, e, d)))
    base = add(add(a, dx), ey)
    swap = b["move_last"].at(a, ey, dx)
    flip = b["mul_comm"].at(i(e), i(d)).under(lambda z: mul(z, n))
    same = normal.at(a, x, y, m, d, e).symm().then(
        hyp(0, agree).at(d, e), normal.at(a, y, x, n, e, d), congr(add, swap, flip))
    md, nd = mixed(d, e, m), mixed(d, e, n)
    same = b["add_comm"].at(md, base).then(same, b["add_comm"].at(base, nd))
    coeff = b["cancel_right"].at(md, nd, base).apply(same)
    unique = b["mixed_unique"].at(m, n).apply(coeff.generalize((d, D), (e, D)))
    b.add("cell_unique", unique.intro(agree).generalize(*vars_r(a, x, y, m, n)))


def prove_commutation(b):
    L, f, x, u, v, d, e, j = "L", "f", "x", "u", "v", "d", "e", "j"
    # The two opposite vertices are the very same generalized point.
    def expand(u, v, d, e):
        first = advance(x, d, u)
        return beta(advance(first, e, v), j).then(
            beta(first, j).under(lambda z: affine(z, app(v, j), e)))

    swap = b["move_last"].at(app(x, j), mul(i(d), app(u, j)), mul(i(e), app(v, j)))
    corner = expand(u, v, d, e).then(swap, expand(v, u, e, d).symm())
    meet = b.add("advance_commutes", ext(j, corner).generalize(
        *vector_vars(x, u, v), (d, D), (e, D)))

    h = expansion(L)
    law = hyp(0, h)
    path = law.at(v, f, advance(x, d, u), e).then(
        congr(lambda z, w: affine(z, w, e), law.at(u, f, x, d), law.at(u, app(L, v, f), x, d)))
    scope = ((f, COV), *vector_vars(x, u, v))
    opened = b.add("partial_cell", path.generalize(
        *scope, (d, D), (e, D)).intro(h).generalize((L, DIFF)))
    formula = opened.at(L).apply(law)
    compare = formula.at(f, x, u, v, d, e).symm().then(
        meet.at(x, u, v, d, e).under(lambda z: app(f, z)), formula.at(f, x, v, u, e, d))
    m = app(L, u, app(L, v, f), x)
    n = app(L, v, app(L, u, f), x)
    same = b["cell_unique"].at(app(f, x), app(L, u, f, x), app(L, v, f, x), m, n).apply(
        compare.generalize((d, D), (e, D)))
    b.add("partial_commutes", ext(x, same).generalize(
        (f, COV), *vector_vars(u, v)).intro(h).generalize((L, DIFF)))


def prove_direction(b):
    L, v, f, x, d, o = "L", "v", "f", "x", "d", "o"
    h, origin = expansion(L), eq(i(o), O)
    H = df.chart_ray(f, x)
    ell = lam("w", V, app(L, "w", f, x))
    value = beta_args(H, v, d).then(
        hyp(1, h).at(v, f, x, d),
        beta(ell, v).symm().under(lambda z: affine(app(f, x), z, d)))
    rays = value.generalize((v, V), (d, D))
    extend = b["chart_extends"].at(o, f, x).apply(hyp(0, origin))
    linear = b["linear_differential"].at(o, H, app(f, x), ell).apply(
        hyp(0, origin), rays, extend)
    zero = b["covers"].at(O).apply(b["mul_zero"].at(O))
    b.add("partial_linear", zero.unpack(o, linear).generalize(
        (f, COV), (x, V)).intro(h).generalize((L, DIFF)))


def develop(b):
    df.develop(b)
    prove_affine_product(b)
    prove_operator(b)
    prove_partial(b)
    prove_cells(b)
    prove_commutation(b)
    prove_direction(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
