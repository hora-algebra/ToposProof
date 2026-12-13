"""Linearity of the KL differential via the diagonal of a two-parameter germ."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, exists, forall, fresh, hyp, imp, lam, subst, witness
from . import algebra, infinitesimal, jets
from .infinitesimal import SQUARE
from .jets import SLOPE, beta_args, has_slopes, signature
from .koszul import J, V, ext
from .metric import vector_vars
from .ring import O, R, add, mul, vars_r
from .sdg import D, affine, i
from .summation import scale
from .trace import COV, combination, linear
from .transport import advance

RAYS = arr(V, D, R)


def square(o, F, a, x, y, z):
    def side(u, v, r):
        return forall([("d", D)], eq(app(F, u, v), affine(a, r, "d")))
    return ["conj", side("d", o, x),
            ["conj", side(o, "d", y), side("d", "d", z)]]


def rays(H, a, f):
    return forall([("v", V), ("d", D)], eq(
        app(H, "v", "d"), affine(a, app(f, "v"), "d")))


def sides(o, H, u, r, v, F):
    d, t = "d", "t"
    first = forall([(d, D)], eq(app(F, d, o), app(H, u, d)))
    second = forall([(d, D), (t, D)], [
        "imp", eq(i(t), mul(i(d), r)), eq(app(F, o, d), app(H, v, t))])
    diagonal = forall([(d, D)], eq(app(F, d, d), app(H, combination(u, r, v), d)))
    return ["conj", first, ["conj", second, diagonal]]


def extends(o, H):
    # The ray family may itself depend on a vector r or a field F.
    placeholder = fresh(o, H)
    schema = forall([("u", V), ("r", R), ("v", V)],
                    exists("F", SQUARE, sides(o, placeholder, "u", "r", "v", "F")))
    return subst(schema, placeholder, H)


def prove_diagonal(b):
    o, s, d, F = "o", "s", "d", "F"
    known, origin = has_slopes(s), eq(i(o), O)
    axis = lambda u: lam("t", D, app(F, u, "t"))
    derivative = lam("u", D, app(s, axis("u")))
    step = b["slope_at_origin"].at(s, o, axis(d)).apply(
        hyp(1, known), hyp(0, origin)).at(d)
    row = beta(axis(d), d).symm().then(
        step, beta(axis(d), o).under(lambda a: affine(a, app(s, axis(d)), d)))
    frozen = beta(derivative, d).symm().under(lambda a: mul(i(d), a)).then(
        b["freeze"].at(o, derivative).apply(hyp(0, origin)).at(d),
        beta(derivative, o).under(lambda a: mul(i(d), a)))
    split = b.add("diagonal_step", row.then(frozen.under(lambda a: add(app(F, d, o), a)))
                  .generalize((d, D)).intro(known, origin).generalize(
                      (o, D), (s, SLOPE), (F, SQUARE)))

    a, x, y, z = "a", "x", "y", "z"
    shape = square(o, F, a, x, y, z)
    h = hyp(0, shape)
    step = b["slope_at_origin"].at(s, o, axis(o)).apply(
        hyp(2, known), hyp(1, origin)).at(d)
    same = step.symm().then(beta(axis(o), d), h.second().first().at(d))
    read = b["slope_unique"].at(app(axis(o), o), app(s, axis(o)), a, y).apply(
        same.generalize((d, D)))
    split = split.at(o, s, F).apply(hyp(2, known), hyp(1, origin)).at(d)
    same = h.second().second().at(d).symm().then(
        split, h.first().at(d).under(lambda w: affine(w, app(s, axis(o)), d)),
        read.under(lambda w: affine(affine(a, x, d), w, d)),
        b["add_assoc"].at(a, mul(i(d), x), mul(i(d), y)),
        b["dist"].at(i(d), x, y).symm().under(lambda w: add(a, w)))
    value = b["slope_unique"].at(a, z, a, add(x, y)).apply(same.generalize((d, D)))
    scope = ((o, D), (F, SQUARE), *vars_r(a, x, y, z))
    with_slope = b.add("read_diagonal", value.intro(known, origin, shape).generalize(
        (s, SLOPE), *scope))
    found = with_slope.at(s, o, F, a, x, y, z).apply(
        hyp(0, known), hyp(2, origin), hyp(1, shape))
    b.add("diagonal_sum", b["slope_map"].unpack(s, found).intro(origin, shape).generalize(*scope))


def prove_linearity(b):
    d, t, r, u, v = "d", "t", "r", "u", "v"
    dx = i(d)
    w = mul(dx, r)
    square_zero = b["mul_assoc"].at(dx, r, w).then(
        b["swap_factor"].at(r, dx, r).under(lambda a: mul(dx, a)),
        b["square_term"].at(d, mul(r, r)))
    scaled = b.add("scaled_disk", b["covers"].at(w).apply(square_zero).generalize((d, D), (r, R)))
    o, H, F, a, f = "o", "H", "F", "a", "f"
    origin, known = eq(i(o), O), rays(H, a, f)
    edges = sides(o, H, u, r, v, F)
    ed, linear = hyp(0, edges), hyp(1, known)
    left = ed.first().at(d).then(linear.at(u, d))
    # A scaled point of D is needed only within the proof of this edge.
    eq_t = eq(i(t), w)
    right = hyp(1, edges).second().first().at(d, t).apply(hyp(0, eq_t)).then(
        hyp(2, known).at(v, t), hyp(0, eq_t).under(lambda z: add(a, mul(z, app(f, v)))),
        b["mul_assoc"].at(dx, r, app(f, v)).under(lambda z: add(a, z)))
    right = scaled.at(d, r).unpack(t, right)
    diag = ed.second().second().at(d).then(linear.at(combination(u, r, v), d))
    shape = left.generalize((d, D)).both(right.generalize((d, D)).both(diag.generalize((d, D))))
    answer = b["diagonal_sum"].at(o, F, a, app(f, u), mul(r, app(f, v)),
                                  app(f, combination(u, r, v))).apply(hyp(2, origin), shape)
    scope = ((o, D), (H, RAYS), (a, R), (f, COV))
    at = b.add("square_differential", answer.intro(origin, known, edges).generalize(
        *scope, (u, V), (r, R), (v, V), (F, SQUARE)))
    some = extends(o, H)
    step = at.at(o, H, a, f, u, r, v, F).apply(
        hyp(3, origin), hyp(2, known), hyp(0, edges))
    all_edges = hyp(0, some).at(u, r, v).unpack(F, step)
    b.add("linear_differential", all_edges.generalize((u, V), (r, R), (v, V)).intro(
        origin, known, some).generalize(*scope))


def chart_ray(f, x):
    return lam("v", V, lam("d", D, app(f, advance(x, "d", "v"))))


def chart_square(f, x, u, r, v):
    return lam("d", D, lam("e", D, app(
        f, advance(advance(x, "d", u), "e", scale(r, v)))))


def prove_chart(b):
    x, u, v, r, j = "x", "u", "v", "r", "j"
    o, d, t, f = "o", "d", "t", "f"
    origin = eq(i(o), O)
    same = beta(advance(x, o, u), j).then(
        hyp(0, origin).under(lambda a: add(app(x, j), mul(a, app(u, j)))),
        b["zero_mul"].at(app(u, j)).under(lambda a: add(app(x, j), a)),
        b["add_zero_right"].at(app(x, j)))
    fixed = b.add("advance_zero", ext(j, same).intro(origin).generalize(
        (o, D), *vector_vars(x, u)))

    # Compare x + d u + d (r v) with x + d (u + r v) component by component.
    rv = scale(r, v)
    xj, uj, vj = app(x, j), app(u, j), app(v, j)
    corner = advance(advance(x, d, u), d, rv)
    step = beta(corner, j).then(
        beta(advance(x, d, u), j).under(lambda a: affine(a, app(rv, j), d)),
        beta(rv, j).under(lambda a: affine(affine(xj, uj, d), a, d)),
        b["add_assoc"].at(xj, mul(i(d), uj), mul(i(d), mul(r, vj))),
        b["dist"].at(i(d), uj, mul(r, vj)).symm().under(lambda a: add(xj, a)),
        beta(combination(u, r, v), j).symm().under(lambda a: affine(xj, a, d)),
        beta(advance(x, d, combination(u, r, v)), j).symm())
    diagonal = b.add("advance_diagonal", ext(j, step).generalize(
        (d, D), *vector_vars(x, u), (r, R), (v, V)))

    scaled = eq(i(t), mul(i(d), r))
    point = beta(advance(x, d, rv), j).then(
        beta(rv, j).under(lambda a: affine(xj, a, d)),
        b["mul_assoc"].at(i(d), r, vj).symm().under(lambda a: add(xj, a)),
        hyp(0, scaled).symm().under(lambda a: add(xj, mul(a, vj))),
        beta(advance(x, t, v), j).symm())
    change = b.add("advance_scale", ext(j, point).intro(scaled).generalize(
        (d, D), (t, D), (x, V), (r, R), (v, V)))

    H, F = chart_ray(f, x), chart_square(f, x, u, r, v)
    left = beta_args(F, d, o).then(
        fixed.at(o, advance(x, d, u), rv).apply(hyp(0, origin)).under(lambda z: app(f, z)),
        beta_args(H, u, d).symm())
    step = fixed.at(o, x, u).apply(hyp(1, origin)).under(lambda z: advance(z, d, rv)).then(
        change.at(d, t, x, r, v).apply(hyp(0, scaled)))
    right = beta_args(F, o, d).then(step.under(lambda z: app(f, z)), beta_args(H, v, t).symm())
    diag = beta_args(F, d, d).then(
        diagonal.at(d, x, u, r, v).under(lambda z: app(f, z)),
        beta_args(H, combination(u, r, v), d).symm())
    proof = left.generalize((d, D)).both(
        right.intro(scaled).generalize((d, D), (t, D)).both(diag.generalize((d, D))))
    example = witness(exists("F", SQUARE, sides(o, H, u, r, v, "F")), F, proof)
    b.add("chart_extends", example.generalize((u, V), (r, R), (v, V)).intro(
        origin).generalize((o, D), (f, COV), (x, V)))


def differential(s, H):
    return lam("v", V, app(s, app(H, "v")))


def prove_complete(b):
    s, o, f, x, v, d = "s", "o", "f", "x", "v", "d"
    origin, slopes = eq(i(o), O), has_slopes(s)
    H, a = chart_ray(f, x), app(f, x)
    u = differential(s, H)
    zero = beta_args(H, v, o).then(
        b["advance_zero"].at(o, x, v).apply(hyp(0, origin)).under(lambda z: app(f, z)))
    read = b["slope_at_origin"].at(s, o, app(H, v)).apply(
        hyp(1, slopes), hyp(0, origin)).at(d)
    point = read.then(
        zero.under(lambda z: affine(z, app(s, app(H, v)), d)),
        beta(u, v).symm().under(lambda z: affine(a, z, d)))
    scope = ((s, SLOPE), (o, D), (f, COV), (x, V))
    expansion = b.add("chart_expansion", point.generalize((v, V), (d, D)).intro(
        slopes, origin).generalize(*scope))
    read = expansion.at(s, o, f, x).apply(hyp(1, slopes), hyp(0, origin))
    h = b["chart_extends"].at(o, f, x).apply(hyp(0, origin))
    result = b["linear_differential"].at(o, H, a, u).apply(hyp(0, origin), read, h)
    both = b.add("chart_differential", read.both(result).intro(slopes, origin).generalize(*scope))

    z, p, q = "z", "p", "q"
    law, other = rays(z, "a", p), rays(z, "a", q)
    same = hyp(0, other).at(v, d).symm().then(hyp(1, law).at(v, d))
    value = b["slope_unique"].at("a", app(q, v), "a", app(p, v)).apply(same.generalize((d, D)))
    unique = b.add("differential_unique", ext(v, value).intro(law, other).generalize(
        (z, RAYS), ("a", R), (p, COV), (q, COV)))
    law, other = rays(H, a, p), rays(H, a, q)
    found = both.at(s, o, f, x).apply(hyp(0, slopes), hyp(1, origin))
    previous = both.at(s, o, f, x).apply(hyp(1, slopes), hyp(2, origin))
    only = unique.at(H, a, u, q).apply(previous.first(), hyp(0, other))
    graph = exists(p, COV, ["conj", ["conj", law, linear(p)],
        forall([(q, COV)], imp(other, eq(q, p)))])
    some = witness(graph, u, found.both(only.intro(other).generalize((q, COV))))
    zero = b["covers"].at(O).apply(b["mul_zero"].at(O))
    b.add("unique_differential", zero.unpack(o, b["slope_map"].unpack(s, some)).generalize(
        (f, COV), (x, V)))


def develop(b):
    algebra.develop(b)
    infinitesimal.develop(b)
    jets.prove_slopes(b)
    prove_diagonal(b)
    prove_linearity(b)
    prove_chart(b)
    prove_complete(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
