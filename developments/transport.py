"""Mixed transport around a general infinitesimal coordinate square."""
import argparse
import json

from prooflib import Book, app, arr, eq, forall, hyp, lam
from . import algebra, infinitesimal
from .infinitesimal import mixed
from .koszul import J, V, ext, signature, sub
from .metric import vector_vars
from .ring import add, mul, vars_r
from .sdg import D, affine, i

GAMMA = arr(V, V, V)
NEARBY = arr(V, D, V, V, V)
RATE = arr(V, V, V, V)
SECTION = (("G", GAMMA), ("P", RATE), ("K", NEARBY))


def advance(x, d, v):
    return lam("n", J, affine(app(x, "n"), app(v, "n"), d))


def move(x, d, v):
    return lam("n", J, sub(app(x, "n"), mul(i(d), app(v, "n"))))


def on_path(K, a, d, b, r, j):
    return app(K, a, d, b, r, j)


def first_order(G, P, K):
    a, d, b, r, j = "a", "d", "b", "r", "j"
    return forall([(a, V), (d, D), (b, V), (r, V), (j, J)],
                  eq(on_path(K, a, d, b, r, j),
                     affine(app(G, b, r, j), app(P, a, b, r, j), d)))


def shift_direction(K):
    a, d, b, c, r, t, j = "a", "d", "b", "c", "r", "t", "j"
    return forall([(a, V), (d, D), (b, V), (c, V), (r, V), (t, D), (j, J)], eq(
        on_path(K, a, d, advance(b, t, c), r, j),
        affine(on_path(K, a, d, b, r, j), on_path(K, a, d, c, r, j), t)))


def shift_vector(K):
    a, d, b, r, w, t, j = "a", "d", "b", "r", "w", "t", "j"
    return forall([(a, V), (d, D), (b, V), (r, V), (w, V), (t, D), (j, J)], eq(
        on_path(K, a, d, b, move(r, t, w), j),
        sub(on_path(K, a, d, b, r, j), mul(i(t), on_path(K, a, d, b, w, j)))))


def assumptions():
    return first_order("G", "P", "K"), shift_direction("K"), shift_vector("K")


def corner(p, c, q):
    return sub(add(p, c), q)


def two_steps(d, e, x, a, b, rate):
    return sub(sub(x, mul(i(d), a)), mul(i(e), affine(b, rate, d)))


def flat_route(d, e, x, a, b):
    return sub(sub(x, mul(i(d), a)), mul(i(e), b))


def prove_routes(bk):
    x, a, b, p, q, r, t, c = "x", "a", "b", "p", "q", "r", "t", "c"
    d, e, u = "d", "e", "u"
    dx, dy = i(d), i(e)
    first = sub(x, mul(dx, a))
    dist = bk["dist"].at(dy, b, mul(dx, u)).then(
        bk["commute_first"].at(dy, dx, u).under(lambda v: add(mul(dy, b), v)))
    route = dist.under(lambda v: sub(first, v)).then(
        bk["sub_sum"].at(first, mul(dy, b), mixed(d, e, u)))
    expanded = bk.add("two_steps", route.generalize((d, D), (e, D), *vars_r(x, a, b, u)))

    # Compare the coefficients before dividing out the two independent variables.
    v = "v"
    forward, reverse = expanded.at(d, e, x, a, b, u), expanded.at(e, d, x, b, a, v)
    base = flat_route(d, e, x, a, b)
    reorder = bk["move_last"].at(x, negmul(e, b), negmul(d, a))
    prod = bk["mul_comm"].at(dy, dx).under(lambda z: mul(z, v))
    reverse = reverse.then(
        reorder.under(lambda z: sub(z, mixed(e, d, v))), prod.under(lambda z: sub(base, z)))
    difference = reverse.under(lambda z: sub(z, two_steps(d, e, x, a, b, u))).then(
        forward.under(lambda z: sub(sub(base, mixed(d, e, v)), z)),
        bk["sub_common"].at(base, mixed(d, e, v), mixed(d, e, u)),
        bk["mul_sub"].at(mul(dx, dy), u, v).symm())
    bk.add("route_difference", difference.generalize((d, D), (e, D), *vars_r(x, a, b, u, v)))

    # The arbitrary mixed velocity contributes equally in both orders.
    remove = bk["sub_pair"].at(add(p, c), q, add(r, c), t).then(
        bk["remove_tail"].at(p, r, c).under(lambda z: add(z, sub(t, q))))
    bk.add("remove_mixed_velocity", remove.generalize(*vars_r(p, c, q, r, t)))


def negmul(d, x):
    return app("neg", mul(i(d), x))


def prove_along(bk):
    b, c, p, q, d = "b", "c", "p", "q", "d"
    x = i(d)
    together = bk["add_assoc"].at(b, mul(x, p), mul(x, c)).then(
        bk["dist"].at(x, p, c).symm().under(lambda z: add(b, z)))
    fold = together.under(lambda z: sub(z, mul(x, q))).then(
        bk["add_assoc"].at(b, mul(x, add(p, c)), negmul(d, q)),
        bk["mul_neg"].at(x, q).symm().under(lambda z: add(b, add(mul(x, add(p, c)), z))),
        bk["dist"].at(x, add(p, c), app("neg", q)).symm().under(lambda z: add(b, z)))
    bk.add("collect_corner", fold.generalize((d, D), *vars_r(b, p, c, q)))

    G, P, K, a, r, w, j = "G", "P", "K", "a", "r", "w", "j"
    h, left, right = assumptions()
    dx = hyp(0, h)
    expansion = dx.at(a, d, b, r, j)
    fixed = expansion.under(lambda z: mul(x, z)).then(
        bk["affine_fixed"].at(d, app(G, b, r, j), app(P, a, b, r, j)))
    f = bk.add("scaled_coefficient", fixed.generalize(
        (a, V), (d, D), (b, V), (r, V), (j, J)).intro(h).generalize(*SECTION))

    extra = on_path(K, a, d, c, w, j)
    original = on_path(K, a, d, b, w, j)
    shifted = hyp(0, left).at(a, d, b, c, w, d, j).under(lambda z: mul(x, z)).then(
        bk["affine_fixed"].at(d, original, extra),
        f.at(G, P, K).apply(hyp(1, h)).at(a, d, b, w, j))
    shifted = bk.add("scaled_shift", shifted.generalize(
        (a, V), (d, D), (b, V), (c, V), (w, V), (j, J)).intro(h, left).generalize(*SECTION))

    # Apply the two linearity laws separately, then use d²=0.
    y = on_path(K, a, d, c, r, j)
    slope = app(P, a, b, r, j)
    value, extra, term = app(G, b, r, j), app(G, c, r, j), app(G, b, w, j)
    lead = hyp(1, left).at(a, d, b, c, r, d, j).then(
        hyp(2, h).at(a, d, b, r, j).under(lambda z: add(z, mul(x, y))),
        f.at(G, P, K).apply(hyp(2, h)).at(a, d, c, r, j).under(
            lambda z: add(affine(value, slope, d), z)))
    tail = shifted.at(G, P, K).apply(hyp(2, h), hyp(1, left)).at(a, d, b, c, w, j)
    proof = hyp(0, right).at(a, d, advance(b, d, c), r, w, d, j).then(
        tail.under(lambda z: sub(on_path(K, a, d, advance(b, d, c), r, j), z)),
        lead.under(lambda z: sub(z, mul(x, term))),
        bk["collect_corner"].at(d, value, slope, extra, term))
    bk.add("along_shifted_edge", proof.generalize((a, V), (d, D), (b, V), (c, V),
           (r, V), (w, V), (j, J)).intro(h, left, right).generalize(*SECTION))



def route(G, K, a, b, c, r, d, e, j):
    # First move along a. At the far edge the b velocity is b + d c.
    transported = move(r, d, app(G, a, r))
    endpoint = app(K, a, d, advance(b, d, c), transported, j)
    return sub(sub(app(r, j), mul(i(d), app(G, a, r, j))), mul(i(e), endpoint))


def difference(G, K, a, b, c, r, d, e, j):
    return sub(route(G, K, b, a, c, r, e, d, j),
               route(G, K, a, b, c, r, d, e, j))


def ordered_terms(G, P, a, b, c, r, j):
    p = app(P, a, b, r, j)
    common = app(G, c, r, j)
    q = app(G, b, app(G, a, r), j)
    return p, common, q


def curvature(G, P, a, b, r, j):
    # d_a Γ(b,r) - d_b Γ(a,r) + Γ(a,Γ(b,r)) - Γ(b,Γ(a,r)).
    return add(sub(app(P, a, b, r, j), app(P, b, a, r, j)),
               sub(app(G, a, app(G, b, r), j), app(G, b, app(G, a, r), j)))


def curvature_vector(G, P, a, b, r):
    return lam("n", J, curvature(G, P, a, b, r, "n"))


def observed(G, K, a, b, c, r, u):
    return forall([("j", J), ("d", D), ("e", D)], eq(
        difference(G, K, a, b, c, r, "d", "e", "j"), mixed("d", "e", app(u, "j"))))


def prove_square(bk):
    G, P, K, a, b, c, r = "G", "P", "K", "a", "b", "c", "r"
    d, e, j = "d", "e", "j"
    scope = (*vector_vars(a, b, c, r), (j, J), (d, D), (e, D))
    h, left, right = assumptions()
    hyps = (hyp(2, h), hyp(1, left), hyp(0, right))
    x = app(r, j)
    va, vb = app(G, a, r, j), app(G, b, r, j)
    ab = bk["along_shifted_edge"].at(G, P, K).apply(*hyps)
    first = ab.at(a, d, b, c, r, app(G, a, r), j)
    forward = first.under(lambda z: sub(sub(x, mul(i(d), va)), mul(i(e), z)))
    one = bk.add("ordered_transport", forward.generalize(*scope).intro(
        h, left, right).generalize(*SECTION))
    p, common, q = ordered_terms(G, P, a, b, c, r, j)
    t, _, u = ordered_terms(G, P, b, a, c, r, j)
    sides = one.at(G, P, K).apply(*hyps)
    straight = sides.at(a, b, c, r, j, d, e)
    reverse = sides.at(b, a, c, r, j, e, d)
    compare = reverse.under(lambda z: sub(z, straight.goal[1])).then(
        straight.under(lambda z: sub(reverse.goal[2], z)),
        bk["route_difference"].at(d, e, x, va, vb,
                                  corner(p, common, q), corner(t, common, u)),
        bk["remove_mixed_velocity"].at(p, common, q, t, u).under(lambda z: mixed(d, e, z)))
    bk.add("square_transport", compare.generalize(*scope).intro(
        h, left, right).generalize(*SECTION))


def prove_measurement(bk):
    from prooflib import beta, exists, imp, witness
    G, P, K, a, b, c, r, w = "G", "P", "K", "a", "b", "c", "r", "w"
    d, e, j = "d", "e", "j"
    vs = vector_vars(a, b, c, r)
    h, left, right = assumptions()
    observed_at = lambda u: observed(G, K, a, b, c, r, u)
    result = curvature_vector(G, P, a, b, r)
    law = bk["square_transport"].at(G, P, K).apply(hyp(2, h), hyp(1, left), hyp(0, right))
    point = law.at(a, b, c, r, j, d, e)
    formula = point.then(beta(result, j).symm().under(lambda z: mixed(d, e, z)))
    measures = bk.add("curvature_measured", formula.generalize(
        (j, J), (d, D), (e, D)).generalize(*vs).intro(
            h, left, right).generalize(*SECTION))
    z = "z"
    first, second = observed_at(w), observed_at(z)
    same = hyp(1, first).at(j, d, e).symm().then(hyp(0, second).at(j, d, e))
    unique = bk["mixed_unique"].at(app(w, j), app(z, j)).apply(
        same.generalize((d, D), (e, D)))
    unique = bk.add("observation_unique", ext(j, unique).intro(first, second).generalize(
        (G, GAMMA), (K, NEARBY), *vs, *vector_vars(w, z)))
    exists_curvature = exists(z, V, ["conj", second, forall([(w, V)], imp(first, eq(w, z)))])
    given = measures.at(G, P, K).apply(hyp(2, h), hyp(1, left), hyp(0, right)).at(a, b, c, r)
    other = measures.at(G, P, K).apply(hyp(3, h), hyp(2, left), hyp(1, right)).at(a, b, c, r)
    only = unique.at(G, K, a, b, c, r, w, result).apply(
        hyp(0, first), other).intro(first).generalize((w, V))
    found = witness(exists_curvature, result, given.both(only))
    bk.add("unique_curvature", found.generalize(*vs).intro(h, left, right).generalize(*SECTION))


def develop(b):
    algebra.develop(b)
    infinitesimal.develop(b)
    prove_routes(b)
    prove_along(b)
    prove_square(b)
    prove_measurement(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
