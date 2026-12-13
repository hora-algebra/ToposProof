"""Read the connection jet and the square laws from bilinear variations."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, lam, witness
from . import jets, transport as tr
from .jets import SLOPE, beta_args, has_slopes, signature
from .koszul import J, V, ext
from .metric import vector_vars
from .multilinear import multilinear
from .ring import O, add, neg
from .sdg import D, affine, i
from .trace import combination
from .transport import GAMMA, NEARBY, RATE, SECTION, advance, first_order, move

RAYS = (("o", D), ("G", GAMMA), ("K", NEARBY))


def based(o, G, K):
    return forall(vector_vars("a"), eq(app(K, "a", o), G))


def bilinear_along(K):
    return forall([("a", V), ("d", D)], multilinear(app(K, "a", "d"), 2))


def torsion_free(G):
    return forall(vector_vars("b", "r"), eq(app(G, "b", "r"), app(G, "r", "b")))


def symmetric_along(K):
    return forall([("a", V), ("d", D)], torsion_free(app(K, "a", "d")))


def symmetric_rate(P):
    return forall(vector_vars("a"), torsion_free(app(P, "a")))


def curve(K, a, b, r, j):
    return lam("t", D, app(K, a, "t", b, r, j))


def rate(s, K):
    return lam("a", V, lam("b", V, lam("r", V, lam("j", J, app(
        s, curve(K, "a", "b", "r", "j"))))))


def prove_rate(bk):
    G, K, P, Q, s, o = "G", "K", "P", "Q", "s", "o"
    a, b, r, d, j = "a", "b", "r", "d", "j"
    origin, base = eq(i(o), O), based(o, G, K)
    ray = curve(K, a, b, r, j)
    slope = bk["slope_at_origin"].at(s, o, ray).apply(
        hyp(2, has_slopes(s)), hyp(1, origin)).at(d)
    constant = beta(ray, o).then(hyp(0, base).at(a).under(lambda k: app(k, b, r, j)))
    value = rate(s, K)
    expansion = beta(ray, d).symm().then(
        slope, constant.under(lambda u: affine(u, app(s, ray), d)),
        beta_args(value, a, b, r, j).symm().under(lambda u: affine(app(G, b, r, j), u, d)))
    calculated = bk.add("read_rate", expansion.generalize(
        (a, V), (d, D), (b, V), (r, V), (j, J)).intro(
            has_slopes(s), origin, base).generalize((s, SLOPE), *RAYS))
    h, q = first_order(G, P, K), first_order(G, Q, K)
    same = hyp(0, q).at(a, d, b, r, j).symm().then(hyp(1, h).at(a, d, b, r, j))
    z = app(G, b, r, j)
    unique = bk["slope_unique"].at(z, app(Q, a, b, r, j), z, app(P, a, b, r, j)).apply(
        same.generalize((d, D)))
    only = ext(a, ext(b, ext(r, ext(j, unique)))).intro(q).generalize((Q, RATE))
    known = bk.add("unique_rate", hyp(0, h).both(only).intro(h).generalize(*SECTION))
    formula = calculated.at(s, o, G, K).apply(hyp(0, has_slopes(s)), hyp(2, origin), hyp(1, base))
    result = known.at(G, value, K).apply(formula)
    found = witness(exists(P, RATE, known.at(G, P, K).goal[2]), value, result)
    bk.add("connection_jet", bk["slope_map"].unpack(s, found).intro(
        origin, base).generalize(*RAYS))

    # KL uniqueness gives symmetry of the derivative without requiring G invertible.
    sym = symmetric_along(K)
    point = hyp(0, sym).at(a, d, b, r).under(lambda v: app(v, j))
    same = hyp(1, h).at(a, d, b, r, j).symm().then(point, hyp(1, h).at(a, d, r, b, j))
    swap = bk["slope_unique"].at(z, app(P, a, b, r, j), app(G, r, b, j), app(P, a, r, b, j))
    swap = ext(j, swap.apply(same.generalize((d, D))))
    bk.add("rate_torsion_free", swap.generalize(*vector_vars(a, b, r)).intro(
        h, sym).generalize(*SECTION))


def prove_shifts(bk):
    a, b, c, r, w, d, t, j, K = "a", "b", "c", "r", "w", "d", "t", "j", "K"
    h = bilinear_along(K)
    both = hyp(0, h).at(a, d)
    left = both.first().at(r, b, i(t), c)
    # advance is definitionally the indicated combination.
    assert advance(b, t, c) == combination(b, i(t), c)
    step = left.under(lambda z: app(z, j)).then(beta(left.goal[2], j))
    bk.add("shift_direction", step.generalize(
        (a, V), (d, D), (b, V), (c, V), (r, V), (t, D), (j, J)).intro(h).generalize((K, NEARBY)))

    def subtract(x, y):
        target = combination(x, neg(i(t)), y)
        return beta(target, j).then(bk["neg_mul"].at(i(t), app(y, j)).under(
            lambda z: add(app(x, j), z)))

    right = both.second().at(b, r, neg(i(t)), w)
    rewrite = ext(j, subtract(r, w).then(beta(move(r, t, w), j).symm()))
    fixed = app(K, a, d, b)
    step = rewrite.symm().under(lambda z: app(fixed, z, j)).then(
        right.under(lambda z: app(z, j)), subtract(app(fixed, r), app(fixed, w)))
    bk.add("shift_vector", step.generalize(
        (a, V), (d, D), (b, V), (r, V), (w, V), (t, D), (j, J)).intro(h).generalize((K, NEARBY)))


def prove_square(bk):
    G, K, P, o = "G", "K", "P", "o"
    origin, base, along = eq(i(o), O), based(o, G, K), bilinear_along(K)
    jet = bk["connection_jet"].at(o, G, K).apply(hyp(2, origin), hyp(1, base))
    left = bk["shift_direction"].at(K).apply(hyp(1, along))
    right = bk["shift_vector"].at(K).apply(hyp(1, along))
    observed = bk["unique_curvature"].at(G, P, K).apply(hyp(0, jet.goal[3]).first(), left, right)
    bk.add("curvature_from_paths", jet.unpack(P, observed).intro(origin, base, along).generalize(
        *RAYS))


def develop(b):
    tr.develop(b)
    jets.prove_slopes(b)
    prove_rate(b)
    prove_shifts(b)
    prove_square(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
