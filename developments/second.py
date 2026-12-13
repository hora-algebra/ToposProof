"""The differential Bianchi identity for the second jet of a connection."""
import argparse
import json

from prooflib import Book, app, arr, eq, forall, hyp
from . import algebra, bianchi, cyclic, vectors
from .bianchi import cyclic as cycle, seed
from .cyclic import edge
from .directions import torsion_free
from .koszul import J, V, signature, sub
from .metric import vector_vars
from .multilinear import multilinear
from .ring import O, add, neg
from .summation import congr
from .tensorial import DATA, formula

RATE2 = arr(V, V, V, V, V)
ARGS = (*vector_vars("k", "a", "b", "r"), ("j", J))
CORE = (*DATA, ("Z", RATE2))
ALL = (*CORE, ("Y", RATE2), ("T", RATE2))


def second_symmetric(Z):
    return forall(vector_vars("k", "a", "b", "r"), eq(
        app(Z, "k", "a", "b", "r"), app(Z, "a", "k", "b", "r")))


def mixed_terms(G, P, Z, k, a, b, r, j):
    # The derivative of P(a,b,r) + Γ(a,Γ(b,r)), then Γ(k,·) of this sum.
    inner = app(G, b, r)
    return (app(Z, k, a, b, r, j), app(P, k, a, inner, j),
            app(G, a, app(P, k, b, r), j), app(G, k, app(P, a, b, r), j),
            app(G, k, app(G, a, inner), j))


def dseed(G, P, Z, k, a, b, r, j):
    x, y, z, _, _ = mixed_terms(G, P, Z, k, a, b, r, j)
    return add(add(x, y), z)


def derivative(G, P, Z, Y):
    k, a, b, r, j = "k", "a", "b", "r", "j"
    return forall(ARGS, eq(app(Y, k, a, b, r, j),
        sub(dseed(G, P, Z, k, a, b, r, j), dseed(G, P, Z, k, b, a, r, j))))


def covariant(G, C, Y, T):
    k, a, b, r, j = "k", "a", "b", "r", "j"
    output = app(G, k, app(C, a, b, r), j)
    vector = app(C, a, b, app(G, k, r), j)
    left = app(C, app(G, k, a), b, r, j)
    right = app(C, a, app(G, k, b), r, j)
    return forall(ARGS, eq(app(T, k, a, b, r, j),
        sub(sub(add(app(Y, k, a, b, r, j), output), vector), add(left, right))))


def symmetric_part(G, P, C, Z, k, a, b, r, j):
    x, _, z, w, _ = mixed_terms(G, P, Z, k, a, b, r, j)
    return sub(add(x, add(z, w)), app(C, app(G, k, a), b, r, j))


def rotated(G, P, k, a, b, r, j):
    return seed(G, P, k, a, app(G, b, r), j)


def value(G, P, C, Z, k, a, b, r, j):
    h = symmetric_part(G, P, C, Z, k, a, b, r, j)
    return edge(h, rotated(G, P, k, a, b, r, j), rotated(G, P, a, b, k, r, j))


def normal(G, P, C, Z, T):
    k, a, b, r, j = "k", "a", "b", "r", "j"
    return forall(ARGS, eq(app(T, k, a, b, r, j),
        sub(value(G, P, C, Z, k, a, b, r, j), value(G, P, C, Z, k, b, a, r, j))))


def covariant_skew(T):
    k, a, b, r, j = "k", "a", "b", "r", "j"
    return forall(ARGS, eq(app(T, k, a, b, r, j), neg(app(T, k, b, a, r, j))))


def bianchi_law(T):
    k, a, b, r, j = "k", "a", "b", "r", "j"
    return forall(ARGS, eq(cycle(app(T, k, a, b, r, j), app(T, a, b, k, r, j),
                                 app(T, b, k, a, r, j)), O))


def prove_covariant(bk):
    G, P, C, Z, Y, T = "G", "P", "C", "Z", "Y", "T"
    k, a, b, r, j = "k", "a", "b", "r", "j"
    linear, curve = multilinear(G, 2), formula(G, P, C)
    first, second = derivative(G, P, Z, Y), covariant(G, C, Y, T)
    gk, vector = app(G, k), app(C, a, b, r)
    slope = bk["seed_difference"].at(G, P, C).apply(hyp(0, curve)).at(a, b, r)
    push = bk["apply_alternation"].at(gk, vector, app(P, a, b, r), app(G, a, app(G, b, r)),
        app(P, b, a, r), app(G, b, app(G, a, r))).apply(hyp(1, linear).second().at(k), slope)
    action = bk.add("connection_on_curvature", push.at(j).generalize(*ARGS).intro(
        linear, curve).generalize(*DATA))

    # Skew of C rewrites the correction on the second direction as a subtraction.
    left = app(C, app(G, k, a), b, r, j)
    right = app(C, app(G, k, b), a, r, j)
    flip = bk["curvature_skew"].at(G, P, C).apply(hyp(2, curve)).at(a, app(G, k, b), r, j)
    replace = bk["seed_difference"].at(G, P, C).apply(hyp(2, curve)).at(a, b, app(G, k, r), j)
    rate = hyp(1, first).at(k, a, b, r, j)
    outer = action.at(G, P, C).apply(hyp(3, linear), hyp(2, curve)).at(k, a, b, r, j)

    def ordered(a, b):
        terms = mixed_terms(G, P, Z, k, a, b, r, j)
        return dseed(G, P, Z, k, a, b, r, j), add(*terms[3:])

    pa, pb = rotated(G, P, a, b, k, r, j), rotated(G, P, b, a, k, r, j)
    collect = bk["collect_alternation"].at(*ordered(a, b), *ordered(b, a), pa, pb, left, right)
    whole = hyp(0, second).at(k, a, b, r, j).then(
        congr(lambda p, q, z, t: sub(sub(add(p, q), z), add(left, t)),
              rate, outer, replace, flip), collect)
    arrange = bk["group_derivative"]
    point = whole.then(congr(sub,
        arrange.at(*mixed_terms(G, P, Z, k, a, b, r, j), pa, left),
        arrange.at(*mixed_terms(G, P, Z, k, b, a, r, j), pb, right)))
    bk.add("covariant_alternation", point.generalize(*ARGS).intro(
        linear, curve, first, second).generalize(*ALL))


def prove_identity(bk):
    G, P, C, Z, Y, T = "G", "P", "C", "Z", "Y", "T"
    k, a, b, r, j = "k", "a", "b", "r", "j"
    tf, symmetric = torsion_free(G), second_symmetric(Z)
    alternating = normal(G, P, C, Z, T)
    scope = (*CORE, ("T", RATE2))
    H = lambda k, a, b: symmetric_part(G, P, C, Z, k, a, b, r, j)
    W = lambda k, a, b: rotated(G, P, k, a, b, r, j)
    E = lambda k, a, b: value(G, P, C, Z, k, a, b, r, j)
    # Swapping the derivative and the first direction interchanges the two
    # cross terms. The Hessian and the direction correction are symmetric.
    swap = bk["add_comm"].at(app(G, a, app(P, k, b, r), j), app(G, k, app(P, a, b, r), j))
    symmetric_h = congr(lambda x, y, z: sub(add(x, y), z),
        hyp(0, symmetric).at(k, a, b, r).under(lambda z: app(z, j)),
        swap, hyp(1, tf).at(k, a).under(lambda z: app(C, z, b, r, j)))
    same = bk.add("symmetric_correction", symmetric_h.generalize(*ARGS).intro(tf, symmetric)
                  .generalize(*CORE))
    A = hyp(0, alternating)
    opposite = A.at(k, a, b, r, j).then(
        bk["neg_sub"].at(E(k, b, a), E(k, a, b)).symm(),
        A.at(k, b, a, r, j).symm().under(neg))
    reverse = bk.add("covariant_skew_normal", opposite.generalize(*ARGS).intro(
        alternating).generalize(*scope))

    flip = same.at(G, P, C, Z).apply(hyp(2, tf), hyp(1, symmetric))
    def oriented(k, a, b):
        return A.at(k, a, b, r, j).then(
            flip.at(k, b, a, r, j).under(
                lambda z: sub(E(k, a, b), edge(z, W(k, b, a), W(b, a, k)))))

    loop = congr(cycle, oriented(k, a, b), oriented(a, b, k), oriented(b, k, a))
    finish = bk["alternating_cycle"].at(
        H(k, a, b), H(a, b, k), H(b, k, a),
        W(k, a, b), W(a, b, k), W(b, k, a), W(k, b, a), W(b, a, k), W(a, k, b))
    closed = bk.add("cyclic_normal", loop.then(finish).generalize(*ARGS).intro(
        tf, symmetric, alternating).generalize(*scope))

    linear, curve = multilinear(G, 2), formula(G, P, C)
    first, second = derivative(G, P, Z, Y), covariant(G, C, Y, T)
    normalized = bk["covariant_alternation"].at(G, P, C, Z, Y, T)
    given = normalized.apply(hyp(3, linear), hyp(2, curve), hyp(1, first), hyp(0, second))
    sign = reverse.at(G, P, C, Z, T).apply(given)
    bk.add("covariant_skew", sign.intro(linear, curve, first, second).generalize(*ALL))
    theorem = closed.at(G, P, C, Z, T).apply(hyp(5, tf), hyp(4, symmetric), given)
    bk.add("second_bianchi", theorem.intro(
        tf, symmetric, linear, curve, first, second).generalize(*ALL))


def develop(b):
    algebra.develop(b)
    vectors.develop(b)
    cyclic.develop(b)
    bianchi.prove_first(b)
    prove_covariant(b)
    prove_identity(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
