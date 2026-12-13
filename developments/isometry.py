"""Skew adjointness from a pair of isometric routes on a square."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, forall, hyp, lam
from . import algebra, infinitesimal
from .infinitesimal import mixed
from .jets import beta_args
from .koszul import V, signature, sub
from .metric import PAIR, vector_vars
from .multilinear import multilinear
from .ring import O, R, add, mul, neg, vars_r
from .sdg import D, i
from .summation import congr
from .trace import END, combination

METRICS = arr(D, D, PAIR)
ROUTES = arr(D, D, END)
SQUARE = (("o", D), ("H", METRICS), ("U", ROUTES), ("W", ROUTES), ("A", END))
CORNERS = (("d", D), ("e", D))


def skew(B, A):
    v, w = "v", "w"
    return forall(vector_vars(v, w), eq(
        add(app(B, app(A, v), w), app(B, v, app(A, w))), O))


def based(o, U):
    return forall(vector_vars("v"), eq(app(U, o, o, "v"), "v"))


def linearity(H):
    return forall(CORNERS, multilinear(app(H, "d", "e"), 2, False))


def agree(H, U, W):
    d, e, v, w = "d", "e", "v", "w"
    def value(K):
        return app(H, d, e, app(K, d, e, v), app(K, d, e, w))
    return forall([*CORNERS, *vector_vars(v, w)], eq(value(W), value(U)))


def shifted(U, W, A):
    d, e, v = "d", "e", "v"
    step = combination(app(U, d, e, v), mul(i(d), i(e)), app(A, v))
    return forall([*CORNERS, (v, V)], eq(app(W, d, e, v), step))


def prove_changes(b):
    a, u, z, x, y = "a", "u", "z", "x", "y"
    same = eq(add(a, u), a)
    cancel = b["add_comm"].at(u, a).then(hyp(0, same), b["add_zero"].at(a).symm())
    b.add("fixed_addend", b["cancel_right"].at(u, O, a).apply(cancel).intro(
        same).generalize(*vars_r(a, u)))
    same = eq(sub(x, y), z)
    step = b["add_assoc"].at(x, neg(y), y).then(
        b["add_neg"].at(y).under(lambda t: add(x, t)), b["add_zero_right"].at(x))
    recover = step.symm().then(hyp(0, same).under(lambda t: add(t, y)), b["add_comm"].at(z, y))
    b.add("recover_change", recover.intro(same).generalize(*vars_r(x, y, z)))

    B, p, q, k, X, Y = "B", "p", "q", "k", "X", "Y"
    law = multilinear(B, 2, False)
    h, g = eq(X, combination(x, k, p)), eq(Y, combination(y, k, q))
    first, last = app(B, p, Y), app(B, x, q)
    # Keep the shifted second argument in the first correction. This
    # identity works for any k, with no square-zero hypothesis.
    left = hyp(1, h).under(lambda t: app(B, t, Y)).then(hyp(2, law).first().at(Y, x, k, p))
    right = hyp(0, g).under(lambda t: app(B, x, t)).then(hyp(2, law).second().at(x, y, k, q))
    change = left.then(right.under(lambda t: add(t, mul(k, first))),
        b["add_assoc"].at(app(B, x, y), mul(k, last), mul(k, first)),
        b["dist"].at(k, last, first).symm().under(lambda t: add(app(B, x, y), t)),
        b["add_comm"].at(last, first).under(lambda t: add(app(B, x, y), mul(k, t))))
    b.add("bilinear_change", change.intro(law, h, g).generalize(
        (B, PAIR), (k, R), *vector_vars(x, p, X, y, q, Y)))


def change(H, U, W, A, v, w, d, e):
    return add(app(H, d, e, app(A, v), app(W, d, e, w)),
               app(H, d, e, app(U, d, e, v), app(A, w)))


def prove_square(b):
    o, H, U, W, A, d, e, v, w = "o", "H", "U", "W", "A", "d", "e", "v", "w"
    origin, u, z = eq(i(o), O), based(o, U), based(o, W)
    h, g, a = linearity(H), agree(H, U, W), shifted(U, W, A)
    uv, uw, wv, ww = (app(L, d, e, t) for L, t in ((U, v), (U, w), (W, v), (W, w)))
    base = app(H, d, e, uv, uw)
    coefficient = change(H, U, W, A, v, w, d, e)
    pair = b["bilinear_change"].at(app(H, d, e), mul(i(d), i(e)), uv, app(A, v), wv,
        uw, app(A, w), ww).apply(hyp(2, h).at(d, e), hyp(0, a).at(d, e, v),
                                 hyp(0, a).at(d, e, w))
    fixed = b["fixed_addend"].at(base, mixed(d, e, coefficient)).apply(
        pair.symm().then(hyp(1, g).at(d, e, v, w)))
    vanishes = b.add("vanishing_cross_term", fixed.generalize(
        *vector_vars(v, w), *CORNERS).intro(h, g, a).generalize(*SQUARE[1:]))
    curve = lam(d, D, lam(e, D, coefficient))
    zero_value = add(app(H, o, o, app(A, v), w), app(H, o, o, v, app(A, w)))
    zero = beta_args(curve, o, o).then(congr(
        lambda l, r: add(app(H, o, o, app(A, v), l), app(H, o, o, r, app(A, w))),
        hyp(3, z).at(w), hyp(4, u).at(v)))
    read = b["freeze_square"].at(o, curve).apply(hyp(5, origin)).at(d, e)
    first = read.then(zero.under(lambda t: mixed(d, e, t))).symm()
    last = vanishes.at(H, U, W, A).apply(hyp(2, h), hyp(1, g), hyp(0, a)).at(v, w, d, e)
    result = first.then(beta_args(curve, d, e).under(lambda t: mixed(d, e, t)),
                        last, b["mul_zero"].at(mul(i(d), i(e))).symm())
    answer = b["mixed_unique"].at(zero_value, O).apply(result.generalize(*CORNERS))
    b.add("skew_from_square", answer.generalize(*vector_vars(v, w)).intro(
        origin, u, z, h, g, a).generalize(*SQUARE))


def develop(b):
    algebra.develop(b)
    infinitesimal.develop(b)
    prove_changes(b)
    prove_square(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
