"""Metric compatibility is equivalent to edgewise preservation of the pairing."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam
from . import differential, holonomy, isometry, parallel as pa
from .connection import FIELD
from .holonomy import PAIRING, bilinear, edge, parallel
from .jets import signature
from .koszul import sub
from .metric import vector_vars
from .ring import O, add, mul, neg
from .sdg import D, affine, i
from .summation import congr
from .transport import advance

DATA = (("B", PAIRING), ("F", FIELD))
ARGS = (*vector_vars("x", "k"), ("d", D), *vector_vars("v", "w"))


def variation(B, G, k, v, w):
    return add(app(B, app(G, k, v), w), app(B, v, app(G, k, w)))


def compatible(B, F):
    x, k, d, v, w = "x", "k", "d", "v", "w"
    return forall(ARGS, eq(app(B, advance(x, d, k), v, w), affine(
        app(B, x, v, w), variation(app(B, x), app(F, x), k, v, w), d)))


def prove_expansion(b):
    B, F, o, x, k, d, v, w = "B", "F", "o", "x", "k", "d", "v", "w"
    H = app(B, advance(x, d, k))
    L = app(F, x, k)
    v1, w1 = edge(F, x, k, d, v), edge(F, x, k, d, w)
    delta = add(app(H, app(L, v), w1), app(H, v, app(L, w)))
    base = variation(app(B, x), app(F, x), k, v, w)
    origin = eq(i(o), O)
    zero = hyp(0, origin)
    # d times the correction is already determined at the initial point.
    curve = lam(d, D, delta)
    center = beta(curve, o).then(congr(
        lambda y, r: add(app(B, y, app(L, v), r), app(B, y, v, app(L, w))),
        b["advance_zero"].at(o, x, k).apply(zero),
        b["stationary_move"].at(o, w, app(L, w)).apply(zero)))
    fixed = beta(curve, d).symm().under(lambda t: mul(i(d), t)).then(
        b["freeze"].at(o, curve).apply(zero).at(d), center.under(lambda t: mul(i(d), t)))
    some = b["covers"].at(O).apply(b["mul_zero"].at(O))
    stable = b.add("freeze_metric_term", some.unpack(o, fixed).generalize(*DATA, *ARGS))
    h = bilinear(B)
    move_by = b["negative_advance"].at
    change = b["bilinear_change"].at(H, neg(i(d)), v, app(L, v), v1, w, app(L, w), w1).apply(
        hyp(0, h).at(advance(x, d, k)), move_by(d, v, app(L, v)).symm(),
        move_by(d, w, app(L, w)).symm())
    result = change.then(b["negative_step"].at(d, app(H, v, w), delta),
        stable.at(B, F, x, k, d, v, w).under(lambda t: sub(app(H, v, w), t)))
    assert result.goal[2] == sub(app(H, v, w), mul(i(d), base))
    b.add("pull_pairing", result.generalize(*ARGS).intro(h).generalize(*DATA))


def prove_equivalence(b):
    B, F, x, k, d, v, w = "B", "F", "x", "k", "d", "v", "w"
    linearity, expansion, iso = bilinear(B), compatible(B, F), parallel(B, F)
    term = mul(i(d), variation(app(B, x), app(F, x), k, v, w))
    base, dest = app(B, x, v, w), app(B, advance(x, d, k), v, w)
    start = b["pull_pairing"].at(B, F).apply(hyp(1, linearity)).at(x, k, d, v, w)
    held = start.then(hyp(0, expansion).at(x, k, d, v, w).under(lambda t: sub(t, term)),
                      b["undo"].at(base, term))
    b.add("compatible_parallel", held.generalize(*ARGS).intro(linearity, expansion).generalize(*DATA))
    restored = b["restore"].at(dest, term).symm().then(
        start.symm().then(hyp(0, iso).at(x, k, d, v, w)).under(lambda t: add(t, term)))
    b.add("parallel_compatible", restored.generalize(*ARGS).intro(linearity, iso).generalize(*DATA))


def develop(b):
    differential.develop(b)
    holonomy.prove_routes(b)
    isometry.prove_changes(b)
    pa.prove_scalar(b)
    pa.prove_step(b)
    prove_expansion(b)
    prove_equivalence(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
