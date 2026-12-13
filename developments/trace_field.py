"""Realize both sides of contracted Bianchi by differentiating traces."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam, witness
from . import adjoint, rates
from .adjoint import transported
from .connection import FIELD, field_bilinear
from .contracted import FRAME, PAIR_RATE, dual, grad_terms, identity
from .contraction import ricci, ricci_law
from .holonomy import PAIRING, parallel
from .identities import unique
from .jets import beta_args, signature
from .koszul import J, V, ext
from .metric import SUM, vector_vars
from .parallel import inward, outward
from .rates import diagonal_pair, pair_step, scalar
from .sdg import D, affine
from .trace import BASIS, COORDS, COV, frame, linear
from .transport import advance
from .variation import NEXT, TENSOR

RICCI = (("s", SUM), ("e", BASIS), ("q", COORDS),
         ("F", FIELD), ("C", TENSOR), ("T", NEXT), ("A", PAIRING), ("x", V))
SCALAR = (*FRAME, ("B", PAIRING), ("F", FIELD), ("A", PAIRING), ("z", COV), ("x", V),
          ("U", PAIR_RATE))


def ricci_field(s, C, A):
    return forall(vector_vars("x"), ricci_law(s, app(C, "x"), app(A, "x")))


def scalar_field(s, B, A, z):
    return forall(vector_vars("x"), scalar(s, app(B, "x"), app(A, "x"), app(z, "x")))


def pair_jet(F, A, x, U):
    k, d = "k", "d"
    return forall([(k, V), (d, D)], pair_step(
        outward(app(F, x, k), d), d, app(A, x), app(A, advance(x, d, k)), app(U, k)))


def scalar_jet(z, x, G):
    k, d = "k", "d"
    return forall([(k, V), (d, D)], eq(
        app(z, advance(x, d, k)), affine(app(z, x), app(G, k), d)))


def contraction(s, e, q, T):
    return lam("k", V, ricci(s, e, q, app(T, "k")))


def ricci_inputs(s, e, q, F, C, T, A):
    return (linear(s), frame(s, e, q), field_bilinear(F), transported(F, C, T),
            ricci_field(s, C, A))


def prove_pair(b):
    F, A, x, U, W = "F", "A", "x", "U", "W"
    k, d, v, w = "k", "d", "v", "w"
    g, h = pair_jet(F, A, x, U), pair_jet(F, A, x, W)
    same = hyp(0, h).at(k, d, v, w).symm().then(hyp(1, g).at(k, d, v, w))
    base = app(A, x, v, w)
    point = b["slope_unique"].at(base, app(W, k, v, w), base, app(U, k, v, w)).apply(
        same.generalize((d, D)))
    b.add("pair_jet_unique", ext(k, ext(v, ext(w, point))).intro(g, h).generalize(
        (F, FIELD), (A, PAIRING), (x, V), (U, PAIR_RATE), (W, PAIR_RATE)))


def prove_ricci(b):
    s, e, q, F, C, T, A, x = "s", "e", "q", "F", "C", "T", "A", "x"
    k, d, v, w, U, W = "k", "d", "v", "w", "U", "W"
    scope = (s, e, q, F, C, T, A, x)
    laws = ricci_inputs(*scope[:-1])
    l, f, field, carried, trace = [hyp(4-j, h) for j, h in enumerate(laws)]
    y, L = advance(x, d, k), app(F, x, k)
    P, Q = outward(L, d), inward(L, d)
    linear_map = field.at(x).second().at(k)
    valid = b["edge_change"].at(L, d).apply(linear_map)
    shifted = b["edge_lift"].at(L, d).apply(linear_map)
    step = b["ricci_variation"].at(s, e, q, P, Q, d, app(C, x), app(C, y), app(T, x, k),
        app(A, x), app(A, y)).apply(l, f, valid, shifted, carried.at(x, k, d), trace.at(x), trace.at(y))
    value = contraction(s, e, q, app(T, x))
    result = step.at(v, w).then(beta_args(value, k, v, w).symm().under(
        lambda u: affine(app(A, x, v, w), u, d)))
    actual = b.add("differentiate_ricci", result.generalize(
        (k, V), (d, D), *vector_vars(v, w)).intro(*laws).generalize(*RICCI))

    g = pair_jet(F, A, x, U)
    h = pair_jet(F, A, x, W)
    unique_pair = b["pair_jet_unique"].at(F, A, x, U, W).apply(
        hyp(1, g), hyp(0, h)).intro(h).generalize((W, PAIR_RATE))
    exact = b.add("unique_pair_jet", hyp(0, g).both(unique_pair).intro(g).generalize(
        (F, FIELD), (A, PAIRING), (x, V), (U, PAIR_RATE)))
    found = actual.at(*scope).apply(l, f, field, carried, trace)
    goal = unique(U, PAIR_RATE, W, lambda z: pair_jet(F, A, x, z))
    proof = exact.at(F, A, x, value).apply(found)
    b.add("ricci_jet_exists", witness(goal, value, proof).intro(*laws).generalize(*RICCI))

    given = actual.at(*scope).apply(*(hyp(5-j, a) for j, a in enumerate(laws)))
    forced = b["pair_jet_unique"].at(F, A, x, value, U).apply(given, hyp(0, g))
    calculation = forced.under(lambda t: app(t, k, v, w)).then(beta_args(value, k, v, w))
    b.add("ricci_jet_is_trace", calculation.generalize(*vector_vars(k, v, w)).intro(
        *laws, g).generalize(*RICCI, (U, PAIR_RATE)))


def scalar_inputs(s, e, f, q, B, F, A, z, x, U):
    return (linear(s), frame(s, e, q), dual(app(B, x), f, q), field_bilinear(F),
            parallel(B, F), pair_jet(F, A, x, U), scalar_field(s, B, A, z))


def prove_scalar(b):
    scope = tuple(v for v, _ in SCALAR)
    s, e, f, q, B, F, A, z, x, U = scope
    k, d, j = "k", "d", "j"
    laws = scalar_inputs(*scope)
    l, base, metric, field, preserves, jet, value = [hyp(6-j, h) for j, h in enumerate(laws)]
    y, L = advance(x, d, k), app(F, x, k)
    linear_map = field.at(x).second().at(k)
    valid = b["edge_change"].at(L, d).apply(linear_map)
    iso = b["edge_isometry"].at(B, F, x, k, d).apply(preserves)
    step = b["scalar_variation"].at(s, e, f, q, outward(L, d), inward(L, d), d, app(B, x),
        app(B, y), app(A, x), app(A, y), app(U, k), app(z, x), app(z, y)).apply(
            l, base, metric, valid, iso, jet.at(k, d), value.at(x), value.at(y))
    # Both traces have exactly the same order of arguments.
    row = beta(diagonal_pair(e, f, app(U, k)), j).then(beta(grad_terms(e, f, U, k), j).symm())
    same = ext(j, row).under(lambda t: app(s, t))
    slope = step.then(same.under(lambda t: affine(app(z, x), t, d)))
    result = b.add("differentiate_scalar", slope.generalize(
        (k, V), (d, D)).intro(*laws).generalize(*SCALAR))

    balance = identity(s, e, f, U)
    compare = result.at(*scope).apply(*(hyp(7-j, h) for j, h in enumerate(laws)))
    change = compare.at(k, d).then(hyp(0, balance).at(k).symm().under(
        lambda t: affine(app(z, x), t, d)))
    b.add("scalar_from_divergence", change.generalize(
        (k, V), (d, D)).intro(*laws, balance).generalize(*SCALAR))


def develop(b):
    b.include(rates.book())
    adjoint.holonomy.prove_routes(b)
    adjoint.prove_parallel(b)
    prove_pair(b)
    prove_ricci(b)
    prove_scalar(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
