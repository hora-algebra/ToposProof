"""The Einstein tensor with a variable cosmological term on a chart."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam
from . import stress, vectors
from .balance import balance
from .connection import FIELD
from .contracted import FRAME, PAIR_RATE, div_terms, divergence, dual
from .holonomy import PAIRING, parallel
from .jets import beta_args, signature
from .koszul import HALF, J, V, ext, sub
from .metric import vector_vars
from .parallel import outward
from .ring import add, mul, vars_r
from .sdg import D, affine, i
from .summation import congr, plus
from .trace import COV, frame, linear, resolution
from .trace_field import pair_jet, scalar_jet
from .transport import advance

ADD_METRIC = (("F", FIELD), ("B", PAIRING), ("A", PAIRING), ("E", PAIRING), ("g", COV),
              ("x", V), ("u", COV), ("U", PAIR_RATE), ("Y", PAIR_RATE))
FIELD_DATA = (*FRAME, ("F", FIELD), ("B", PAIRING), ("A", PAIRING), ("z", COV),
              ("l", COV), ("x", V))
TENSOR = (*FIELD_DATA, ("U", PAIR_RATE), ("Y", PAIR_RATE))


def coefficient(z, l):
    return lam("x", V, sub(app(l, "x"), mul(HALF, app(z, "x"))))


def component(A, B, z, l):
    return add(A, mul(sub(l, mul(HALF, z)), B))


def value(B, A, z, l, x, v, w):
    return component(app(A, x, v, w), app(B, x, v, w), app(z, x), app(l, x))


def einstein(B, A, z, l):
    return lam("x", V, lam("v", V, lam("w", V, value(B, A, z, l, "x", "v", "w"))))


def offset(B, A, E, g):
    x, v, w = "x", "v", "w"
    return forall(vector_vars(x, v, w), eq(app(E, x, v, w),
        add(app(A, x, v, w), mul(app(g, x), app(B, x, v, w)))))


def rate_inputs(F, B, A, E, g, x, u, U, Y):
    return (parallel(B, F), offset(B, A, E, g), scalar_jet(g, x, u),
            pair_jet(F, A, x, U), pair_jet(F, E, x, Y))


def divergence_inputs(s, e, f, q, F, B, A, E, g, x, u, U, Y):
    return (linear(s), frame(s, e, q), dual(app(B, x), f, q), linear(u),
            *rate_inputs(F, B, A, E, g, x, u, U, Y))


def prove_offset(b):
    a, u, c, d = "a", "u", "c", "d"
    start = b["dist_right"].at(a, mul(i(d), u), c).then(
        b["mul_assoc"].at(i(d), u, c).under(lambda p: add(mul(a, c), p)))
    right = b.add("affine_right", start.generalize(*vars_r(a, u, c), (d, D)))
    scope = tuple(v for v, _ in ADD_METRIC)
    F, B, A, E, g, x, u, U, Y = scope
    v, w, k = "v", "w", "k"
    laws = rate_inputs(*scope)
    parallel0, same, jet, first, last = [hyp(4-j, h) for j, h in enumerate(laws)]
    P, y = outward(app(F, x, k), d), advance(x, d, k)
    iso = b["edge_isometry"].at(B, F, x, k, d).apply(parallel0).at(v, w)
    q, r, h = app(g, x), app(u, k), app(B, x, v, w)
    left = last.at(k, d, v, w).symm().then(same.at(y, app(P, v), app(P, w)))
    product = congr(mul, jet.at(k, d), iso).then(right.at(q, r, h, d))
    old, rate = app(A, x, v, w), app(U, k, v, w)
    step = left.then(congr(add, first.at(k, d, v, w), product),
        b["affine_sum"].at(old, rate, mul(q, h), mul(r, h), d))
    result = b["slope_unique"].at(app(E, x, v, w), app(Y, k, v, w),
        add(old, mul(q, h)), add(rate, mul(r, h))).apply(step.generalize((d, D)))
    b.add("covariant_offset", result.generalize(*vector_vars(k, v, w)).intro(
        *laws).generalize(*ADD_METRIC))


def prove_divergence(b):
    scope = tuple(v for v, _ in (*FRAME, *ADD_METRIC))
    s, e, f, q, F, B, A, E, g, x, u, U, Y = scope
    j, w = "j", "w"
    laws = divergence_inputs(*scope)
    ls, dual_frame, metric, lu, *given = [hyp(8-j, h) for j, h in enumerate(laws)]
    change = b["covariant_offset"].at(*scope[4:]).apply(*given)
    first, last, adjust = div_terms(e, f, U, w), div_terms(e, f, Y, w), resolution(e, q, u, w)
    uj, qj = app(u, app(e, j)), app(q, j, w)
    correction = metric.at(j, w).first().under(lambda v: mul(uj, v)).then(
        b["mul_comm"].at(uj, qj), beta(adjust, j).symm())
    point = beta(last, j).then(change.at(app(e, j), app(f, j), w),
        congr(add, beta(first, j).symm(), correction), beta(plus(first, adjust), j).symm())
    total = ext(j, point).under(lambda t: app(s, t)).then(
        b["form_sum"].at(s).apply(ls).at(first, adjust), dual_frame.second().at(u).apply(
            lu).at(w).symm().under(lambda z: add(app(s, first), z)))
    b.add("divergence_offset", total.generalize((w, V)).intro(*laws).generalize(*FRAME, *ADD_METRIC))


def prove_factor(b):
    z, k, d, l, u = "z", "k", "d", "l", "u"
    # Only this last scalar calculation needs a half.
    left = b["dist"].at(HALF, z, mul(i(d), add(k, k))).then(
        b["swap_factor"].at(HALF, i(d), add(k, k)).under(lambda v: add(mul(HALF, z), v)),
        b["half_double"].at(k).under(lambda w: affine(mul(HALF, z), w, d)))
    half = b.add("half_rate", left.generalize(*vars_r(z, k), (d, D)))
    base = sub(l, mul(HALF, z))
    point = half.at(z, k, d).under(lambda w: add(affine(base, u, d), w)).then(
        b["affine_sum"].at(base, u, mul(HALF, z), k, d),
        congr(lambda p, q: affine(p, q, d), b["restore"].at(l, mul(HALF, z)),
              b["add_comm"].at(u, k)))
    b.add("restore_cosmological", point.generalize(*vars_r(l, z, u, k), (d, D)))


def einstein_inputs(s, e, f, q, F, B, A, z, l, x, U, Y):
    return (linear(s), frame(s, e, q), dual(app(B, x), f, q), parallel(B, F), pair_jet(F, A, x, U),
            balance(s, e, f, z, x, U), pair_jet(F, einstein(B, A, z, l), x, Y))


def prove_einstein(b):
    scope = tuple(v for v, _ in TENSOR)
    s, e, f, q, F, B, A, z, l, x, U, Y = scope
    v, w, k, d, u = "v", "w", "k", "d", "u"
    E, g = einstein(B, A, z, l), coefficient(z, l)
    row = beta_args(E, x, v, w).then(
        beta(g, x).symm().under(lambda t: add(app(A, x, v, w), mul(t, app(B, x, v, w)))))
    law = b.add("einstein_offset", row.generalize(*vector_vars(x, v, w)).generalize(
        (B, PAIRING), (A, PAIRING), (z, COV), (l, COV)))
    known = beta(g, x).under(lambda t: add(t, mul(HALF, app(z, x)))).then(
        b["restore"].at(app(l, x), mul(HALF, app(z, x))))
    recover = b.add("lambda_from_trace", known.generalize((z, COV), (l, COV), (x, V)))

    h, slope = balance(s, e, f, z, x, U), scalar_jet(g, x, u)
    D0 = divergence(s, e, f, U, k)
    original = recover.at(z, l, advance(x, d, k)).symm()
    alpha = hyp(0, slope).at(k, d).then(
        beta(g, x).under(lambda t: affine(t, app(u, k), d)))
    step = original.then(
        congr(lambda a, c: add(a, mul(HALF, c)), alpha, hyp(1, h).at(k, d)),
        b["restore_cosmological"].at(app(l, x), app(z, x), app(u, k), D0, d))
    computed = b.add("lambda_rate", step.generalize((k, V), (d, D)).intro(h, slope).generalize(
        *FRAME[:3], (z, COV), (l, COV), (x, V), (U, PAIR_RATE), (u, COV)))

    laws = einstein_inputs(*scope)
    ls, fr, metric, iso, jet, identity, last = [hyp(7-j, premise) for j, premise in enumerate(laws)]
    jet_g = b["linear_scalar_jet"].at(g, x)
    actual = hyp(0, jet_g.goal[3])
    divergence_law = b["divergence_offset"].at(
        s, e, f, q, F, B, A, E, g, x, u, U, Y).apply(
        ls, fr, metric, actual.second(), iso, law.at(B, A, z, l), actual.first(), jet, last)
    change = computed.at(s, e, f, z, l, x, U, u).apply(identity, actual.first())
    answer = change.at(k, d).then(divergence_law.at(k).symm().under(lambda t: affine(app(l, x), t, d)))
    b.add("divergence_einstein", jet_g.unpack(u, answer.generalize(
        (k, V), (d, D))).intro(*laws).generalize(*TENSOR))


def develop(b):
    stress.develop(b)
    vectors.prove_vector(b)
    prove_offset(b)
    prove_divergence(b)
    prove_factor(b)
    prove_einstein(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
