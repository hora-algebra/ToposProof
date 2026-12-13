"""Einstein's field equation and the precise source balance for two couplings."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, imp, lam, subst
from . import einstein as en
from .balance import assumptions, balance
from .contracted import BASIS_PAIR, PAIR_RATE, divergence, dual
from .einstein import FIELD_DATA, einstein, value
from .holonomy import PAIRING, parallel
from .jets import beta_args, signature
from .koszul import J, V, ext
from .metric import vector_vars
from .ring import I, O, R, add, mul, vars_r
from .sdg import D, affine, i
from .stress import weighted, weighted_terms
from .trace import COV, frame, linear
from .trace_field import pair_jet, scalar_jet
from .transport import advance
from .vectors import ZERO

FIELDS = (*FIELD_DATA, ("c", COV), ("S", PAIRING))
COUPLED = (*FIELDS, ("U", PAIR_RATE), ("W", PAIR_RATE))
VARIABLE = (*COUPLED, ("u", COV))
ZERO_RATE = lam("t", V, O)


def field(B, A, z, l, c, S):
    x, v, w = "x", "v", "w"
    return forall(vector_vars(x, v, w), eq(
        value(B, A, z, l, x, v, w), mul(app(c, x), app(S, x, v, w))))


def stationary(c, x):
    return forall([("k", V), ("d", D)], eq(app(c, advance(x, "d", "k")), app(c, x)))


def regular(a):
    return forall(vars_r("r"), imp(eq(mul(a, "r"), O), eq("r", O)))


def unit(a):
    return exists("b", R, eq(mul("b", a), I))


def vanishes(s, e, f, W):
    return forall(vector_vars("k"), eq(divergence(s, e, f, W, "k"), O))


def law(s, e, f, l, x, c, W):
    k, d = "k", "d"
    return forall([(k, V), (d, D)], eq(app(l, advance(x, d, k)), affine(
        app(l, x), mul(app(c, x), divergence(s, e, f, W, k)), d)))


def variable_law(s, e, f, l, x, c, S, W, u):
    k, d = "k", "d"
    change = weighted(s, e, f, u, app(S, x), k)
    return forall([(k, V), (d, D)], eq(app(l, advance(x, d, k)), affine(
        app(l, x), add(change, mul(app(c, x), divergence(s, e, f, W, k))), d)))


def inputs(s, e, f, q, F, B, A, z, l, x, c, S, U, W):
    return (linear(s), frame(s, e, q), dual(app(B, x), f, q), parallel(B, F),
            pair_jet(F, A, x, U), balance(s, e, f, z, x, U), field(B, A, z, l, c, S),
            pair_jet(F, S, x, W))


def prove_product(b):
    s, e, f, q, F, B, A, z, l, x, c, S, U, W, u = scope = tuple(n for n, _ in VARIABLE)
    E, Y, v, w, d, k = einstein(B, A, z, l), "Y", "v", "w", "d", "k"
    spec = field(B, A, z, l, c, S)
    step = beta_args(E, x, v, w).then(hyp(0, spec).at(x, v, w))
    visible = b.add("field_product", step.generalize(*vector_vars(x, v, w)).intro(
        spec).generalize((B, PAIRING), (A, PAIRING), (z, COV), (l, COV), (c, COV), (S, PAIRING)))

    laws = (*inputs(*scope[:-1]), scalar_jet(c, x, u))
    known = assumptions(laws, 1)
    ls, fr, metric, iso, ricci, identity, solution, stress, dc = known
    derivative = b["covariant_pair_exists"].at(F, E, x)
    given = hyp(0, subst(derivative.goal[3], derivative.goal[1], Y)).first()
    result = b["divergence_einstein"].at(*scope[:10], U, Y).apply(
        ls, fr, metric, iso, ricci, identity, given)
    multiple = visible.at(B, A, z, l, c, S).apply(solution)
    correction = b["divergence_product"].at(s, e, f, F, c, S, E, x, u, W, Y).apply(
        ls, multiple, dc, stress, given)
    point = result.at(k, d).then(correction.at(k).under(lambda t: affine(app(l, x), t, d)))
    answer = derivative.unpack(Y, point.generalize((k, V), (d, D)))
    b.add("variable_coupling", answer.intro(*laws).generalize(*VARIABLE))


def prove_constant(b):
    c, x, k, d, a = "c", "x", "k", "d", "a"
    flat = b["mul_zero"].at(i(d)).under(lambda z: add(a, z)).then(b["add_zero_right"].at(a))
    origin = b.add("constant_affine", flat.generalize((a, R), (d, D)))
    condition = stationary(c, x)
    same = hyp(0, condition).at(k, d).then(origin.at(app(c, x), d).symm())
    b.add("constant_expansion", same.generalize(
        (k, V), (d, D)).intro(condition).generalize((c, COV), (x, V)))
    result = same.then(beta(ZERO_RATE, k).symm().under(lambda u: affine(app(c, x), u, d)))
    zero = b.add("constant_jet", result.generalize(
        (k, V), (d, D)).intro(condition).generalize((c, COV), (x, V)))

    scope = tuple(n for n, _ in COUPLED)
    s, e, f, q, F, B, A, z, l, x, c, S, U, W = scope
    j = "j"
    entries = weighted_terms(e, f, ZERO_RATE, app(S, x), k)
    y = app(S, x, app(f, j), k)
    point = beta(entries, j).then(beta(ZERO_RATE, app(e, j)).under(lambda t: mul(t, y)),
        b["zero_mul"].at(y), beta(ZERO, j).symm())
    ls = linear(s)
    value = ext(j, point).under(lambda t: app(s, t)).then(b["form_zero"].at(s).apply(hyp(0, ls)))
    no_change = b.add("no_correction", value.generalize((k, V)).intro(ls).generalize(
        *BASIS_PAIR, (S, PAIRING), (x, V)))

    laws = (*inputs(*scope), condition)
    data = assumptions(laws)
    given = b["variable_coupling"].at(*scope, ZERO_RATE).apply(
        *data[:-1], zero.at(c, x).apply(data[-1]))
    rhs = mul(app(c, x), divergence(s, e, f, W, k))
    step = no_change.at(s, e, f, S, x).apply(data[0]).at(k).under(
        lambda t: add(t, rhs)).then(b["add_zero"].at(rhs))
    answer = given.at(k, d).then(step.under(lambda t: affine(app(l, x), t, d)))
    b.add("field_balance", answer.generalize((k, V), (d, D)).intro(*laws).generalize(*COUPLED))


def prove_cancellation(b):
    a, t, r, d = "a", "t", "r", "d"
    h, inv = eq(mul(a, r), O), eq(mul(t, a), I)
    point = b["mul_one"].at(r).symm().then(
        hyp(1, inv).symm().under(lambda z: mul(z, r)), b["mul_assoc"].at(t, a, r),
        hyp(0, h).under(lambda z: mul(t, z)), b["mul_zero"].at(t))
    answer = hyp(0, unit(a)).unpack(t, point.intro(h).generalize((r, R)))
    b.add("unit_regular", answer.intro(unit(a)).generalize((a, R)))

    # If a square-zero scalar were regular, the entire ring would collapse.
    law = regular(i(d))
    cancel = hyp(0, law)
    vanish = cancel.at(i(d)).apply(b["square_zero"].at(d))
    product0 = vanish.under(lambda z: mul(z, I)).then(b["zero_mul"].at(I))
    b.add("regular_nilpotent", cancel.at(I).apply(product0).intro(law).generalize((d, D)))


def prove_balance(b):
    s, e, f, l, x, c, W, k, d = "s", "e", "f", "l", "x", "c", "W", "k", "d"
    scope = (*BASIS_PAIR, (l, COV), (x, V), (c, COV), (W, PAIR_RATE))
    exact, flat = law(s, e, f, l, x, c, W), stationary(l, x)
    valid, zero = regular(app(c, x)), vanishes(s, e, f, W)
    y = app(l, x)
    div = divergence(s, e, f, W, k)
    other = b["constant_expansion"].at(l, x).apply(hyp(0, flat)).at(k, d)
    compare = hyp(1, exact).at(k, d).symm().then(other)
    result = b["slope_unique"].at(y, mul(app(c, x), div), y, O).apply(
        compare.generalize((d, D)))
    cancel = hyp(2, valid).at(div).apply(result)
    b.add("conservation_of_regular", cancel.generalize((k, V)).intro(
        valid, exact, flat).generalize(*scope))
    product0 = hyp(0, zero).at(k).under(lambda z: mul(app(c, x), z)).then(
        b["mul_zero"].at(app(c, x)))
    back = hyp(1, exact).at(k, d).then(product0.under(lambda t: affine(y, t, d)),
                                       b["constant_affine"].at(y, d))
    b.add("stationary_from_conservation", back.generalize((k, V), (d, D)).intro(
        exact, zero).generalize(*scope))


def prove_energy(b):
    s, e, f, q, F, B, A, z, l, x, c, S, U, W = scope = tuple(n for n, _ in COUPLED)
    laws = (*inputs(*scope), stationary(c, x), stationary(l, x), unit(app(c, x)))
    known = assumptions(laws)
    exact = b["field_balance"].at(*scope).apply(*known[:-2])
    valid = b["unit_regular"].at(app(c, x)).apply(known[-1])
    result = b["conservation_of_regular"].at(s, e, f, l, x, c, W).apply(valid, exact, known[-2])
    b.add("energy_momentum", result.intro(*laws).generalize(*COUPLED))


def develop(b):
    en.develop(b)
    prove_product(b)
    prove_constant(b)
    prove_cancellation(b)
    prove_balance(b)
    prove_energy(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
