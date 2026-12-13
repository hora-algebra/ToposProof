"""A flat vacuum solution with zero cosmological constant on four coordinates."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, lam, witness
from . import lorentz, transport as tr
from .connection import along
from .conservation import field, regular, stationary
from .contraction import ricci_operator
from .fans import conjunction
from .four import finite, system
from .holonomy import edge
from .jets import beta_args
from .koszul import GRAM, HALF, J, V, ext, signature, sub
from .metric import PAIR, SUM, pairing, spacetime_metric, vector_vars
from .metric_field import metric_connection, represents
from .multilinear import multilinear
from .rates import scalar
from .ring import I, O, R, add, mul, vars_r
from .sdg import D, i
from .summation import congr
from .trace import BASIS, COORDS, combination, diagonal, frame, linear
from .trace_field import ricci_field, scalar_field
from .transport import advance, move
from .variation import abstract, curvature_field
from .vectors import ZERO

GAMMA = abstract(vector_vars("p", "a", "r"), ZERO)
CURVE = abstract(vector_vars("p", "a", "b", "r"), ZERO)
RICCI = abstract(vector_vars("p", "v", "w"), O)
FLAT = lam("p", V, O)
UNIT = lam("p", V, I)
KERNEL = lam("v", V, ZERO)
DATA = (("s", SUM), ("e", BASIS), ("g", GRAM))


def constant(g):
    return lam("p", V, g)


def prove_zero(b):
    x, j, v, a, d, p, k, w = "x", "j", "v", "a", "d", "p", "k", "w"
    plain = b["mul_zero"].at(k).under(lambda t: sub(x, t)).then(
        b["neg_zero"].under(lambda t: add(x, t)), b["add_zero_right"].at(x))
    sub_zero = b.add("flat_displacement", plain.generalize(*vars_r(x, k)))
    shift = beta(move(v, d, ZERO), j).then(
        beta(ZERO, j).under(lambda t: sub(app(v, j), mul(i(d), t))), sub_zero.at(app(v, j), i(d)))
    back = b.add("move_zero", ext(j, shift).generalize((v, V), (d, D)))
    result = beta_args(GAMMA, p, a, v).under(lambda t: move(v, d, t)).then(back.at(v, d))
    b.add("flat_edge", result.generalize(*vector_vars(p, a), (d, D), (v, V)))

    both = beta(combination(ZERO, k, ZERO), j).then(
        congr(lambda u, r: add(u, mul(k, r)), beta(ZERO, j), beta(ZERO, j)),
        b["add_zero"].at(mul(k, O)), b["mul_zero"].at(k), beta(ZERO, j).symm())
    collapse = b.add("combine_zero", ext(j, both).generalize((k, R)))
    def linear_slot(left):
        def evaluate(z):
            return beta_args(GAMMA, p, a, z) if left else beta_args(GAMMA, p, z, a)
        return evaluate(combination(v, k, w)).then(collapse.at(k).symm(),
            congr(lambda u, t: combination(u, k, t), evaluate(v).symm(), evaluate(w).symm())
            ).generalize((a, V), (v, V), (k, R), (w, V))
    bilinear = linear_slot(False).both(linear_slot(True)).generalize((p, V))
    torsion = beta_args(GAMMA, p, a, v).then(beta_args(GAMMA, p, v, a).symm()).generalize(
        *vector_vars(p, a, v))
    b.add("flat_symmetry", bilinear.both(torsion))


def prove_parallel(b):
    B, x, a, v, w, d = "B", "x", "a", "v", "w", "d"
    form = constant(B)
    y = advance(x, d, a)
    fixed = b["flat_edge"].at(x, a, d)
    law = congr(lambda f, r, t: app(f, r, t), beta(form, y), fixed.at(v), fixed.at(w)).then(
        beta(form, x).symm().under(lambda f: app(f, v, w)))
    parallel = law.generalize(*vector_vars(x, a), (d, D), *vector_vars(v, w))
    ok = b["flat_symmetry"]
    b.add("constant_connection", ok.first().both(ok.second().both(parallel)).generalize((B, PAIR)))


def prove_square(b):
    x, a, t, c, r, j, d, e = "x", "a", "t", "c", "r", "j", "d", "e"
    rx, K, G = app(r, j), "K", "G"
    zero = forall([*vector_vars(a, r), (j, J)], eq(app(G, a, r, j), O))
    nearby = forall([(a, V), (d, D), *vector_vars(t, r), (j, J)], eq(app(K, a, d, t, r, j), O))
    first = hyp(1, zero).at(a, r, j)
    second = hyp(0, nearby).at(a, d, advance(t, d, c), move(r, d, app(G, a, r)), j)
    side = congr(lambda u, z: sub(sub(rx, mul(i(d), u)), mul(i(e), z)), first, second).then(
        b["flat_displacement"].at(sub(rx, mul(i(d), O)), i(e)),
        b["flat_displacement"].at(rx, i(d)))
    args = (*vector_vars(a, t, c, r), (j, J), (d, D), (e, D))
    context = ((G, tr.GAMMA), (K, tr.NEARBY))
    route = b.add("zero_route", side.generalize(*args).intro(zero, nearby).generalize(*context))
    value = route.at(G, K).apply(hyp(1, zero), hyp(0, nearby))
    de = mul(i(d), i(e))
    left = congr(sub, value.at(t, a, c, r, j, e, d), value.at(a, t, c, r, j, d, e)).then(
        b["add_neg_right"].at(rx), b["mul_zero"].at(de).symm())
    measured = b.add("zero_discrepancy", left.generalize(*args).intro(
        zero, nearby).generalize(*context))
    actual = along(GAMMA, x)
    base = beta_args(GAMMA, x, a, r, j).generalize(*vector_vars(a, r), (j, J))
    far = beta_args(actual, a, d).under(lambda f: app(f, t, r, j)).then(
        beta_args(GAMMA, advance(x, d, a), t, r, j)).generalize(
            (a, V), (d, D), *vector_vars(t, r), (j, J))
    same = measured.at(app(GAMMA, x), actual).apply(base, far)
    step = b.add("flat_observation", same.generalize((x, V)))
    right = beta_args(CURVE, x, a, t, r, j).under(lambda z: mul(de, z))
    law = step.at(x, a, t, c, r, j, d, e).then(right.symm()).generalize((x, V), *args)
    b.add("flat_curvature", law)



def prove_traces(b):
    s, X, q, j, v, w, x, B = "s", "X", "q", "j", "v", "w", "x", "B"
    l, regular = linear(s), frame(s, X, q)
    terms = diagonal(X, q, KERNEL)
    def annihilate(f, lin):
        return b["form_zero"].at(f).apply(lin)
    row = beta(terms, j).then(beta(KERNEL, app(X, j)).under(lambda z: app(q, j, z)),
        annihilate(app(q, j), hyp(0, regular).first().at(j)), beta(ZERO, j).symm())
    value = ext(j, row).under(lambda t: app(s, t)).then(annihilate(s, hyp(1, l)))
    law = value.intro(regular).generalize((X, BASIS), (q, COORDS))
    trace_zero = b.add("zero_trace", law.intro(l).generalize((s, SUM)))
    actual = trace_zero.at(s).apply(hyp(1, l))

    L, y = ricci_operator(app(CURVE, x), v, w), "y"
    point = beta(L, y).then(beta_args(CURVE, x, y, w, v), beta(KERNEL, y).symm())
    through = ext(y, point).under(lambda t: app(s, diagonal(X, q, t))).then(
        actual.at(X, q).apply(hyp(0, regular)), beta_args(RICCI, x, v, w).symm())
    # The frame premise sits inside all three vector quantifiers.
    result = through.intro(regular).generalize(*vector_vars(x, v, w), (X, BASIS), (q, COORDS))
    b.add("flat_ricci", result.intro(l).generalize((s, SUM)))

    H = constant(B)
    vanish = eq(app(B, v, ZERO), O)
    vanishing = forall(vector_vars(v), vanish)
    raised = congr(lambda f, t: app(f, v, t), beta(H, x), beta(KERNEL, w)).then(
        hyp(0, vanishing).at(v), beta_args(RICCI, x, v, w).symm())
    at = trace_zero.at(s).apply(hyp(1, l))
    evaluated = beta(FLAT, x).symm().transport(
        lambda t: scalar(s, app(H, x), app(RICCI, x), t),
        witness(scalar(s, app(H, x), app(RICCI, x), O), KERNEL,
                raised.generalize(*vector_vars(v, w)).both(at)))
    b.add("flat_scalar", evaluated.generalize((x, V)).intro(l, vanishing).generalize(
        (s, SUM), (B, PAIR)))


def prove_scalar(b):
    s, g, v, x, k, y = "s", "g", "v", "x", "k", "y"
    h = linear(s)
    B = "B"
    bilinear = multilinear(B, 2, False)
    f = lam("r", V, app(B, v, "r"))
    slot = hyp(0, bilinear).second()
    step = beta(f, combination(x, k, y)).then(slot.at(v, x, k, y),
        congr(lambda a, t: add(a, mul(k, t)), beta(f, x).symm(), beta(f, y).symm()))
    linearity = step.generalize((x, V), (k, R), (y, V))
    zero = beta(f, ZERO).symm().then(b["form_zero"].at(f).apply(linearity))
    right = b.add("bilinear_zero_right", zero.generalize((v, V)).intro(bilinear).generalize((B, PAIR)))
    form = pairing(s, g)
    vanishes = right.at(form).apply(b["gram_bilinear"].at(s, g).apply(hyp(0, h)))
    scalar_value = b["flat_scalar"].at(s, form).apply(hyp(0, h), vanishes)
    b.add("constant_scalar", scalar_value.intro(h).generalize((s, SUM), (g, GRAM)))


def prove_vacuum(b):
    B, x, v, w = "B", "x", "v", "w"
    z = beta(FLAT, x)
    cancel = congr(lambda a, t: sub(a, mul(HALF, t)), z, z).then(
        b["flat_displacement"].at(O, HALF))
    value = app(constant(B), x, v, w)
    lhs = congr(lambda u, t: add(u, mul(t, value)), beta_args(RICCI, x, v, w), cancel).then(
        b["add_zero"].at(mul(O, value)), b["zero_mul"].at(value))
    rhs = beta_args(RICCI, x, v, w).under(lambda r: mul(app(UNIT, x), r)).then(
        b["mul_zero"].at(app(UNIT, x)))
    b.add("constant_vacuum", lhs.then(rhs.symm()).generalize((B, PAIR), *vector_vars(x, v, w)))



def conditions(s, e, g):
    x = "x"
    B, G = constant(pairing(s, g)), constant(g)
    return (system(s, e), forall([(x, V)], spacetime_metric(s, app(G, x))),
            represents(s, G, B), metric_connection(B, GAMMA), curvature_field(GAMMA, CURVE),
            ricci_field(s, CURVE, RICCI), scalar_field(s, B, RICCI, FLAT),
            field(B, RICCI, FLAT, FLAT, UNIT, RICCI),
            forall([(x, V)], conjunction([stationary(UNIT, x), stationary(FLAT, x),
                                          regular(app(UNIT, x))])))


def solution():
    return exists("s", SUM, exists("e", BASIS, exists("g", GRAM,
                  conjunction(conditions("s", "e", "g")))))


def prove_model(b):
    s, e, g, x, k, d, r = "s", "e", "g", "x", "k", "d", "r"
    def fixed(z):
        return beta(z, advance(x, d, k)).then(beta(z, x).symm()).generalize((k, V), (d, D))
    zero = eq(mul(app(UNIT, x), r), O)
    one = beta(UNIT, x).under(lambda t: mul(t, r)).then(b["mul_one"].at(r))
    cancel = one.symm().then(hyp(0, zero)).intro(zero).generalize((r, R))
    rates = fixed(UNIT).both(fixed(FLAT).both(cancel)).generalize((x, V))

    data, metric = system(s, e), spacetime_metric(s, g)
    B, G = pairing(s, g), constant(g)
    time = beta(G, x).symm().transport(lambda a: spacetime_metric(s, a), hyp(0, metric))
    pair = beta(constant(B), x).then(beta(G, x).symm().under(lambda a: pairing(s, a)))
    l = hyp(1, data).first()
    result = lorentz.collect([hyp(1, data), time.generalize((x, V)), pair.generalize((x, V)),
        b["constant_connection"].at(B), b["flat_curvature"], b["flat_ricci"].at(s).apply(l),
        b["constant_scalar"].at(s, g).apply(l), b["constant_vacuum"].at(B), rates])
    model = b.add("flat_spacetime", result.intro(data, metric).generalize(*DATA))
    goal = solution()
    known = b["lorentz_from_four"].apply(hyp(0, finite()))
    frame = hyp(0, known.goal[3])
    some = hyp(0, frame.goal[3])
    given = hyp(0, some.goal[3])
    example = model.at(s, e, g).apply(given.first(), given.second())
    proof = witness(goal, s, witness(goal[3], e, witness(goal[3][3], g, example)))
    answer = known.unpack(s, frame.unpack(e, some.unpack(g, proof)))
    b.add("vacuum_from_four", answer.intro(finite()))



def develop(b):
    b.include(lorentz.book())
    prove_zero(b)
    prove_parallel(b)
    prove_square(b)
    prove_traces(b)
    prove_scalar(b)
    prove_vacuum(b)
    prove_model(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
