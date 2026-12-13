"""Linearity in coordinates and additive operations on vectors."""
from prooflib import app, beta, eq, forall, hyp, lam
from .koszul import J, V, ext, sub
from .metric import vector_vars
from .ring import I, O, R, add, mul, neg
from .summation import congr, plus, scale
from .trace import COV, END, combination, linear

ZERO = lam("n", J, O)


def minus(x, y):
    return lam("n", J, sub(app(x, "n"), app(y, "n")))


def alternating(a, b, c, d):
    return sub(add(a, b), add(c, d))


def components(L, j):
    return lam("u", V, app(L, "u", j))


def prove_vector(b):
    x, y, j, t, v = "x", "y", "j", "t", "v"
    a = app(x, j)
    z = b["neg_mul"].at(I, t).then(b["mul_one"].at(t).under(neg))
    neg_one = b.add("negative_unit", z.generalize((t, R)))
    for name, r, term, unit in (("sum", I, plus, b["mul_one"]),
                                 ("difference", neg(I), minus, neg_one)):
        step = beta(combination(x, r, y), j).then(
            unit.at(app(y, j)).under(lambda z: add(a, z)), beta(term(x, y), j).symm())
        rewrite = b.add("vector_" + name, ext(j, step).generalize(*vector_vars(x, y)))
        f = "f"
        linearity = linear(f)
        push = rewrite.at(x, y).symm().under(lambda t: app(f, t)).then(
            hyp(0, linearity).at(x, r, y),
            unit.at(app(f, y)).under(lambda z: add(app(f, x), z)))
        b.add("form_" + name, push.generalize(*vector_vars(x, y)).intro(
            linearity).generalize((f, COV)))

    pair = plus(ZERO, v)
    start = beta(pair, j).then(beta(ZERO, j).under(lambda z: add(z, app(v, j))),
                               b["add_zero"].at(app(v, j)))
    zero_add = b.add("vector_zero_add", ext(j, start).generalize((v, V)))
    law = b["form_sum"].at(f).apply(hyp(0, linearity)).at(ZERO, ZERO)
    step = law.symm().then(zero_add.at(ZERO).under(lambda z: app(f, z)),
                           b["add_zero"].at(app(f, ZERO)).symm())
    vanishes = b.add("form_zero", b["cancel_right"].at(app(f, ZERO), O, app(f, ZERO)).apply(
        step).intro(linearity).generalize((f, COV)))
    adjust = beta(combination(ZERO, t, v), j).then(
        beta(ZERO, j).under(lambda z: add(z, mul(t, app(v, j)))),
        b["add_zero"].at(mul(t, app(v, j))), beta(scale(t, v), j).symm())
    homogeneous = ext(j, adjust).symm().under(lambda z: app(f, z)).then(
        hyp(0, linearity).at(ZERO, t, v),
        vanishes.at(f).apply(hyp(0, linearity)).under(lambda z: add(z, mul(t, app(f, v)))),
        b["add_zero"].at(mul(t, app(f, v))))
    b.add("form_scale", homogeneous.generalize((t, R), (v, V)).intro(
        linearity).generalize((f, COV)))


def prove_coordinate(b):
    L, j, x, k, y = "L", "j", "x", "k", "y"
    f, h = components(L, j), linear(L, True)
    step = hyp(0, h).at(x, k, y)
    claim = beta(f, combination(x, k, y)).then(
        step.under(lambda t: app(t, j)), beta(step.goal[2], j),
        congr(lambda a, c: add(a, mul(k, c)), beta(f, x).symm(), beta(f, y).symm()))
    linearity = b.add("component_linear", claim.generalize((x, V), (k, R), (y, V)).intro(
        h).generalize((L, END), (j, J)))
    for name, term, op in (("sum", plus, add), ("difference", minus, sub)):
        action = b["form_" + name].at(f).apply(
            linearity.at(L, j).apply(hyp(0, h))).at(x, y)
        point = beta(f, term(x, y)).symm().then(action, congr(op, beta(f, x), beta(f, y)))
        b.add("component_" + name, point.generalize(
            *vector_vars(x, y), (j, J)).intro(h).generalize((L, END)))


def prove_alternating(bk):
    L, x, j, a, b, c, d = "L", "x", "j", "a", "b", "c", "d"
    h = linear(L, True)
    values = (a, b, c, d)
    premise = forall([(j, J)], eq(app(x, j), alternating(*(app(w, j) for w in values))))
    p, q = plus(a, b), plus(c, d)
    point = beta(minus(p, q), j).then(congr(sub, beta(p, j), beta(q, j)),
                                          hyp(0, premise).at(j).symm())
    valid = hyp(1, h)
    total = bk["component_sum"].at(L).apply(valid)
    result = ext(j, point).symm().under(lambda z: app(L, z, j)).then(
        bk["component_difference"].at(L).apply(valid).at(p, q, j),
        congr(sub, total.at(a, b, j), total.at(c, d, j)))
    bk.add("apply_alternation", result.generalize((j, J)).intro(
        h, premise).generalize((L, END), *vector_vars(x, *values)))


def develop(b):
    prove_vector(b)
    prove_coordinate(b)
    prove_alternating(b)
