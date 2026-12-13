"""Linear inverse transports along a single infinitesimal edge."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam
from . import algebra, infinitesimal
from .jets import beta_args
from .koszul import J, V, ext, signature, sub
from .metric import vector_vars
from .ring import R, add, mul, neg, vars_r
from .sdg import D, affine, i
from .summation import congr
from .trace import END, combination, linear
from .transport import advance, move

EDGE = (("L", END), ("d", D))


def outward(L, d):
    return lam("v", V, move("v", d, app(L, "v")))


def inward(L, d):
    return lam("v", V, advance("v", d, app(L, "v")))


def inverse(P, Q):
    return forall(vector_vars("v"), eq(app(P, app(Q, "v")), "v"))


def prove_scalar(b):
    x, y, a, p, c, q, r, d = "x", "y", "a", "p", "c", "q", "r", "d"
    t = i(d)
    point = b["neg_mul"].at(t, x).under(lambda u: add(y, u))
    change = b.add("negative_step", point.generalize((d, D), *vars_r(y, x)))
    # Multiplying a varying coefficient by d reads its value at the start.
    fixed = change.at(d, a, p).symm().then(
        b["neg_mul"].at(t, p).then(b["mul_neg"].at(t, p).symm()).under(
            lambda z: add(a, z))).under(lambda z: mul(t, z))
    freeze = b.add("move_fixed", fixed.then(b["affine_fixed"].at(d, a, neg(p))).generalize(
        (d, D), *vars_r(a, p)))
    step = b["add_assoc"].at(a, neg(p), p).then(
        b["add_neg"].at(p).under(lambda w: add(a, w)), b["add_zero_right"].at(a))
    b.add("restore", step.generalize(*vars_r(a, p)))
    # Expand a minus shift when both terms in it can vary.
    reduce = b["affine_fixed"].at(d, c, q).under(lambda w: sub(affine(a, p, d), w)).then(
        b["add_assoc"].at(a, mul(t, p), neg(mul(t, c))),
        b["mul_sub"].at(t, p, c).symm().under(lambda w: add(a, w)))
    b.add("moving_argument", reduce.generalize((d, D), *vars_r(a, p, c, q)))
    reduce = freeze.at(d, c, q).under(lambda w: add(sub(a, mul(t, p)), w)).then(
        b["add_assoc"].at(a, neg(mul(t, p)), mul(t, c)),
        b["add_comm"].at(neg(mul(t, p)), mul(t, c)).under(lambda w: add(a, w)),
        b["mul_sub"].at(t, c, p).symm().under(lambda w: add(a, w)))
    b.add("moving_inverse", reduce.generalize((d, D), *vars_r(a, p, c, q)))

    # Distributing I+cL over a vector combination.
    swap = b["dist"].at(c, p, mul(r, q)).then(
        b["swap_factor"].at(c, r, q).under(lambda z: add(mul(c, p), z)))
    value = swap.under(lambda w: add(add(x, mul(r, y)), w)).then(
        b["shuffle"].at(x, mul(r, y), mul(c, p), mul(r, mul(c, q))),
        b["dist"].at(r, y, mul(c, q)).symm().under(lambda z: add(add(x, mul(c, p)), z)))
    b.add("linear_step", value.generalize(*vars_r(c, x, p, r, y, q)))


def prove_step(b):
    d, x, y, j, L, a, k = "d", "x", "y", "j", "L", "a", "k"
    shifted = beta(combination(x, neg(i(d)), y), j).then(
        b["negative_step"].at(d, app(x, j), app(y, j)), beta(move(x, d, y), j).symm())
    convert = b.add("negative_advance", ext(j, shifted).generalize((d, D), *vector_vars(x, y)))
    law = linear(L, True)
    shift = convert.at(d, x, y).symm().under(lambda t: app(L, t)).then(
        hyp(0, law).at(x, neg(i(d)), y), convert.at(d, app(L, x), app(L, y)))
    b.add("linear_move", shift.generalize(*vector_vars(x, y)).intro(law).generalize(*EDGE))
    step = lam("v", V, combination("v", a, app(L, "v")))
    z = combination(x, k, y)
    open_step = beta_args(step, z, j).then(
        congr(lambda u, v: add(u, mul(a, v)), beta(z, j),
              hyp(0, law).at(x, k, y).under(lambda w: app(w, j))))
    curve = combination(app(L, x), k, app(L, y))
    raw = open_step.then(beta(curve, j).under(lambda t: add(add(
        app(x, j), mul(k, app(y, j))), mul(a, t))))
    result = combination(app(step, x), k, app(step, y))
    computed = raw.then(b["linear_step"].at(a, app(x, j), app(L, x, j), k, app(y, j), app(L, y, j)),
        congr(lambda u, v: add(u, mul(k, v)),
              beta_args(step, x, j).symm(), beta_args(step, y, j).symm()),
        beta(result, j).symm())
    both = b.add("step_linear", ext(j, computed).generalize(
        (x, V), (k, R), (y, V)).intro(law).generalize((L, END), (a, R)))
    change = beta(lam("v", V, combination("v", neg(i(d)), app(L, "v"))), x).then(
        convert.at(d, x, app(L, x)), beta(outward(L, d), x).symm())
    travel = ext(x, change).transport(lambda f: linear(f, True), both.at(L, neg(i(d))).apply(
        hyp(0, law)))
    b.add("outward_linear", travel.intro(law).generalize(*EDGE))
    b.add("inward_linear", both.at(L, i(d)).generalize(*EDGE))


def prove_inverse(b):
    L, d, x, j = "L", "d", "x", "j"
    P, Q, t = outward(L, d), inward(L, d), i(d)
    law = linear(L, True)
    X, p, q = app(x, j), app(L, x, j), app(L, app(L, x), j)
    for forward, backward, operation, name in (
        (P, Q, add, "inward_outward"), (Q, P, sub, "outward_inward")):
        raw = beta_args(backward, app(forward, x), j)
        first = beta_args(forward, x, j)
        if forward == P:
            step = b["linear_move"].at(L, d).apply(hyp(0, law)).at(x, app(L, x))
            fixed, last = b["move_fixed"].at(d, p, q), b["restore"].at(X, mul(t, p))
        else:
            step = hyp(0, law).at(x, t, app(L, x))
            fixed, last = b["affine_fixed"].at(d, p, q), b["undo"].at(X, mul(t, p))
        next_value = beta(forward, x).under(lambda v: app(L, v, j)).then(
            step.under(lambda v: app(v, j)), beta(step.goal[2], j)).under(lambda z: mul(t, z))
        answer = raw.then(congr(operation, first, next_value.then(fixed)), last)
        b.add(name, ext(j, answer).generalize((x, V)).intro(law).generalize(*EDGE))


def develop(b):
    algebra.develop(b)
    infinitesimal.develop(b)
    prove_scalar(b)
    prove_step(b)
    prove_inverse(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
