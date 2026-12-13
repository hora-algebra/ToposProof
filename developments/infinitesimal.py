"""KL tests for products of independent infinitesimals."""
from prooflib import app, arr, beta, eq, exists, forall, hyp, lam
from .ring import O, R, add, mul, vars_r
from .sdg import D, LINE, expands, i, prove_kl

SQUARE = arr(D, D, R)


def mixed(d, e, x):
    return mul(mul(i(d), i(e)), x)


def prove_freeze(b):
    d, a, u = "d", "a", "u"
    x = i(d)
    vanished = b["mul_assoc"].at(x, x, u).symm().then(
        b["square_zero"].at(d).under(lambda t: mul(t, u)), b["zero_mul"].at(u))
    b.add("square_term", vanished.generalize((d, D), (u, R)))
    affine_fixed = b["dist"].at(x, a, mul(x, u)).then(
        b["square_term"].at(d, u).under(lambda t: add(mul(x, a), t)),
        b["add_zero_right"].at(mul(x, a)))
    fix = b.add("affine_fixed", affine_fixed.generalize((d, D), *vars_r(a, u)))

    o, f = "o", "f"
    origin = eq(i(o), O)
    pair = b["KL"].first().at(f)
    some = hyp(0, exists(u, R, expands(f, a, u)))
    h = hyp(0, expands(f, a, u))
    at_o = h.at(o).then(hyp(2, origin).under(lambda t: add(a, mul(t, u))),
                        b["zero_mul"].at(u).under(lambda t: add(a, t)),
                        b["add_zero_right"].at(a))
    result = h.at(d).under(lambda t: mul(x, t)).then(
        fix.at(d, a, u), at_o.symm().under(lambda t: mul(x, t)))
    fixed = pair.unpack(a, some.unpack(u, result.generalize((d, D))))
    freeze = b.add("freeze", fixed.intro(origin).generalize((o, D), (f, LINE)))

    # A mixed factor may be taken outside any smooth test function.
    e, p = "e", "p"
    y = i(e)
    first = lam("s", D, app(p, "s", e))
    second = lam("s", D, app(p, o, "s"))

    def at_zero(curve, t):
        return beta(curve, t).symm().under(lambda v: mul(i(t), v)).then(
            freeze.at(o, curve).apply(hyp(0, origin)).at(t),
            beta(curve, o).under(lambda v: mul(i(t), v)))

    fe = at_zero(first, d).under(lambda t: mul(y, t))
    fd = at_zero(second, e).under(lambda t: mul(x, t))
    z, w = app(p, d, e), app(p, o, e)
    assoc, commute = b["mul_assoc"], b["commute_first"]
    total = commute.at(y, x, z).symm().then(
        fe, commute.at(y, x, w), assoc.at(x, y, w), fd, assoc.at(x, y, app(p, o, o)).symm())
    b.add("freeze_square", total.generalize((d, D), (e, D)).intro(origin).generalize(
        (o, D), (p, SQUARE)))


def prove_unique(b):
    x, y, d, e = "x", "y", "d", "e"
    same = forall([(d, D)], eq(mul(i(d), x), mul(i(d), y)))
    law = hyp(0, same).at(d).under(lambda a: add(O, a)).generalize((d, D))
    cancel = b.add("coefficient_unique", b["slope_unique"].at(O, x, O, y).apply(
        law).intro(same).generalize(*vars_r(x, y)))
    together = forall([(d, D), (e, D)], eq(mixed(d, e, x), mixed(d, e, y)))
    peel = b["mul_assoc"].at(i(d), i(e), x).symm().then(
        hyp(0, together).at(d, e), b["mul_assoc"].at(i(d), i(e), y))
    once = cancel.at(mul(i(e), x), mul(i(e), y)).apply(peel.generalize((d, D)))
    both = cancel.at(x, y).apply(once.generalize((e, D)))
    b.add("mixed_unique", both.intro(together).generalize(*vars_r(x, y)))


def develop(b):
    prove_kl(b)
    prove_freeze(b)
    prove_unique(b)
