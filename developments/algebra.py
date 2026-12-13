"""Small additive and multiplicative lemmas used by the geometry books."""
from prooflib import eq, hyp
from .koszul import prove_polarization, sub
from .ring import O, R, add, mul, neg, prove_arithmetic, prove_ring, vars_r


def cancellation(b):
    x, y, z, t = "x", "y", "z", "t"
    comm, assoc = b["add_comm"], b["add_assoc"]
    zero, right = b["add_zero"], b["add_zero_right"]
    inverse, inv = b["add_neg"], b["add_neg_right"]
    undo = b["undo"]
    same = eq(add(x, z), add(y, z))
    b.add("cancel_right", undo.at(x, z).symm().then(
        hyp(0, same).under(lambda w: sub(w, z)), undo.at(y, z)).intro(same).generalize(
            *vars_r(x, y, z)))
    same = eq(add(x, y), O)
    only = b.add("negative_of", b["cancel_right"].at(x, neg(y), y).apply(
        hyp(0, same).then(inverse.at(y).symm())).intro(same).generalize(*vars_r(x, y)))
    nn = b.add("neg_neg", only.at(x, neg(x)).apply(inv.at(x)).symm().generalize((x, R)))
    b.add("neg_zero", only.at(O, O).apply(zero.at(O)).symm())
    zero_pair = b["shuffle"].at(neg(x), neg(y), x, y).then(
        inverse.at(x).under(lambda u: add(u, add(neg(y), y))),
        zero.at(add(neg(y), y)), inverse.at(y))
    na = b.add("neg_add", only.at(add(neg(x), neg(y)), add(x, y)).apply(
        zero_pair).symm().generalize(*vars_r(x, y)))
    # The order-reversal identities are useful for comparing two routes.
    ns = b.add("neg_sub", na.at(x, neg(y)).then(
        nn.at(y).under(lambda a: add(neg(x), a)), comm.at(neg(x), y)).generalize(*vars_r(x, y)))
    b.add("sub_sum", na.at(y, z).under(lambda a: add(x, a)).then(
        assoc.at(x, neg(y), neg(z)).symm()).generalize(*vars_r(x, y, z)))
    diff = b.add("difference_pair", na.at(z, t).under(lambda a: add(add(x, y), a)).then(
        b["shuffle"].at(x, y, neg(z), neg(t))).generalize(*vars_r(x, y, z, t)))
    b.add("remove_common", diff.at(x, y, x, z).then(
        inv.at(x).under(lambda a: add(a, sub(y, z))), zero.at(sub(y, z))).generalize(
            *vars_r(x, y, z)))
    b.add("remove_tail", diff.at(x, z, y, z).then(
        inv.at(z).under(lambda a: add(sub(x, y), a)), right.at(sub(x, y))).generalize(
            *vars_r(x, y, z)))
    b.add("sub_common", b["remove_common"].at(x, neg(y), neg(z)).then(
        nn.at(z).under(lambda a: add(neg(y), a)), comm.at(neg(y), z)).generalize(*vars_r(x, y, z)))
    b.add("sub_pair", ns.at(z, t).under(lambda a: add(sub(x, y), a)).then(
        comm.at(t, neg(z)).under(lambda a: add(sub(x, y), a)),
        b["shuffle"].at(x, neg(y), neg(z), t),
        comm.at(neg(y), t).under(lambda a: add(sub(x, z), a))).generalize(*vars_r(x, y, z, t)))


def signed_products(b):
    x, y, z = "x", "y", "z"
    vanishes = b["dist"].at(x, neg(y), y).symm().then(
        b["add_neg"].at(y).under(lambda a: mul(x, a)), b["mul_zero"].at(x))
    mn = b.add("mul_neg", b["negative_of"].at(mul(x, neg(y)), mul(x, y)).apply(
        vanishes).generalize(*vars_r(x, y)))
    nm = b.add("neg_mul", b["mul_comm"].at(neg(x), y).then(
        mn.at(y, x), b["mul_comm"].at(y, x).under(neg)).generalize(*vars_r(x, y)))
    b.add("mul_sub", b["dist"].at(x, y, neg(z)).then(
        mn.at(x, z).under(lambda a: add(mul(x, y), a))).generalize(*vars_r(x, y, z)))
    b.add("sub_mul", b["dist_right"].at(x, neg(y), z).then(
        nm.at(y, z).under(lambda a: add(mul(x, z), a))).generalize(*vars_r(x, y, z)))
    b.add("commute_first", b["mul_assoc"].at(x, y, z).symm().then(
        b["mul_comm"].at(x, y).under(lambda a: mul(a, z))).generalize(*vars_r(x, y, z)))


def develop(b):
    prove_ring(b)
    prove_arithmetic(b)
    prove_polarization(b)
    cancellation(b)
    signed_products(b)
