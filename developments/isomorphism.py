"""Isomorphism of two spaces over the same scalars preserves indecomposability."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, forall, hyp, lam, subst, witness
from .complement import context
from .finite import (FIRST, SECOND, W, idempotent, indecomposable, inverse_pair,
                     is_identity, is_zero, isomorphic, nonzero, primitive, respects,
                     vanishes)
from .line import cases, left, right
from .linear import conj, iff, smul, space
from .ring import I, R, add, mul
from .splitting import V, plus, vs


def pair():
    """Two spaces over the same scalars. Names in the second begin with w."""
    spec = space()
    spec["sorts"].append("W")
    spec["operations"].update(wzero=W, wplus=arr(W, W, W), wneg=arr(W, W),
                              wsmul=arr(R, W, W))
    x, y, z, a, r = "x", "y", "z", "a", "r"
    ws = [(x, W), (y, W), (z, W)]
    plus_w, scale = SECOND.sum, SECOND.scale
    spec["axioms"].update({
        "w_zero": forall(ws[:1], eq(plus_w("wzero", x), x)),
        "w_neg": forall(ws[:1], eq(plus_w(app("wneg", x), x), "wzero")),
        "w_comm": forall(ws[:2], eq(plus_w(x, y), plus_w(y, x))),
        "w_assoc": forall(ws, eq(plus_w(plus_w(x, y), z), plus_w(x, plus_w(y, z)))),
        "w_unit": forall(ws[:1], eq(scale(I, x), x)),
        "w_action": forall([(a, R), (r, R), (x, W)],
                           eq(scale(mul(a, r), x), scale(a, scale(r, x)))),
        "w_sum_scale": forall([(a, R), (r, R), (x, W)],
                              eq(scale(add(a, r), x), plus_w(scale(a, x), scale(r, x)))),
        "w_scale_sum": forall([(a, R), *ws[:2]],
                              eq(scale(a, plus_w(x, y)), plus_w(scale(a, x), scale(a, y)))),
    })
    return spec


def prove_reflexivity(b):
    x, y, a = "x", "y", "a"
    one = lam("t", V, "t")
    adds = beta(one, plus(x, y)).then(
        beta(one, x).symm().under(lambda t: plus(t, y)),
        beta(one, y).symm().under(lambda t: plus(app(one, x), t)))
    scales = beta(one, smul(a, x)).then(beta(one, x).symm().under(lambda t: smul(a, t)))
    lin = adds.generalize(*vs(x, y)).both(scales.generalize((a, R), (x, V)))
    back = beta(one, app(one, x)).then(beta(one, x)).generalize(*vs(x))
    goal = isomorphic(FIRST, FIRST)
    inner = witness(subst(goal[3], goal[1], one), one, lin.both(back.both(back)))
    b.add("iso_refl", witness(goal, one, inner))


def prove_symmetry(b):
    """The inverse of a linear map is linear. No law of the operations is used."""
    f, h, x, y, a = "f", "h", "x", "y", "a"
    p = inverse_pair(f, h)
    hp = hyp(0, p)
    lin, back, forth = hp.first(), hp.second().first(), hp.second().second()
    hx, hy = app(h, x), app(h, y)
    adds = forth.at(x).symm().under(lambda u: app(h, SECOND.sum(u, y))).then(
        forth.at(y).symm().under(lambda u: app(h, SECOND.sum(app(f, hx), u))),
        lin.first().at(hx, hy).symm().under(lambda u: app(h, u)), back.at(plus(hx, hy)))
    scales = forth.at(x).symm().under(lambda u: app(h, SECOND.scale(a, u))).then(
        lin.second().at(a, hx).symm().under(lambda u: app(h, u)), back.at(smul(a, hx)))
    result = adds.generalize((x, W), (y, W)).both(scales.generalize((a, R), (x, W)))
    turned = b.add("inverse_symm", result.both(forth.both(back)).intro(p).generalize(
        (f, arr(V, W)), (h, arr(W, V))))

    source, goal = isomorphic(), isomorphic(SECOND, FIRST)
    inner = witness(subst(goal[3], goal[1], h), f, turned.at(f, h).apply(hp))
    b.add("iso_symm", hyp(0, source).unpack(f, hyp(0, source[3]).unpack(
        h, witness(goal, h, inner))).intro(source))


def prove_transport(b, prefix, s, t, laws):
    """A linear bijection f with linear inverse h carries both conditions from s to t."""
    f, h, g, x, y, a = "f", "h", "g", "x", "y", "a"
    zero_s, zero_t, neg, assoc, minus_t = laws
    maps = ((f, arr(s.sort, t.sort)), (h, arr(t.sort, s.sort)))

    # Preservation of zero uses the group laws of the target.
    lin = respects(f, s, t)
    z = app(f, s.zero)
    twice = hyp(0, lin).first().at(s.zero, s.zero).symm().then(
        b[zero_s].at(s.zero).under(lambda u: app(f, u)))
    small = b[zero_t].at(z).symm().then(
        b[neg].at(z).symm().under(lambda u: t.sum(u, z)),
        b[assoc].at(app(minus_t, z), z, z),
        twice.under(lambda u: t.sum(app(minus_t, z), u)), b[neg].at(z))
    map_zero = b.add(prefix + "_zero", small.intro(lin).generalize(maps[0])).at(f)

    p, prim = conj(inverse_pair(f, h, s, t), respects(h, t, s)), primitive(s)
    both = conj(respects(g, t, t), idempotent(g, t))
    hp, hv, hg = context(p, prim, both)
    lin, forth, inv = hp.first().first(), hp.first().second().second(), hp.second()

    def through(u):
        return app(h, app(g, u))

    k = lam("t", s.sort, through(app(f, "t")))

    def value(u):
        return beta(k, u)

    fx, fy = app(f, x), app(f, y)
    adds = value(s.sum(x, y)).then(
        lin.first().at(x, y).under(through),
        hg.first().first().at(fx, fy).under(lambda u: app(h, u)),
        inv.first().at(app(g, fx), app(g, fy)),
        value(x).symm().under(lambda u: s.sum(u, through(fy))),
        value(y).symm().under(lambda u: s.sum(app(k, x), u)))
    scales = value(s.scale(a, x)).then(
        lin.second().at(a, x).under(through),
        hg.first().second().at(a, fx).under(lambda u: app(h, u)),
        inv.second().at(a, app(g, fx)),
        value(x).symm().under(lambda u: s.scale(a, u)))
    squares = value(app(k, x)).then(
        value(x).under(lambda u: through(app(f, u))), forth.at(app(g, fx)).under(through),
        hg.second().at(fx).under(lambda u: app(h, u)), value(x).symm())
    conjugate = adds.generalize((x, s.sort), (y, s.sort)).both(
        scales.generalize((a, R), (x, s.sort))).both(squares.generalize((x, s.sort)))
    decided = hv.at(k).apply(conjugate)

    # The conjugate sends h(y) to h(g(y)).
    hy, gy = app(h, y), app(g, y)

    def recover(case, finish):
        hp, _, _, hk = context(p, prim, both, case)
        forth = hp.first().second().second()
        inside = forth.at(y).symm().under(through).then(value(hy).symm(), hk.at(hy))
        last = finish(hp.first().first(), forth)
        return forth.at(gy).symm().then(
            inside.under(lambda u: app(f, u)), last).generalize((y, t.sort))

    zero = recover(is_zero(k, s), lambda lin, _: map_zero.apply(lin))
    one = recover(is_identity(k, s), lambda _, forth: forth.at(y))
    split = cases(decided, left(zero, one.goal), right(zero.goal, one))
    b.add(prefix + "_primitive", split.intro(both).generalize(
        (g, arr(t.sort, t.sort))).intro(p, prim).generalize(*maps))

    # x = h(f(x)) = h(0) = h(f(0)) = 0.
    hp, hn, hz = context(p, nonzero(s), vanishes(t))
    back = hp.first().second().first()
    null = back.at(x).symm().then(
        hz.at(fx).then(map_zero.apply(hp.first().first()).symm()).under(
            lambda u: app(h, u)), back.at(s.zero))
    b.add(prefix + "_nonzero", hn.apply(null.generalize((x, s.sort))).intro(
        p, nonzero(s), vanishes(t)).generalize(*maps))


def prove_isomorphism(b):
    f, h = "f", "h"
    prove_reflexivity(b)
    prove_symmetry(b)
    prove_transport(b, "to", FIRST, SECOND, ("v_zero", "w_zero", "w_neg", "w_assoc", "wneg"))
    prove_transport(b, "from", SECOND, FIRST, ("w_zero", "v_zero", "v_neg", "v_assoc", "vneg"))
    iso = isomorphic()

    def both_ways(prop, transfer):
        """Eliminate the two maps, then transfer along each of them."""
        def implication(prefix, s, t):
            p = inverse_pair(f, h)
            hp, hs = context(p, prop(s))
            turned = b["inverse_symm"].at(f, h).apply(hp)
            data = hp.both(turned.first()) if prefix == "to" else turned.both(hp.first())
            ends = (f, h) if prefix == "to" else (h, f)
            return transfer(prefix, ends, data, hs).intro(prop(s))
        step = iff(implication("to", FIRST, SECOND), implication("from", SECOND, FIRST))
        return hyp(0, iso).unpack(f, hyp(0, iso[3]).unpack(h, step)).intro(iso)

    def move_primitive(prefix, ends, data, hs):
        return b[prefix + "_primitive"].at(*ends).apply(data, hs)

    def move_both(prefix, ends, data, hs):
        return b[prefix + "_nonzero"].at(*ends).apply(data, hs.first()).both(
            move_primitive(prefix, ends, data, hs.second()))

    b.add("iso_primitive", both_ways(primitive, move_primitive))
    b.add("iso_indecomposable", both_ways(indecomposable, move_both))


def book():
    b = Book(pair()["axioms"])
    prove_isomorphism(b)
    return b.source()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("part", choices=["theory", "book"])
    print(json.dumps({"theory": pair, "book": book}[p.parse_args().part]()))
