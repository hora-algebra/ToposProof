"""Primitive spaces: direct complements, a basis with one element, the scalar line."""
import argparse
import json

from prooflib import (Book, Fact, app, arr, eq, exists, forall, hyp, imp, refl,
                      witness)
from . import complement
from .complement import context, direct, parts, selects
from .finite import (LINE, basis, combination, disj, finite_free, fst, idempotent,
                     is_identity, is_zero, primitive, respects, snd, vanishes)
from .line import cases, field, left, right
from .linear import (PRED, closed, conj, fold_mem, iff, images, kernels, smul,
                     unfold_mem)
from .ring import I, O, R, mul, prove_ring
from .splitting import END, V, Z, plus, vs


def trivial(p):
    return forall(vs("x"), imp(app(p, "x"), eq("x", Z)))


def full(p):
    return forall(vs("x"), app(p, "x"))


def only_trivial_complements():
    p, q = "p", "q"
    return forall([(p, PRED), (q, PRED)], imp(closed(p), imp(direct(p, q), disj(
        conj(trivial(p), full(q)), conj(full(p), trivial(q))))))


def prove_projection_case(b):
    """The projection of a decomposition is an idempotent, hence zero or the identity."""
    p, q, f, x, w = "p", "q", "f", "x", "w"
    cp, d, sf = closed(p), direct(p, q), selects(p, q, f)
    fx = app(f, x)
    pick = b["select_unique"]

    # f = 0. Then P = 0 and the second component of x is x.
    zero = is_zero(f)
    ret = b["selected_retraction"].at(p, q, f)
    px = app(p, x)
    hp, hd, hs, hz, hx = context(cp, d, sf, zero, px)
    fixed = ret.apply(hp, hd, hs).second().second().at(x).apply(hx)
    small = fixed.symm().then(hz.at(x)).intro(px).generalize(*vs(x))
    hp, hd, hs, hz, hw = context(cp, d, sf, zero, parts(p, q, x, fx, w))
    same = b["v_zero"].at(w).symm().then(
        hz.at(x).symm().under(lambda t: plus(t, w)), hw.second())
    in_q = same.transport(lambda t: app(q, t), hw.first().second())
    all_q = hyp(1, sf).at(x).unpack(w, in_q).generalize(*vs(x))
    first = small.both(all_q)

    # f = 1. Then P is everything and the first component of x in Q is zero.
    one = is_identity(f)
    hp, hd, hs, h1 = context(cp, d, sf, one)
    in_p = ret.apply(hp, hd, hs).second().first().at(x)
    all_p = h1.at(x).transport(lambda t: app(p, t), in_p).generalize(*vs(x))
    qx = app(q, x)
    hp, hd, hs, h1, hx = context(cp, d, sf, one, qx)
    split = hp.first().both(hx).both(b["v_zero"].at(x))
    none = pick.at(p, q, f, x, Z, x).apply(hd, hs, split)
    empty = h1.at(x).symm().then(none).intro(qx).generalize(*vs(x))
    second = all_p.both(empty)

    prim = primitive()
    hv, hp, hd, hs = context(prim, cp, d, sf)
    r = ret.apply(hp, hd, hs)
    idem = b["retract_idem"].at(p, f).apply(r)
    decided = hv.at(f).apply(r.first().both(idem))
    result = cases(decided, left(first, second.goal), right(first.goal, second))
    result = result.intro(prim, cp, d, sf)
    b.add("projection_case", result.generalize((p, PRED), (q, PRED), (f, END)))


def prove_complements(b):
    p, q, f = "p", "q", "f"
    prove_projection_case(b)
    prim, comp = primitive(), only_trivial_complements()
    cp, d = closed(p), direct(p, q)
    _, _, hd = context(prim, cp, d)
    chosen = b["projection_exists"].at(p, q).apply(hd)
    result = chosen.unpack(f, b["projection_case"].at(p, q, f).apply(
        *context(prim, cp, d, selects(p, q, f))))
    b.add("primitive_to_complements",
          result.intro(cp, d).generalize((p, PRED), (q, PRED)).intro(prim))

    # An idempotent splits V as the sum of its image and its kernel.
    x, u = "x", "u"
    im, ker = images(f), kernels(f)
    h = conj(respects(f), idempotent(f))
    fx, im_x = app(f, x), app(im, x)
    lands = fold_mem(im, fx, witness(exists(u, V, eq(app(f, u), fx)), x, refl(fx)))
    fixes = b["image_fixed"].at(f).apply(hyp(1, h).second()).at(x).transport(
        lambda t: t, unfold_mem(im, x, hyp(0, im_x)))
    retraction = hyp(0, h).first().both(lands.generalize(*vs(x)).both(
        fixes.intro(im_x).generalize(*vs(x))))
    split = b["image_closed"].at(f).apply(hyp(0, h).first()).both(
        b["kernel_complement"].at(im, f).apply(retraction))
    split = b.add("idempotent_complement", split.intro(h).generalize((f, END)))

    known = split.at(f).apply(hyp(0, h))
    decided = hyp(1, comp).at(im, ker).apply(known.first(), known.second())
    # The image is zero and the kernel is everything, or the other way round.
    vanish = unfold_mem(ker, x, hyp(0, decided.goal[1]).second().at(x)).generalize(*vs(x))
    keep = b["image_fixed"].at(f).apply(hyp(1, h).second()).at(x).transport(
        lambda t: t, unfold_mem(im, x, hyp(0, decided.goal[2]).first().at(x)))
    keep = keep.generalize(*vs(x))
    result = cases(decided, left(vanish, keep.goal), right(vanish.goal, keep))
    b.add("complements_to_primitive", result.intro(h).generalize((f, END)).intro(comp))
    b.add("primitive_iff_complements",
          iff(b["primitive_to_complements"], b["complements_to_primitive"]))


def scalar(c):
    return ["pair", ["unit"], c]


def second_of(c):
    return Fact(eq(snd(scalar(c)), c), ["proj"])


def prove_scalar_idempotent(b):
    c, r = "c", "r"
    square, unit = eq(mul(c, c), c), eq(mul(c, r), I)
    some = exists(r, R, unit)
    inverse = b["mul_one"].at(c).symm().then(
        b["mul_comm"].at(I, c), hyp(0, unit).symm().under(lambda t: mul(c, t)),
        b["mul_assoc"].at(c, c, r).symm(), hyp(2, square).under(lambda t: mul(t, r)),
        hyp(0, unit))
    split = cases(b["field"].at(c), left(hyp(0, eq(c, O)), eq(c, I)),
                  hyp(0, some).unpack(r, right(eq(c, O), inverse)))
    b.add("scalar_idempotent", split.intro(square).generalize((c, R)))


def prove_coordinate(b):
    """Existence and uniqueness of the coordinate for a one-element basis."""
    v, x, a, c, d = "v", "x", "a", "c", "d"
    e, h, row = snd(v), basis(1, v), (v, ["prod", "One", V])
    entry = hyp(0, h).at(x)
    ha = hyp(0, entry.goal[3])
    found = witness(exists(c, R, eq(x, smul(c, e))), snd(a),
                    ha.first().then(b["v_zero"].at(smul(snd(a), e))))
    b.add("one_span", entry.unpack(a, found).generalize(*vs(x)).intro(h).generalize(row))

    ce, same = smul(c, e), eq(smul(c, e), smul(d, e))
    entry = hyp(1, h).at(ce)
    ha = hyp(0, entry.goal[3])

    def lift(t):
        return b["v_zero"].at(smul(t, e)).symm().then(
            second_of(t).symm().under(lambda u: plus(Z, smul(u, e))))

    is_c = ha.second().at(scalar(c)).apply(lift(c))
    is_d = ha.second().at(scalar(d)).apply(hyp(1, same).then(lift(d)))
    equal = second_of(c).symm().then(is_c.then(is_d.symm()).under(snd), second_of(d))
    b.add("one_unique", entry.unpack(a, equal).intro(same).generalize(
        (c, R), (d, R)).intro(h).generalize(row))


def prove_rank_one(b):
    """A space with a one-element basis is indecomposable."""
    prove_coordinate(b)
    prove_scalar_idempotent(b)
    v, x, c, d, f = "v", "x", "c", "d", "f"
    e, h, row = snd(v), basis(1, v), (v, ["prod", "One", V])
    span, unique = b["one_span"], b["one_unique"]
    # 0 x = 0 x + 0 x, hence it vanishes.
    twice = b["sum_scale"].at(O, O, x).symm().then(
        b["add_zero"].at(O).under(lambda t: smul(t, x)))
    null = b.add("zero_scale", b["once"].at(smul(O, x)).apply(twice).generalize(*vs(x)))

    # f(e) = c e with c idempotent, and f(d e) = d (c e).
    lin, idem = respects(f), idempotent(f)
    fe, ce = app(f, e), smul(c, e)
    hfe = eq(fe, ce)
    hb, hl, hi, hc = context(h, lin, idem, hfe)
    square = b["action"].at(c, c, e).then(
        hc.symm().under(lambda t: smul(c, t)), hl.second().at(c, e).symm(),
        hc.symm().under(lambda t: app(f, t)), hi.at(e), hc)
    square = unique.at(v).apply(hb).at(mul(c, c), c).apply(square)
    decided = b["scalar_idempotent"].at(c).apply(square)

    def evaluate(value, finish):
        """Compute f(x) for x = d e when c has the given value."""
        case, hx = eq(c, value), eq(x, smul(d, e))
        _, hl, _, hc, hv, hd = context(h, lin, idem, hfe, case, hx)
        result = hd.under(lambda t: app(f, t)).then(
            hl.second().at(d, e), hc.under(lambda t: smul(d, t)),
            hv.under(lambda t: smul(d, smul(t, e))), *finish(hd))
        return span.at(v).apply(hyp(4, h)).at(x).unpack(d, result).generalize(*vs(x))

    zero = evaluate(O, lambda _: (null.at(e).under(lambda t: smul(d, t)),
                                  b["scale_zero"].at(d)))
    one = evaluate(I, lambda hd: (b["unit"].at(e).under(lambda t: smul(d, t)), hd.symm()))
    split = cases(decided, left(zero, one.goal), right(zero.goal, one))
    result = span.at(v).apply(hyp(2, h)).at(fe).unpack(c, split)
    b.add("one_primitive", result.intro(h, lin, idem).generalize(row, (f, END)))

    # If V vanishes then 0 e = 1 e, so 0 = 1.
    hb, hz = context(h, vanishes())
    equal = hz.at(smul(O, e)).then(hz.at(smul(I, e)).symm())
    absurd = b["nontrivial"].apply(unique.at(v).apply(hb).at(O, I).apply(equal))
    b.add("one_nonzero", absurd.intro(h, vanishes()).generalize(row))

    free, both = finite_free(1), conj(lin, idem)
    hb, hf = context(h, both)
    prim = b["one_primitive"].at(v, f).apply(hb, hf.first(), hf.second())
    prim = prim.intro(both).generalize((f, END))
    result = b["one_nonzero"].at(v).apply(hyp(0, h)).both(prim)
    b.add("free_one_indecomposable", hyp(0, free).unpack(v, result).intro(free))


def prove_line(b):
    """The field as a space over itself."""
    x, f, w = "x", "f", "b"
    b.add("line_nonzero", b["nontrivial"].apply(
        hyp(0, vanishes(LINE)).at(I).symm()).intro(vanishes(LINE)))
    unit = b.add("unit_right", b["mul_comm"].at(x, I).then(
        b["mul_one"].at(x)).generalize((x, R)))
    prove_scalar_idempotent(b)
    h = conj(respects(f, LINE, LINE), idempotent(f, LINE))
    c = app(f, I)

    def value(hf, t):
        """f(t) = t f(1)."""
        return unit.at(t).symm().under(lambda u: app(f, u)).then(
            hf.first().second().at(t, I))

    square = value(hyp(0, h), c).symm().then(hyp(0, h).second().at(I))
    decided = b["scalar_idempotent"].at(c).apply(square)
    zero = value(hyp(1, h), x).then(hyp(0, eq(c, O)).under(lambda t: mul(x, t)),
                                    b["mul_zero"].at(x)).generalize((x, R))
    one = value(hyp(1, h), x).then(hyp(0, eq(c, I)).under(lambda t: mul(x, t)),
                                   unit.at(x)).generalize((x, R))
    split = cases(decided, left(zero, one.goal), right(zero.goal, one))
    b.add("line_primitive", split.intro(h).generalize((f, arr(R, R))))
    b.add("line_indecomposable", b["line_nonzero"].both(b["line_primitive"]))

    # The basis is 1 and the coordinate of x is x.
    e, row = scalar(I), ["prod", "One", R]

    def total(t):
        """0 + t 1 = t."""
        return b["add_zero"].at(mul(t, snd(e))).then(
            second_of(I).under(lambda u: mul(t, u)), unit.at(t))

    here = total(snd(scalar(x))).then(second_of(x)).symm()
    given = eq(x, combination(1, w, e, LINE))
    point = Fact(eq(fst(w), ["unit"]), ["unique"])
    whole = Fact(eq(["pair", fst(w), snd(w)], w), ["eta"]).symm().then(
        point.under(lambda t: ["pair", t, snd(w)]),
        hyp(0, given).then(total(snd(w))).symm().under(scalar))
    result = witness(basis(1, e, LINE)[3], scalar(x),
                     here.both(whole.intro(given).generalize((w, row))))
    b.add("line_free", witness(finite_free(1, LINE), e, result.generalize((x, R))))


def space_book():
    b = Book(complement.theory()["axioms"])
    b.include(complement.book())
    prove_complements(b)
    prove_rank_one(b)
    return b.source()


def line_book():
    b = Book(field()["axioms"])
    prove_ring(b)
    prove_line(b)
    return b.source()


SOURCES = {"space": (complement.theory, space_book), "line": (field, line_book)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("scope", choices=SOURCES)
    p.add_argument("part", choices=["theory", "book"])
    args = p.parse_args()
    print(json.dumps(SOURCES[args.scope][args.part == "book"]()))
