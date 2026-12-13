"""Vector spaces over a discrete field, with proofs in the weaker module theory."""
import argparse
import json

from prooflib import (Book, Fact, app, arr, beta, eq, exists, forall, hyp, imp,
                      lam, refl, witness)
from .ring import I, O, R, add, mul, ring
from .splitting import END, V, Z, additive, idem, minus, plus, prove_split, signature, vs

PRED = arr(V, "Prop")


def conj(p, q):
    return ["conj", p, q]


def iff(forth, back):
    return Fact(eq(forth.goal[1], forth.goal[2]), ["iff", forth.proof, back.proof])


def vneg(x):
    return app("vneg", x)


def smul(a, x):
    return app("smul", a, x)


def linear(f):
    x, a = "x", "a"
    scale = forall([(a, R), (x, V)], eq(app(f, smul(a, x)), smul(a, app(f, x))))
    return conj(additive(f), scale)


def kernels(f):
    return lam("t", V, eq(app(f, "t"), Z))


def image(f, y):
    return exists("u", V, eq(app(f, "u"), y))


def images(f):
    return lam("t", V, image(f, "t"))


def closed(p):
    x, y, a = "x", "y", "a"
    sums = forall(vs(x, y), imp(app(p, x), imp(app(p, y), app(p, plus(x, y)))))
    scale = forall([(a, R), (x, V)], imp(app(p, x), app(p, smul(a, x))))
    return conj(app(p, Z), conj(sums, scale))


def space(field=True):
    spec = ring()
    spec["sorts"].append("V")
    spec["operations"].update(signature(), vneg=arr(V, V), smul=arr(R, V, V))
    ax = spec["axioms"]
    x, y, z, a, r = "x", "y", "z", "a", "r"
    if field:
        # Local disjunction in the internal language. No characteristic assumption.
        ax["nontrivial"] = imp(eq(O, I), ["bot"])
        ax["field"] = forall([(a, R)], ["disj", eq(a, O), exists(r, R, eq(mul(a, r), I))])
    ax.update({
        "v_zero": forall(vs(x), eq(plus(Z, x), x)),
        "v_neg": forall(vs(x), eq(plus(vneg(x), x), Z)),
        "v_comm": forall(vs(x, y), eq(plus(x, y), plus(y, x))),
        "v_assoc": forall(vs(x, y, z), eq(plus(plus(x, y), z), plus(x, plus(y, z)))),
        "v_sub": forall(vs(x, y), eq(minus(x, y), plus(x, vneg(y)))),
        "unit": forall(vs(x), eq(smul(I, x), x)),
        "action": forall([(a, R), (r, R), (x, V)], eq(smul(mul(a, r), x), smul(a, smul(r, x)))),
        "sum_scale": forall([(a, R), (r, R), (x, V)],
                            eq(smul(add(a, r), x), plus(smul(a, x), smul(r, x)))),
        "scale_sum": forall([(a, R), *vs(x, y)],
                            eq(smul(a, plus(x, y)), plus(smul(a, x), smul(a, y)))),
    })
    return spec


def prove_additive(b):
    x, y, z, w = "x", "y", "z", "w"
    comm, assoc = b["v_comm"], b["v_assoc"]
    right = b.add("v_zero_right", comm.at(x, Z).then(b["v_zero"].at(x)).generalize(*vs(x)))
    inv = b.add("v_neg_right", comm.at(x, vneg(x)).then(b["v_neg"].at(x)).generalize(*vs(x)))
    sub = b["v_sub"]
    b.add("sub_self", sub.at(x, x).then(inv.at(x)).generalize(*vs(x)))
    b.add("sub_add", sub.at(x, y).under(lambda u: plus(u, y)).then(
        assoc.at(x, vneg(y), y), b["v_neg"].at(y).under(lambda u: plus(x, u)),
        right.at(x)).generalize(*vs(x, y)))
    cut = b.add("add_sub", sub.at(plus(x, y), y).then(
        assoc.at(x, y, vneg(y)), inv.at(y).under(lambda u: plus(x, u)),
        right.at(x)).generalize(*vs(x, y)))
    same = eq(plus(x, z), plus(y, z))
    cancel = b.add("cancel", cut.at(x, z).symm().then(
        hyp(0, same).under(lambda u: minus(u, z)),
        cut.at(y, z)).intro(same).generalize(*vs(x, y, z)))
    # a+a=a implies a=0
    h = eq(plus(x, x), x)
    once = b.add("once", cancel.at(x, Z, x).apply(
        hyp(0, h).then(b["v_zero"].at(x).symm())).intro(h).generalize(*vs(x)))
    swap = assoc.at(y, z, w).symm().then(
        comm.at(y, z).under(lambda u: plus(u, w)), assoc.at(z, y, w))
    b.add("medial", assoc.at(x, y, plus(z, w)).then(
        swap.under(lambda u: plus(x, u)), assoc.at(x, z, plus(y, w)).symm()
    ).generalize(*vs(x, y, z, w)))
    a = "a"
    zero_scale = b["scale_sum"].at(a, Z, Z).symm().then(
        b["v_zero"].at(Z).under(lambda u: smul(a, u)))
    b.add("scale_zero", once.at(smul(a, Z)).apply(zero_scale).generalize((a, R)))
    f = "f"
    h = additive(f)
    hf = hyp(0, h)
    doubles = hf.at(Z, Z).symm().then(b["v_zero"].at(Z).under(lambda u: app(f, u)))
    b.add("map_zero", once.at(app(f, Z)).apply(doubles).intro(h).generalize((f, END)))
    fx, fy = app(f, x), app(f, y)
    subs = hf.at(minus(x, y), y).symm().then(
        b["sub_add"].at(x, y).under(lambda u: app(f, u)), b["sub_add"].at(fx, fy).symm())
    result = cancel.at(app(f, minus(x, y)), minus(fx, fy), fy).apply(subs)
    b.add("map_sub", result.generalize(*vs(x, y)).intro(h).generalize((f, END)))


def unfold_mem(p, x, fact):
    return beta(p, x).transport(lambda t: t, fact)


def fold_mem(p, x, fact):
    return beta(p, x).symm().transport(lambda t: t, fact)


def prove_subspaces(b):
    f, a, x, y, u, v = "f", "a", "x", "y", "u", "v"
    h = linear(f)
    k, i = kernels(f), images(f)
    zero = b["map_zero"].at(f).apply(hyp(0, h).first())
    kx, ky = app(k, x), app(k, y)
    hx = unfold_mem(k, x, hyp(1, kx))
    hy = unfold_mem(k, y, hyp(0, ky))
    add0 = hyp(2, h).first().at(x, y).then(
        hx.under(lambda t: plus(t, app(f, y))), b["v_zero"].at(app(f, y)), hy)
    scale0 = hyp(1, h).second().at(a, x).then(
        unfold_mem(k, x, hyp(0, kx)).under(lambda t: smul(a, t)), b["scale_zero"].at(a))
    add_k = fold_mem(k, plus(x, y), add0).intro(kx, ky).generalize(*vs(x, y))
    smul_k = fold_mem(k, smul(a, x), scale0).intro(kx).generalize((a, R), (x, V))
    kernel = fold_mem(k, Z, zero).both(add_k.both(smul_k))
    b.add("kernel_closed", kernel.intro(h).generalize((f, END)))

    ix, iy = app(i, x), app(i, y)
    hx = hyp(1, eq(app(f, u), x))
    hy = hyp(0, eq(app(f, v), y))
    # Eliminate the two local preimages within their scope.
    xy = plus(x, y)
    e = hyp(4, h).first().at(u, v).then(
        hx.under(lambda t: plus(t, app(f, v))), hy.under(lambda t: plus(x, t)))
    step = fold_mem(i, xy, witness(image(f, xy), plus(u, v), e))
    second = unfold_mem(i, y, hyp(1, iy)).unpack(v, step)
    add_i = unfold_mem(i, x, hyp(1, ix)).unpack(u, second).intro(ix, iy).generalize(*vs(x, y))
    ax = smul(a, x)
    e = hyp(2, h).second().at(a, u).then(hyp(0, hx.goal).under(lambda t: smul(a, t)))
    step = fold_mem(i, ax, witness(image(f, ax), smul(a, u), e))
    smul_i = unfold_mem(i, x, hyp(0, ix)).unpack(u, step).intro(ix).generalize((a, R), (x, V))
    im = fold_mem(i, Z, witness(image(f, Z), Z, zero)).both(add_i.both(smul_i))
    b.add("image_closed", im.intro(h).generalize((f, END)))


def residual(f):
    return lam("t", V, minus("t", app(f, "t")))


def prove_linearity(b):
    """The projections and the addition map on the product preserve both operations."""
    f, a, x, y = "f", "a", "x", "y"
    h = linear(f)
    fx, fy = app(f, x), app(f, y)
    rx, ry = minus(x, fx), minus(y, fy)
    r = residual(f)
    # (rx+ry) + (fx+fy) = x+y determines the residual uniquely.
    subadd = b["sub_add"]
    tot = b["medial"].at(rx, ry, fx, fy).then(
        subadd.at(x, fx).under(lambda z: plus(z, plus(ry, fy))),
        subadd.at(y, fy).under(lambda z: plus(x, z)))
    sum_x = plus(x, y)
    rhs = plus(fx, fy)
    same = subadd.at(sum_x, rhs).then(tot.symm())
    result = b["cancel"].at(minus(sum_x, rhs), plus(rx, ry), rhs).apply(same)
    adds = beta(r, sum_x).then(hyp(0, h).first().at(x, y).under(lambda z: minus(sum_x, z)),
                               result, beta(r, x).symm().under(lambda z: plus(z, ry)),
                               beta(r, y).symm().under(lambda z: plus(app(r, x), z)))
    ax, afr, afx = smul(a, x), smul(a, rx), smul(a, fx)
    tot = b["scale_sum"].at(a, rx, fx).symm().then(
        subadd.at(x, fx).under(lambda z: smul(a, z)))
    same = subadd.at(ax, afx).then(tot.symm())
    result = b["cancel"].at(minus(ax, afx), afr, afx).apply(same)
    scales = beta(r, ax).then(hyp(0, h).second().at(a, x).under(lambda z: minus(ax, z)),
                              result, beta(r, x).symm().under(lambda z: smul(a, z)))
    pair = adds.generalize(*vs(x, y)).both(scales.generalize((a, R), (x, V)))
    b.add("residual_linear", pair.intro(h).generalize((f, END)))
    # The two laws on arbitrary components restrict to ker(f) × im(f).
    b.add("sum_linear", b["medial"].both(b["scale_sum"]))


def prove_decomposition(b):
    f, x, y, v, k, w = "f", "x", "y", "v", "k", "w"
    h, d = linear(f), idem(f)
    # Idempotence alone suffices to identify the image predicate.
    fx = app(f, x)
    ex = hyp(0, eq(fx, y))
    fixed = ex.symm().under(lambda z: app(f, z)).then(hyp(2, d).at(x), ex)
    img, fix = image(f, y), eq(app(f, y), y)
    to = hyp(0, img).unpack(x, fixed).intro(img)
    back = witness(img, y, hyp(0, fix)).intro(fix)
    b.add("image_fixed", iff(to, back).generalize(*vs(y)).intro(d).generalize((f, END)))
    # This is the very same proof body as in the compact exchange packet.
    add_f = hyp(1, h).first()
    sub_f = b["map_sub"].at(f).apply(add_f)
    inverse = b["split"].at(f).apply(add_f, sub_f, hyp(0, d))
    b.add("inverse", inverse.intro(h, d).generalize((f, END)))
    # Package the inverse maps with kernel and actual existential image.
    ev = app(f, v)
    left = b["inverse"].at(f).apply(hyp(1, h), hyp(0, d)).first().at(v)
    result = left.first().first().both(witness(image(f, ev), v, refl(ev))).both(left.second())
    ker, im = eq(app(f, k), Z), image(f, w)
    fixed = b["image_fixed"].at(f).apply(hyp(2, d)).at(w).transport(lambda p: p, hyp(0, im))
    right = b["inverse"].at(f).apply(hyp(3, h), hyp(2, d)).second().at(k, w)
    recover = right.apply(hyp(1, ker), fixed).intro(ker, im).generalize(*vs(k, w))
    maps = result.generalize(*vs(v)).both(recover)
    closed_parts = b["kernel_closed"].at(f).apply(hyp(1, h)).both(
        b["image_closed"].at(f).apply(hyp(1, h)))
    linearity = b["residual_linear"].at(f).apply(hyp(1, h)).both(b["sum_linear"])
    data = closed_parts.both(linearity).both(maps)
    b.add("decomposition", data.intro(h, d).generalize((f, END)))


def develop(b):
    prove_additive(b)
    prove_split(b)
    prove_subspaces(b)
    prove_linearity(b)
    prove_decomposition(b)


def book():
    b = Book(space()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("part", choices=["theory", "module", "book"])
    part = p.parse_args().part
    print(json.dumps(book() if part == "book" else space(part == "theory")))
