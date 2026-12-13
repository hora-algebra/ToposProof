"""In context, a subspace is a retract iff it admits a direct complement."""
import argparse
import json

from prooflib import (Book, app, beta, eq, exists, forall, hyp, imp, lam,
                      witness)
from .description import description, realizes
from .linear import (PRED, closed, conj, develop, fold_mem, iff, kernels,
                     linear, smul, space, unfold_mem)
from .ring import R
from .splitting import END, V, Z, minus, plus, vs


def context(*goals):
    return tuple(hyp(len(goals) - i - 1, g) for i, g in enumerate(goals))


def theory(with_description=True):
    t = space()
    if with_description:
        t["axioms"]["describe"] = description(V, V)
    return t


def retract(p, f):
    x = "x"
    lands = forall(vs(x), app(p, app(f, x)))
    fixes = forall(vs(x), imp(app(p, x), eq(app(f, x), x)))
    return conj(linear(f), conj(lands, fixes))


def parts(p, q, x, u, w):
    return conj(conj(app(p, u), app(q, w)), eq(plus(u, w), x))


def component(p, q, x, u):
    return exists("w", V, parts(p, q, x, u, "w"))


def direct(p, q):
    x, u, w, v, z = "x", "u", "w", "v", "z"
    total = forall(vs(x), exists(u, V, component(p, q, x, u)))
    unique = forall(vs(x, u, w, v, z), imp(parts(p, q, x, u, w),
                    imp(parts(p, q, x, v, z), conj(eq(u, v), eq(w, z)))))
    return conj(closed(q), conj(total, unique))


def graph(p, q):
    return lam("x", V, lam("u", V, component(p, q, "x", "u")))


def graph_beta(p, q, x, u):
    step = beta(graph(p, q), x)
    return step.under(lambda f: app(f, u)).then(beta(step.goal[2], u))


def selects(p, q, f):
    return forall(vs("x"), component(p, q, "x", app(f, "x")))


def prove_forward(b):
    p, f, x, u, w, v, z = "p", "f", "x", "u", "w", "v", "z"
    scope = ((p, PRED), (f, END))
    k = kernels(f)
    h = retract(p, f)
    hf = hyp(0, h)
    fx = app(f, x)
    retract_idem = hf.second().second().at(fx).apply(hf.second().first().at(x))
    d = b.add("retract_idem", retract_idem.generalize(*vs(x)).intro(h).generalize(*scope))

    # Pull a proposed decomposition back through f to recover its first component.
    uw, vz = parts(p, k, x, u, w), parts(p, k, x, v, z)
    hr, hw = context(h, uw)
    fu = hr.second().second().at(u).apply(hw.first().first())
    fw = unfold_mem(k, w, hw.first().second())
    proj = hw.second().symm().under(lambda t: app(f, t)).then(
        hr.first().first().at(u, w), fu.under(lambda t: plus(t, app(f, w))),
        fw.under(lambda t: plus(u, t)), b["v_zero_right"].at(u))
    pick = b.add("retract_picks", proj.intro(h, uw).generalize(*scope, *vs(x, u, w)))

    hr, hw, hz = context(h, uw, vz)
    first = pick.at(p, f, x, u, w).apply(hr, hw).symm().then(
        pick.at(p, f, x, v, z).apply(hr, hz))
    add_same = b["v_comm"].at(w, u).then(hw.second(), hz.second().symm(),
        first.symm().under(lambda t: plus(t, z)), b["v_comm"].at(u, z))
    second = b["cancel"].at(w, z, u).apply(add_same)
    unique = first.both(second).intro(uw, vz).generalize(*vs(x, u, w, v, z))

    # A retraction gives the witnesses explicitly.
    inv = b["inverse"].at(f).apply(hf.first(), d.at(p, f).apply(hf)).first().at(x)
    rem = minus(x, fx)
    lands = hf.second().first().at(x)
    in_k = fold_mem(k, rem, inv.first().first())
    eqn = b["v_comm"].at(fx, rem).then(inv.second())
    ex = witness(component(p, k, x, fx), rem, lands.both(in_k).both(eqn))
    total = witness(exists(u, V, component(p, k, x, u)), fx, ex).generalize(*vs(x))
    sub = b["kernel_closed"].at(f).apply(hf.first())
    to = sub.both(total.both(unique)).intro(h).generalize(*scope)
    b.add("kernel_complement", to)


def prove_graph(b):
    p, q, f, x, u, w, v, z = "p", "q", "f", "x", "u", "w", "v", "z"
    scope = ((p, PRED), (q, PRED))
    h = direct(p, q)
    r = graph(p, q)
    choose = b["describe"].at(r)
    # β-reduction connects the curried relation with the component predicate.
    exist = hyp(0, h).second().first().at(x)
    rel = app(r, x, u)
    comp = hyp(0, component(p, q, x, u))
    related = graph_beta(p, q, x, u).symm().transport(lambda t: t, comp)
    total = exist.unpack(u, witness(exists(u, V, rel), u, related)).generalize(*vs(x))
    other = app(r, x, v)
    hu = graph_beta(p, q, x, u).transport(lambda t: t, hyp(1, rel))
    hv = graph_beta(p, q, x, v).transport(lambda t: t, hyp(1, other))
    hd, _, _, hw, hz = context(h, rel, other, parts(p, q, x, u, w), parts(p, q, x, v, z))
    first = hd.second().second().at(x, u, w, v, z).apply(hw, hz).first()
    uniq = hu.unpack(w, hv.unpack(z, first)).intro(rel, other).generalize(*vs(x, u, v))
    b.add("projection_functional", total.both(uniq).intro(h).generalize(*scope))

    law = b["projection_functional"].at(p, q).apply(hyp(0, h))
    chosen = choose.apply(law)
    rel_f = hyp(0, realizes(V, r, f))
    fx = app(f, x)
    pair = graph_beta(p, q, x, fx).transport(lambda t: t, rel_f.at(x))
    goal = exists(f, END, selects(p, q, f))
    projected = chosen.unpack(f, witness(goal, f, pair.generalize(*vs(x))))
    b.add("projection_exists", projected.intro(h).generalize(*scope))

    sf = selects(p, q, f)
    part = parts(p, q, x, u, w)
    hd, _, hw, hz = context(h, sf, part, parts(p, q, x, fx, z))
    first = hd.second().second().at(x, fx, z, u, w).apply(hz, hw).first()
    picked = hyp(1, sf).at(x).unpack(z, first)
    b.add("select_unique", picked.intro(h, sf, part).generalize(*scope, (f, END), *vs(x, u, w)))


def prove_backward(b):
    p, q, f, a, x, y, w, z = "p", "q", "f", "a", "x", "y", "w", "z"
    scope = ((p, PRED), (q, PRED), (f, END))
    cp, d, sf = closed(p), direct(p, q), selects(p, q, f)
    fx, fy = app(f, x), app(f, y)
    pick = b["select_unique"]
    hw, hz = parts(p, q, x, fx, w), parts(p, q, y, fy, z)
    split_x = hyp(0, sf).at(x)
    split_y = hyp(1, sf).at(y)
    # Addition follows from uniqueness applied to the sum of decompositions.
    hp, hd, hs, hx, hy = context(cp, d, sf, hw, hz)
    add_p = hp.second().first().at(fx, fy).apply(hx.first().first(), hy.first().first())
    add_q = hd.first().second().first().at(w, z).apply(hx.first().second(), hy.first().second())
    sum_total = b["medial"].at(fx, fy, w, z).then(
        hx.second().under(lambda t: plus(t, plus(fy, z))),
        hy.second().under(lambda t: plus(x, t)))
    add = pick.at(p, q, f, plus(x, y), plus(fx, fy), plus(w, z)).apply(
        hd, hs, add_p.both(add_q).both(sum_total))
    adds = split_x.unpack(w, split_y.unpack(z, add)).generalize(*vs(x, y))

    # The same argument with scalar multiples.
    hp, hd, hs, hx = context(cp, d, sf, hw)
    scale_p = hp.second().second().at(a, fx).apply(hx.first().first())
    scale_q = hd.first().second().second().at(a, w).apply(hx.first().second())
    scale_total = b["scale_sum"].at(a, fx, w).symm().then(hx.second().under(lambda t: smul(a, t)))
    scale = pick.at(p, q, f, smul(a, x), smul(a, fx), smul(a, w)).apply(
        hd, hs, scale_p.both(scale_q).both(scale_total))
    scales = split_x.unpack(w, scale).generalize((a, R), (x, V))
    lin = adds.both(scales)

    into = split_x.unpack(w, hx.first().first()).generalize(*vs(x))
    px = app(p, x)
    _, hd, hs, hx = context(cp, d, sf, px)
    zero = hx.both(hd.first().first()).both(b["v_zero_right"].at(x))
    fixes = pick.at(p, q, f, x, x, Z).apply(hd, hs, zero).intro(px).generalize(*vs(x))
    result = lin.both(into.both(fixes))
    b.add("selected_retraction", result.intro(cp, d, sf).generalize(*scope))


def prove_equivalence(b):
    p, q, f = "p", "q", "f"
    cp = closed(p)
    retraction = exists(f, END, retract(p, f))
    complement = exists(q, PRED, direct(p, q))
    from_retract = b["kernel_complement"].at(p, f).apply(hyp(0, retract(p, f)))
    comp = witness(complement, kernels(f), from_retract)
    to = hyp(0, retraction).unpack(f, comp).intro(retraction)
    _, _, hd = context(cp, complement, direct(p, q))
    choose = b["projection_exists"].at(p, q).apply(hd)
    hp, _, hd, sf = context(cp, complement, direct(p, q), selects(p, q, f))
    retracts = b["selected_retraction"].at(p, q, f).apply(hp, hd, sf)
    result = choose.unpack(f, witness(retraction, f, retracts))
    back = hyp(0, complement).unpack(q, result).intro(complement)
    b.add("retract_iff_complement", iff(to, back).intro(cp).generalize((p, PRED)))


def book():
    b = Book(theory()["axioms"])
    develop(b)
    prove_forward(b)
    prove_graph(b)
    prove_backward(b)
    prove_equivalence(b)
    return b.source()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("part", choices=["theory", "without-description", "book"])
    part = p.parse_args().part
    print(json.dumps(book() if part == "book" else theory(part == "theory")))
