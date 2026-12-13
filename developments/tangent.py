"""Pointed paths and their fibre operations using two finite gluing conditions."""
import argparse
import json

from prooflib import (Book, Fact, app, arr, atom, beta, eq, exists, forall, hyp,
                      lam, witness)
from .fans import (ORIGIN, W, axis, conjunction, diag, fan_theory, impl, proj,
                   prove_fans, prove_scale, scale)
from .ring import I, O, R, add, mul, neg, prove_arithmetic, prove_ring
from .sdg import D

M = atom("M")
PATH = arr(D, M)
FILL = {n: arr(w, M) for n, w in W.items()}


def paths(*names):
    return [(v, PATH) for v in names]


def along(f, arrow, path):
    return forall([("d", D)], eq(app(f, app(arrow, "d")), app(path, "d")))


def axes(f, *vs):
    return conjunction([along(f, f"ax{len(vs)}{j}", v) for j, v in enumerate(vs, 1)])


def base(v):
    return app(v, ORIGIN)


def constant(v):
    return lam("t", D, base(v))


def scaled(a, v):
    return lam("t", D, app(v, scale(a, "t")))


def total(f, v, w, s):
    return ["conj", axes(f, v, w), along(f, "diag2", s)]


def plus(v, w, s):
    return exists("filler", FILL[2], total("filler", v, w, s))


def tangent():
    spec = fan_theory()
    spec["sorts"].append("M")
    ax = spec["axioms"]
    for n in (2, 3):
        vs = ("v", "w", "u")[:n]
        common = [eq(base(x), base(y)) for x, y in zip(vs, vs[1:])]
        ax[f"glue{n}"] = forall(paths(*vs), impl(common, exists("f", FILL[n], axes("f", *vs))))
    # Uniqueness for D(2) suffices. The D(3) gluing need only exist.
    matches = [forall([("d", D)], eq(app("f", axis(2, j, "d")), app("g", axis(2, j, "d"))))
               for j in (1, 2)]
    ax["separate2"] = forall([("f", FILL[2]), ("g", FILL[2])], impl(matches, eq("f", "g")))
    return spec


def ext(f, g, pointwise):
    return Fact(eq(f, g), ["ext", ["d", pointwise.proof]])


def graph_elim(triples, names, proof):
    """Turn a derivation under named fillers into implications from sum graphs."""
    premises = [plus(*args) for args in triples]
    for v, premise in reversed(list(zip(names, premises))):
        proof = hyp(len(triples) - 1, premise).unpack(v, proof)
    return proof.intro(*premises)


def graph_intro(f, v, w, s, p, q, r):
    sides = p.generalize(("d", D)).both(q.generalize(("d", D)))
    return witness(plus(v, w, s), f, sides.both(r.generalize(("d", D))))


def separate(b, f, g, left, right):
    ps = []
    for side in (Fact.first, Fact.second):
        p = side(left).at("d").then(side(right).at("d").symm())
        ps.append(p.generalize(("d", D)))
    return b["separate2"].at(f, g).apply(*ps)


def prove_fibre(b):
    d, o, v, w, s, t, f, g = "d", ORIGIN, "v", "w", "s", "t", "f", "g"
    common = eq(base(v), base(w))
    extension = b["glue2"].at(v, w).apply(hyp(0, common))
    ff = hyp(0, axes(f, v, w))
    along_diag = lam("t", D, app(f, diag(2, "t")))
    line = beta(along_diag, d).symm().generalize((d, D))
    graph = witness(plus(v, w, along_diag), f, ff.both(line))
    found = witness(exists(s, PATH, plus(v, w, s)), along_diag, graph)
    b.add("sum_exists", extension.unpack(f, found).intro(common).generalize(*paths(v, w)))

    ps = hyp(1, total(f, v, w, s))
    pt = hyp(0, total(g, v, w, t))
    same = separate(b, f, g, ps.first(), pt.first())
    at_diag = same.under(lambda u: app(u, diag(2, d)))
    unique = ext(s, t, ps.second().at(d).symm().then(at_diag, pt.second().at(d)))
    b.add("sum_unique", graph_elim([(v, w, s), (v, w, t)], [f, g], unique)
          .generalize(*paths(v, w, s, t)))

    p = hyp(0, total(f, v, w, s))
    sides = p.first()
    fv = sides.first().at(o).symm().then(b["origin21"].under(lambda z: app(f, z)))
    fw = sides.second().at(o).symm().then(b["origin22"].under(lambda z: app(f, z)))
    aligned = fv.then(fw.symm()).both(p.second().at(o).symm().then(fv.symm()))
    b.add("sum_base", graph_elim([(v, w, s)], [f], aligned).generalize(*paths(v, w, s)))

    flip = lam("z", W[2], app(f, app("flip", "z")))

    def flipped(arrow, given):
        return beta(flip, app(arrow, d)).then(
            b[f"flip_{arrow}"].at(d).under(lambda z: app(f, z)), given.at(d))

    comm = graph_intro(flip, w, v, s, flipped("ax21", sides.second()),
                       flipped("ax22", sides.first()), flipped("diag2", p.second()))
    b.add("sum_comm", graph_elim([(v, w, s)], [f], comm).generalize(*paths(v, w, s)))

    zero_filler = lam("z", W[2], app(v, proj(2, 1, "z")))

    def project(arrow):
        return beta(zero_filler, app(arrow, d)).then(
            b[f"{arrow}_1"].at(d).under(lambda z: app(v, z)))

    identity = graph_intro(zero_filler, v, constant(v), v, project("ax21"),
                           project("ax22").then(beta(constant(v), d).symm()), project("diag2"))
    b.add("sum_zero", identity.generalize((v, PATH)))


def prove_scalar(b):
    a, c, v, w, s, d, f = "a", "c", "v", "w", "s", "d", "f"

    def on_v(r):
        return r.under(lambda z: app(v, z))

    closure = beta(scaled(a, v), ORIGIN).then(on_v(b["scale_origin"].at(a)))
    b.add("scalar_base", closure.generalize((a, R), (v, PATH)))
    zero = beta(scaled(O, v), d).then(on_v(b["scale_zero"].at(d)), beta(constant(v), d).symm())
    b.add("scalar_zero", ext(scaled(O, v), constant(v), zero).generalize((v, PATH)))
    one = beta(scaled(I, v), d).then(on_v(b["scale_one"].at(d)))
    b.add("scalar_one", ext(scaled(I, v), v, one).generalize((v, PATH)))
    lhs, rhs = scaled(a, scaled(c, v)), scaled(mul(a, c), v)
    comp = beta(lhs, d).then(beta(scaled(c, v), scale(a, d)),
                             on_v(b["scale_comp"].at(a, c, d)), beta(rhs, d).symm())
    b.add("scalar_assoc", ext(lhs, rhs, comp).generalize((a, R), (c, R), (v, PATH)))

    p = hyp(0, total(f, v, w, s))
    both = lam("z", W[2], app(f, app("both", a, "z")))

    def precomp(arrow, given, path):
        return beta(both, app(arrow, d)).then(
            b[f"both_{arrow}"].at(a, d).under(lambda z: app(f, z)),
            given.at(scale(a, d)), beta(scaled(a, path), d).symm())

    dist = graph_intro(both, scaled(a, v), scaled(a, w), scaled(a, s),
                       precomp("ax21", p.first().first(), v),
                       precomp("ax22", p.first().second(), w),
                       precomp("diag2", p.second(), s))
    b.add("scalar_distributes", graph_elim([(v, w, s)], [f], dist)
          .generalize((a, R), *paths(v, w, s)))

    lin = lam("z", W[2], app(v, app("lin", a, c, "z")))

    def linear(arrow, factor):
        return beta(lin, app(arrow, d)).then(
            on_v(b[f"lin_{arrow}"].at(a, c, d)), beta(scaled(factor, v), d).symm())

    split = graph_intro(lin, scaled(a, v), scaled(c, v), scaled(add(a, c), v),
                        linear("ax21", a), linear("ax22", c), linear("diag2", add(a, c)))
    split = b.add("scalar_sum", split.generalize((a, R), (c, R), (v, PATH)))
    inverse = scaled(neg(I), v)
    add_inv = b["add_neg"].at(I).under(lambda z: scaled(z, v)).then(b["scalar_zero"].at(v))
    cancel = add_inv.transport(lambda z: plus(inverse, scaled(I, v), z), split.at(neg(I), I, v))
    cancel = b["scalar_one"].at(v).transport(lambda z: plus(inverse, z, constant(v)), cancel)
    b.add("sum_inverse", cancel.generalize((v, PATH)))


def prove_associativity(b):
    """Compare the two parenthesizations on the long diagonal of D(3)."""
    v, w, u, vw, wu, x, y = vs = ("v", "w", "u", "vw", "wu", "x", "y")
    triples = [(v, w, vw), (w, u, wu), (vw, u, x), (v, wu, y)]
    names = ["f", "g", "l", "r"]
    d, o, h = "d", ORIGIN, "h"

    def fillers(offset):
        return [hyp(3 - j + offset, total(f, *args))
                for j, (f, args) in enumerate(zip(names, triples))]

    def common(f, sides):
        def origin(rule):
            return b[rule].under(lambda z: app(f, z))
        return sides.first().at(o).symm().then(
            origin("origin21"), origin("origin22").symm(), sides.second().at(o))

    f0, g0, _, _ = fillers(0)
    exists_h = b["glue3"].at(v, w, u).apply(common("f", f0.first()), common("g", g0.first()))
    f, g, left, right = fillers(1)
    three = hyp(0, axes(h, v, w, u))
    first, middle, last = three.first(), three.second().first(), three.second().second()

    def restriction(face):
        return lam("z", W[2], app(h, app(face, "z")))

    def on(face, arrow):
        return beta(restriction(face), app(arrow, d)).then(
            b[f"{face}_{arrow}"].at(d).under(lambda z: app(h, z)))

    def boundary(face, lhs, rhs, name, data):
        # Identify the given two-axis filler with a restriction of h.
        p = on(face, "ax21").then(lhs.at(d)).generalize((d, D))
        q = on(face, "ax22").then(rhs.at(d)).generalize((d, D))
        match = separate(b, restriction(face), name, p.both(q), data.first())
        return on(face, "diag2").symm().then(
            match.under(lambda z: app(z, diag(2, d))), data.second().at(d))

    vw_side = boundary("front", first, middle, "f", f)
    wu_side = boundary("back", middle, last, "g", g)

    def parenthesis(face, lhs, rhs, name, data):
        p = beta(restriction(face), axis(2, 1, d)) if face == "repeatL" else on(face, "ax21")
        q = beta(restriction(face), axis(2, 2, d)) if face == "repeatR" else on(face, "ax22")
        sides = p.then(lhs).generalize((d, D)).both(q.then(rhs).generalize((d, D)))
        match = separate(b, name, restriction(face), data.first(), sides)
        return data.second().at(d).symm().then(
            match.under(lambda z: app(z, diag(2, d))), on(face, "diag2"))

    parent_l = parenthesis("repeatL", vw_side, last.at(d), "l", left)
    parent_r = parenthesis("repeatR", first.at(d), wu_side, "r", right)
    result = exists_h.unpack(h, ext(x, y, parent_l.then(parent_r.symm())))
    b.add("sum_assoc", graph_elim(triples, names, result).generalize(*paths(*vs)))


def book():
    b = Book(tangent()["axioms"])
    for procedure in (prove_ring, prove_arithmetic, prove_scale, prove_fans,
                      prove_fibre, prove_scalar, prove_associativity):
        procedure(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else tangent()))
