"""A Levi-Civita law in a commuting local frame, proved in ToposProof."""
import argparse
import json

from prooflib import (Book, Fact, app, arr, atom, beta, binder, eq, exists, forall, hyp,
                      lam, witness)
from .ring import I, R, add, mul, neg, prove_arithmetic, prove_ring, vars_r
from .sdg import D, affine, prove_kl, sdg

# Components indexed by a frame. No enumeration is needed in the Koszul proof.
J = atom("Index")
V = arr(J, R)
DUALITY = arr(V, V)
GRAM = arr(J, J, R)
JET = arr(J, J, J, R)
CONNECTION = arr(J, J, V)
VARIATION = arr(J, D, J, J, R)
HALF = "half"


def signature():
    theory = sdg()
    theory["sorts"].append("Index")
    theory["operations"][HALF] = R
    theory["axioms"]["two_halves"] = eq(add(HALF, HALF), I)
    return theory


def slots(*ns):
    return [(x, J) for x in ns]


def sub(x, y):
    return add(x, neg(y))


def kos(a, b, c):
    return mul(HALF, sub(add(a, b), c))


def ext(x, pointwise):
    """Discharge a fresh argument on both sides of an equality."""
    _, f, g = pointwise.goal
    if f[0] != "app" or g[0] != "app" or f[2] != x or g[2] != x:
        raise ValueError("extensionality needs two applications")
    return Fact(eq(f[1], g[1]), ["ext", [x, pointwise.proof]])


def prove_polarization(b):
    a, x, y, z = "a", "x", "y", "z"
    comm, assoc = b["add_comm"], b["add_assoc"]
    zero = b["add_zero_right"]
    swap = assoc.at(x, y, z).symm().then(
        comm.at(x, y).under(lambda t: add(t, z)), assoc.at(y, x, z))
    medial = b.add("shuffle", assoc.at(a, x, add(y, z)).then(
        swap.under(lambda t: add(a, t)),
        assoc.at(a, y, add(x, z)).symm()).generalize(*vars_r(a, x, y, z)))
    inv = b.add("add_neg_right", comm.at(x, neg(x)).then(
        b["add_neg"].at(x)).generalize((x, R)))
    undo = b.add("undo", assoc.at(x, y, neg(y)).then(
        inv.at(y).under(lambda t: add(x, t)), zero.at(x)).generalize(*vars_r(x, y)))
    half = b.add("half_double", b["dist"].at(HALF, x, x).then(
        b["dist_right"].at(HALF, HALF, x).symm(),
        b["two_halves"].under(lambda t: mul(t, x)),
        b["mul_one"].at(x)).generalize((x, R)))

    # P(r+s,r+t,s+t)=r. Conversely P(a,b,c)+P(a,c,b)=a.
    pol = medial.at(x, y, x, z).under(lambda t: sub(t, add(y, z))).then(
        undo.at(add(x, x), add(y, z))).under(lambda t: mul(HALF, t)).then(half.at(x))
    b.add("polarize", pol.generalize(*vars_r(x, y, z)))
    shuffle = b.add("move_last", assoc.at(x, y, z).then(
        comm.at(y, z).under(lambda t: add(x, t)),
        assoc.at(x, z, y).symm()).generalize(*vars_r(x, y, z)))
    left, right = sub(add(a, x), y), sub(add(a, y), x)
    group = shuffle.at(a, x, neg(y)).under(lambda t: add(t, right)).then(
        medial.at(sub(a, y), x, add(a, y), neg(x)),
        inv.at(x).under(lambda t: add(add(sub(a, y), add(a, y)), t)),
        zero.at(add(sub(a, y), add(a, y))),
        medial.at(a, neg(y), a, y),
        b["add_neg"].at(y).under(lambda t: add(add(a, a), t)),
        zero.at(add(a, a)))
    identity = b["dist"].at(HALF, left, right).symm().then(
        group.under(lambda t: mul(HALF, t)), half.at(a))
    b.add("unpolarize", identity.generalize(*vars_r(a, x, y)))


def variation(g, dg, family):
    return forall([("i", J), ("d", D), ("j", J), ("k", J)], eq(
        app(family, "i", "d", "j", "k"),
        affine(app(g, "j", "k"), app(dg, "i", "j", "k"), "d")))


def symmetric_variation(family):
    return forall([("i", J), ("d", D), ("j", J), ("k", J)], eq(
        app(family, "i", "d", "j", "k"), app(family, "i", "d", "k", "j")))


def prove_jet(b):
    i, j, k, d = "i", "j", "k", "d"
    g, dg, family = "g", "dg", "family"
    symmetric = symmetric_variation(family)
    expands = variation(g, dg, family)
    same = hyp(0, expands).at(i, d, j, k).symm().then(
        hyp(1, symmetric).at(i, d, j, k),
        hyp(0, expands).at(i, d, k, j)).generalize((d, D))
    unique = b["slope_unique"].at(app(g, j, k), app(dg, i, j, k),
                                   app(g, k, j), app(dg, i, k, j))
    jet = unique.apply(same).generalize(*slots(i, j, k)).intro(symmetric, expands)
    b.add("symmetric_derivative", jet.generalize(
        (g, GRAM), (dg, JET), (family, VARIATION)))


def first_kind(dg, i, j, k):
    return kos(app(dg, i, j, k), app(dg, j, i, k), app(dg, k, i, j))


def covector(dg, i, j):
    return lam("l", J, first_kind(dg, i, j, "l"))


def coefficient(sharp, dg, i, j):
    return app(sharp, covector(dg, i, j))


def christoffel(sharp, dg):
    return lam("i", J, lam("j", J, coefficient(sharp, dg, "i", "j")))


def mutual(flat, sharp):
    def left_inverse(f, g):
        v = binder("v", f, g)
        return forall([(v, V)], eq(app(f, app(g, v)), v))
    return ["conj", left_inverse(flat, sharp), left_inverse(sharp, flat)]


def lower(flat, c, i, j, k):
    return app(flat, app(c, i, j), k)


def symmetric_jet(dg):
    return forall(slots("i", "j", "k"), eq(
        app(dg, "i", "j", "k"), app(dg, "i", "k", "j")))


def levi_civita(flat, dg, c):
    i, j, k = "i", "j", "k"
    torsion = forall(slots(i, j), eq(app(c, i, j), app(c, j, i)))
    compatible = forall(slots(i, j, k), eq(app(dg, i, j, k),
        add(lower(flat, c, i, j, k), lower(flat, c, i, k, j))))
    return ["conj", torsion, compatible]


def evaluate_candidate(sharp, dg, i, j):
    outer = beta(christoffel(sharp, dg), i)
    return outer.under(lambda t: app(t, j)).then(beta(outer.goal[2], j))


def prove_construction(b):
    flat, sharp, dg = "flat", "sharp", "dg"
    i, j, k = "i", "j", "k"
    c = christoffel(sharp, dg)
    symmetric, inverse = symmetric_jet(dg), mutual(flat, sharp)
    xy, yx, z = app(dg, i, j, k), app(dg, j, i, k), app(dg, k, i, j)
    swap = b["add_comm"].at(xy, yx).under(lambda s: mul(HALF, sub(s, z))).then(
        hyp(0, symmetric).at(k, i, j).under(lambda t: kos(yx, xy, t)))
    same = beta(covector(dg, i, j), k).then(swap, beta(covector(dg, j, i), k).symm())
    torsion = evaluate_candidate(sharp, dg, i, j).then(
        ext(k, same).under(lambda a: app(sharp, a)),
        evaluate_candidate(sharp, dg, j, i).symm())
    torsion = b.add("christoffel_symmetric", torsion.generalize(*slots(i, j)).intro(
        symmetric).generalize((sharp, DUALITY), (dg, JET)))

    ij = evaluate_candidate(sharp, dg, i, j).under(lambda a: app(flat, a, k)).then(
        hyp(0, inverse).first().at(covector(dg, i, j)).under(lambda a: app(a, k)),
        beta(covector(dg, i, j), k))
    lower_c = b.add("christoffel_lower", ij.generalize(*slots(i, j, k)).intro(
        inverse).generalize((flat, DUALITY), (sharp, DUALITY), (dg, JET)))

    kk = lower_c.at(flat, sharp, dg).apply(hyp(1, inverse))
    step = kk.at(i, k, j).then(
        hyp(0, symmetric).at(i, k, j).under(lambda t: kos(t, z, yx)))
    identity = kk.at(i, j, k).under(lambda t: add(t, lower(flat, c, i, k, j))).then(
        step.under(lambda t: add(kos(xy, yx, z), t)), b["unpolarize"].at(xy, yx, z))
    both = torsion.at(sharp, dg).apply(hyp(0, symmetric)).both(
        identity.symm().generalize(*slots(i, j, k)))
    b.add("christoffel_law", both.intro(inverse, symmetric).generalize(
        (flat, DUALITY), (sharp, DUALITY), (dg, JET)))


def prove_uniqueness(b):
    flat, sharp, dg, c = "flat", "sharp", "dg", "c"
    i, j, k = "i", "j", "k"
    inverse = mutual(flat, sharp)
    lc = levi_civita(flat, dg, c)
    sym = hyp(0, lc).first()
    metric = hyp(0, lc).second()
    r = lower(flat, c, i, j, k)
    s = lower(flat, c, i, k, j)
    t = lower(flat, c, j, k, i)

    def swap(a, b_, z):
        return sym.at(a, b_).under(lambda v: app(flat, v, z))

    first = metric.at(i, j, k)
    second = metric.at(j, i, k).then(
        swap(j, i, k).under(lambda a: add(a, t)))
    third = metric.at(k, i, j).then(
        swap(k, i, j).under(lambda a: add(a, lower(flat, c, k, j, i))),
        swap(k, j, i).under(lambda a: add(s, a)))
    recover = first.under(lambda a: kos(a, app(dg, j, i, k), app(dg, k, i, j))).then(
        second.under(lambda a: kos(add(r, s), a, app(dg, k, i, j))),
        third.under(lambda a: kos(add(r, s), add(r, t), a)),
        b["polarize"].at(r, s, t))
    low = b.add("koszul_forced", recover.symm().generalize(*slots(i, j, k)).intro(
        lc).generalize((flat, DUALITY), (dg, JET), (c, CONNECTION)))

    same = low.at(flat, dg, c).apply(hyp(0, lc)).at(i, j, k).then(
        beta(covector(dg, i, j), k).symm())
    raised = hyp(1, inverse).second().at(app(c, i, j)).symm().then(
        ext(k, same).under(lambda a: app(sharp, a)),
        evaluate_candidate(sharp, dg, i, j).symm())
    b.add("christoffel_unique", ext(i, ext(j, raised)).intro(inverse, lc).generalize(
        (flat, DUALITY), (sharp, DUALITY), (dg, JET), (c, CONNECTION)))


def unique_connection(flat, dg):
    lc = levi_civita(flat, dg, "c")
    only = forall([("other", CONNECTION)], [
        "imp", levi_civita(flat, dg, "other"), eq("other", "c")])
    return exists("c", CONNECTION, ["conj", lc, only])


def prove_existence(b):
    flat, sharp, dg, other = "flat", "sharp", "dg", "other"
    inverse, symmetric = mutual(flat, sharp), symmetric_jet(dg)
    lc = levi_civita(flat, dg, other)
    law = b["christoffel_law"].at(flat, sharp, dg).apply(hyp(1, inverse), hyp(0, symmetric))
    unique = b["christoffel_unique"].at(flat, sharp, dg, other).apply(
        hyp(2, inverse), hyp(0, lc)).intro(lc).generalize((other, CONNECTION))
    result = witness(unique_connection(flat, dg), christoffel(sharp, dg), law.both(unique))
    theorem = b.add("levi_civita", result.intro(inverse, symmetric).generalize(
        (flat, DUALITY), (sharp, DUALITY), (dg, JET)))

    g, family = "g", "family"
    sym, expansion = symmetric_variation(family), variation(g, dg, family)
    jet = b["symmetric_derivative"].at(g, dg, family).apply(hyp(1, sym), hyp(0, expansion))
    result = theorem.at(flat, sharp, dg).apply(hyp(2, inverse), jet)
    b.add("levi_civita_from_variation", result.intro(inverse, sym, expansion).generalize(
        (flat, DUALITY), (sharp, DUALITY), (g, GRAM), (dg, JET), (family, VARIATION)))


def develop(b):
    prove_ring(b)
    prove_arithmetic(b)
    prove_kl(b)
    prove_polarization(b)
    prove_jet(b)
    prove_construction(b)
    prove_uniqueness(b)
    prove_existence(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
