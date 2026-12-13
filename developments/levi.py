"""Recover the bilinear Levi-Civita map from symmetric coordinate variations."""
import argparse
import json

from prooflib import Book, app, eq, exists, forall, hyp, imp, lam, witness
from . import extension as ex, jets, koszul
from .extension import restrict, standard
from .jets import beta_args, jet_law, signature, through
from .koszul import (CONNECTION, DUALITY, GRAM, JET, V, VARIATION, ext, levi_civita,
                     slots, symmetric_variation, unique_connection, variation)
from .metric import SUM, matrix_product, perfect, vector_vars
from .multilinear import multilinear
from .ring import O
from .sdg import D, i
from .summation import congr
from .trace import BASIS, combination, linear
from .transport import GAMMA

FRAME = (("s", SUM), ("e", BASIS))
POINT = (*FRAME, ("flat", DUALITY), ("dg", JET))
LOCAL = (*FRAME, ("g", GRAM), ("family", VARIATION))


def law(e, flat, dg, G):
    return ["conj", multilinear(G, 2), levi_civita(flat, dg, restrict(e, G))]


def unique_map(e, flat, dg):
    only = forall([("H", GAMMA)], imp(law(e, flat, dg, "H"), eq("H", "G")))
    return exists("G", GAMMA, ["conj", law(e, flat, dg, "G"), only])


def measured(s, e, g, family, G):
    return exists("dg", JET, ["conj", variation(g, "dg", family),
        law(e, matrix_product(s, g), "dg", G)])


def measured_unique(s, e, g, family):
    only = forall([("H", GAMMA)], imp(measured(s, e, g, family, "H"), eq("H", "G")))
    return exists("G", GAMMA, ["conj", measured(s, e, g, family, "G"), only])


def prove_unique(b):
    s, e, flat, dg = "s", "e", "flat", "dg"
    G, H, C = "G", "H", "c"
    given = unique_connection(flat, dg)
    coeff = given[3]
    g, h = law(e, flat, dg, G), law(e, flat, dg, H)
    std = standard(s, e)
    only = hyp(2, coeff).second()

    def compare(k, l, n):
        return only.at(restrict(e, k)).apply(hyp(n, l).second())

    same = compare(H, h, 0).then(compare(G, g, 1).symm())
    extensional = b["bilinear_determined"].at(s, e, H, G).apply(
        hyp(3, std).second(), hyp(0, h).first(), hyp(1, g).first(), same)
    forced = b.add("lc_map_forced", extensional.intro(std, coeff, g, h).generalize(
        *POINT, (C, CONNECTION), (G, GAMMA), (H, GAMMA)))

    linearity = linear(s)
    supported = ex.represents(e, C, G)
    represented = hyp(0, supported)
    transfer = represented.second().symm().transport(
        lambda t: levi_civita(flat, dg, t), hyp(1, coeff).first())
    lift = b.add("lc_lift", represented.first().both(transfer).intro(
        coeff, supported).generalize((e, BASIS), (flat, DUALITY), (dg, JET),
                                    (C, CONNECTION), (G, GAMMA)))
    other = forced.at(s, e, flat, dg, C, G, H).apply(
        hyp(3, std), hyp(2, coeff), hyp(1, g), hyp(0, h))
    pair = hyp(0, g).both(other.intro(h).generalize((H, GAMMA)))
    result = b.add("lc_map_witness", witness(unique_map(e, flat, dg), G, pair).intro(
        std, coeff, g).generalize(*POINT, (C, CONNECTION), (G, GAMMA)))

    candidate = ex.extension(s, C)
    realization = b["extension_law"].at(s, e, C).apply(hyp(3, linearity), hyp(2, std))
    value = lift.at(e, flat, dg, C, candidate).apply(hyp(0, coeff), realization)
    conclusion = result.at(s, e, flat, dg, C, candidate).apply(hyp(2, std), hyp(0, coeff), value)
    b.add("bilinear_levi_civita", hyp(0, given).unpack(C, conclusion).intro(
        linearity, std, given).generalize(*POINT))


def prove_path(b):
    o, s, e, g, family, dg = "o", "s", "e", "g", "family", "dg"
    G, H, m = "G", "H", "m"
    flat = matrix_product(s, g)
    scope = (*LOCAL, (dg, JET))
    jet = jet_law(g, dg, family)
    maps = unique_map(e, flat, dg)
    holds = maps[3]
    other = measured(s, e, g, family, H)
    alt = hyp(0, ["conj", variation(g, m, family), law(e, flat, m, H)])
    eq_jet = hyp(3, jet).second().at(m).apply(alt.first())
    converted = eq_jet.transport(lambda u: law(e, flat, u, H), alt.second())
    same = hyp(2, holds).second().at(H).apply(converted)
    only = hyp(0, other).unpack(m, same).intro(other).generalize((H, GAMMA))
    present = witness(measured(s, e, g, family, G), dg,
                      hyp(1, jet).first().both(hyp(0, holds).first()))
    full = witness(measured_unique(s, e, g, family), G, present.both(only))
    lift = b.add("measured_from_map", full.intro(jet, holds).generalize(*scope, (G, GAMMA)))
    step = lift.at(s, e, g, family, dg, G).apply(hyp(2, jet), hyp(0, holds))
    data = b.add("measured_from_jet", hyp(0, maps).unpack(G, step).intro(
        jet, maps).generalize(*scope))

    h, std = linear(s), standard(s, e)
    origin, start = eq(i(o), O), through(g, family, o)
    good, symmetric = perfect(s, g), symmetric_variation(family)
    lc = b["levi_civita_from_paths"].at(o, s, g, family).apply(
        hyp(3, origin), hyp(2, start), hyp(1, good), hyp(0, symmetric))
    pair = hyp(0, ["conj", jet, unique_connection(flat, dg)])
    bilinear = b["bilinear_levi_civita"].at(s, e, flat, dg).apply(
        hyp(6, h), hyp(5, std), pair.second())
    concl = data.at(s, e, g, family, dg).apply(pair.first(), bilinear)
    b.add("lc_from_paths", lc.unpack(dg, concl).intro(
        h, std, origin, start, good, symmetric).generalize((o, D), *LOCAL))


def flip(G):
    return lam("u", V, lam("w", V, app(G, "w", "u")))


def prove_torsion(b):
    s, e, G, x, k, y, v = "s", "e", "G", "x", "k", "y", "v"
    H = flip(G)
    z = combination(x, k, y)
    h, std = multilinear(G, 2), standard(s, e)
    valid = hyp(0, h)

    def slot(pos):
        def at(t):
            return beta_args(H, v, t) if pos else beta_args(H, t, v)
        linear = (valid.first() if pos else valid.second()).at(v, x, k, y)
        step = at(z).then(linear, congr(lambda a, b: combination(a, k, b),
                                         at(x).symm(), at(y).symm()))
        return step.generalize((v, V), *ex.SCALARS)

    both = b.add("flip_bilinear", slot(0).both(slot(1)).intro(h).generalize((G, GAMMA)))
    a, z1 = "a", "z1"
    A, Z = app(e, a), app(e, z1)
    symmetry = forall(slots("i", "j"), eq(app(restrict(e, G), "i", "j"),
                                         app(restrict(e, G), "j", "i")))
    point = beta_args(restrict(e, H), a, z1).then(
        beta_args(H, A, Z), beta_args(restrict(e, G), z1, a).symm(),
        hyp(0, symmetry).at(z1, a))
    same = b["bilinear_determined"].at(s, e, H, G).apply(
        hyp(2, std).second(), both.at(G).apply(hyp(1, h)), hyp(1, h), ext(a, ext(z1, point)))
    result = same.symm().under(lambda t: app(t, x, y)).then(beta_args(H, x, y))
    torsion = b.add("torsion_on_vectors", result.generalize(*vector_vars(x, y)).intro(
        std, h, symmetry).generalize(*FRAME, (G, GAMMA)))

    g, family, dg = "g", "family", "dg"
    condition = measured(s, e, g, family, G)
    info = hyp(0, condition[3]).second()
    answer = torsion.at(s, e, G).apply(hyp(2, std), info.first(), info.second().first())
    b.add("lc_torsion_free", hyp(0, condition).unpack(dg, answer).intro(
        std, condition).generalize(*LOCAL, (G, GAMMA)))


def develop(b):
    ex.develop(b)
    koszul.prove_kl(b)
    koszul.prove_jet(b)
    koszul.prove_construction(b)
    koszul.prove_uniqueness(b)
    koszul.prove_existence(b)
    jets.prove_metric(b)
    jets.prove_slopes(b)
    jets.prove_jet(b)
    jets.prove_lc(b)
    prove_unique(b)
    prove_path(b)
    prove_torsion(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
