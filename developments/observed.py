"""A single trilinear tensor recovered from all local transport squares."""
import argparse
import json

from prooflib import Book, app, eq, exists, forall, hyp, imp, lam, witness
from . import connection, directions, tensorial, transport as tr
from .connection import joint
from .directions import RAYS, based, bilinear_along
from .jets import signature
from .koszul import J, ext
from .metric import vector_vars
from .multilinear import multilinear
from .ring import O
from .sdg import D, i
from .tensorial import computed, formula
from .transport import GAMMA, NEARBY, RATE, SECTION, first_order, observed


def measures(G, K, C):
    return forall(vector_vars("a", "b", "c", "r"), observed(
        G, K, "a", "b", "c", "r", app(C, "a", "b", "r")))


def unique_tensor(G, K):
    uniqueness = forall([("T", RATE)], imp(measures(G, K, "T"), eq("T", "C")))
    return exists("C", RATE, ["conj",
        ["conj", multilinear("C", 3), measures(G, K, "C")], uniqueness])


def prove_observation(bk):
    G, P, K, C = "G", "P", "K", "C"
    a, b, c, r, T = "a", "b", "c", "r", "T"
    observe = lambda z: observed(G, K, a, b, c, r, z)
    first = first_order(G, P, K)
    bilinear = bilinear_along(K)
    spec = formula(G, P, C)
    left = bk["shift_direction"].at(K).apply(hyp(1, bilinear))
    right = bk["shift_vector"].at(K).apply(hyp(1, bilinear))
    fixed = bk["curvature_measured"].at(G, P, K).apply(
        hyp(2, first), left, right).at(a, b, c, r)
    read = hyp(0, spec).at(a, b, r).symm().transport(observe, fixed)
    bk.add("formula_measures", read.generalize(*vector_vars(a, b, c, r)).intro(
        first, bilinear, spec).generalize(*SECTION, (C, RATE)))

    # Arbitrary mixed velocity is quantified in the observation. To compare
    # two candidate tensors a single, explicitly constructed value is enough.
    zero = lam("n", J, O)
    h, k = measures(G, K, C), measures(G, K, T)
    point = bk["observation_unique"].at(
        G, K, a, b, zero, r, app(T, a, b, r), app(C, a, b, r)).apply(
            hyp(0, k).at(a, b, zero, r), hyp(1, h).at(a, b, zero, r))
    only = ext(a, ext(b, ext(r, point))).intro(k).generalize((T, RATE))
    unique = bk.add("tensor_forced", only.intro(h).generalize(
        (G, GAMMA), (K, NEARBY), (C, RATE)))
    linear = multilinear(C, 3)
    data = hyp(1, linear).both(hyp(0, h)).both(unique.at(G, K, C).apply(hyp(0, h)))
    found = witness(unique_tensor(G, K), C, data)
    bk.add("tensor_witness", found.intro(linear, h).generalize(
        (G, GAMMA), (K, NEARBY), (C, RATE)))


def prove_tensor(bk):
    o, G, P, K = "o", "G", "P", "K"
    origin, base = eq(i(o), O), based(o, G, K)
    smooth, valid = joint(o, K), bilinear_along(K)
    first = first_order(G, P, K)
    result = computed(G, P)
    g = bk["base_bilinear"].at(o, G, K).apply(hyp(3, base), hyp(1, valid))
    p = bk["rate_trilinear"].at(o, G, P, K).apply(
        hyp(4, origin), hyp(0, first), hyp(2, smooth), hyp(1, valid))
    tensor = bk["computed_tensor"].at(G, P).apply(g, p)
    observed_all = bk["formula_measures"].at(G, P, K, result).apply(
        hyp(0, first), hyp(1, valid), bk["curvature_formula"].at(G, P))
    answer = bk["tensor_witness"].at(G, K, result).apply(tensor, observed_all)
    at_rate = bk.add("tensor_from_rate", answer.intro(
        origin, base, smooth, valid, first).generalize((o, D), *SECTION))

    jet = bk["connection_jet"].at(o, G, K).apply(hyp(3, origin), hyp(2, base))
    result = at_rate.at(o, G, P, K).apply(hyp(4, origin), hyp(3, base), hyp(2, smooth),
                                           hyp(1, valid), hyp(0, jet.goal[3]).first())
    bk.add("transport_tensor", jet.unpack(P, result).intro(
        origin, base, smooth, valid).generalize(*RAYS))


def prove_chart(bk):
    from .connection import FIELD, along, field_bilinear
    from .koszul import V
    x, F, o = "x", "F", "o"
    valid = field_bilinear(F)
    zero = bk["covers"].at(O).apply(bk["mul_zero"].at(O))
    origin = hyp(0, eq(i(o), O))
    base = bk["field_based"].at(o, F, x).apply(origin)
    smooth = bk["field_joint"].at(o, F, x).apply(origin)
    bilinear = bk["field_bilinear"].at(F, x).apply(hyp(1, valid))
    local = bk["transport_tensor"].at(o, app(F, x), along(F, x)).apply(
        origin, base, smooth, bilinear)
    bk.add("chart_curvature", zero.unpack(o, local).intro(valid).generalize(
        (F, FIELD), (x, V)))


def develop(b):
    connection.develop(b)
    tr.prove_routes(b)
    tr.prove_along(b)
    tr.prove_square(b)
    tr.prove_measurement(b)
    directions.prove_rate(b)
    directions.prove_shifts(b)
    tensorial.prove_block(b)
    tensorial.prove_slots(b)
    tensorial.prove_tensor(b)
    prove_observation(b)
    prove_tensor(b)
    prove_chart(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
