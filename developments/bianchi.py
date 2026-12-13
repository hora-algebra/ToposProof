"""Alternation and the algebraic Bianchi identity for measured curvature."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam
from . import connection, differential, directions, transport as tr
from .connection import FIELD, along, field_bilinear
from .directions import based, bilinear_along, symmetric_along, symmetric_rate, torsion_free
from .jets import beta_args, signature
from .koszul import J, V, sub
from .metric import vector_vars
from .observed import measures
from .ring import O, add, neg, vars_r
from .sdg import D, i
from .summation import congr
from .tensorial import DATA, formula
from .transport import GAMMA, NEARBY, RATE, SECTION, curvature_vector, first_order

ARGS = (*vector_vars("a", "b", "r"), ("j", J))
SQUARES = (*SECTION, ("C", RATE))


def seed(G, P, a, b, r, j):
    return add(app(P, a, b, r, j), app(G, a, app(G, b, r), j))


def cyclic(x, y, z):
    return add(add(x, y), z)


def skew(C):
    return forall(ARGS, eq(app(C, "a", "b", "r", "j"), neg(app(C, "b", "a", "r", "j"))))


def cycle(C):
    a, b, r, j = "a", "b", "r", "j"
    return forall(ARGS, eq(cyclic(app(C, a, b, r, j), app(C, b, r, a, j),
                                  app(C, r, a, b, j)), O))


def torsion_field(F):
    return forall(vector_vars("x"), torsion_free(app(F, "x")))


def prove_telescope(b):
    x, y, z = "x", "y", "z"
    cancel = b["add_assoc"].at(sub(x, y), y, neg(z)).symm().then(
        b["add_assoc"].at(x, neg(y), y).under(lambda a: add(a, neg(z))),
        b["add_neg"].at(y).under(lambda a: add(add(x, a), neg(z))),
        b["add_zero_right"].at(x).under(lambda a: add(a, neg(z))))
    pair = b.add("telescope", cancel.generalize(*vars_r(x, y, z)))
    loop = cancel.under(lambda a: add(a, sub(z, x))).then(pair.at(x, z, x), b["add_neg_right"].at(x))
    b.add("close_cycle", loop.generalize(*vars_r(x, y, z)))


def prove_first(bk):
    G, P, C, j = "G", "P", "C", "j"
    a, b, r = "a", "b", "r"
    S = lambda a, b, r: seed(G, P, a, b, r, j)
    spec = formula(G, P, C)
    torsion, rate = torsion_free(G), symmetric_rate(P)
    first = hyp(0, spec).at(a, b, r).under(lambda t: app(t, j)).then(
        beta(curvature_vector(G, P, a, b, r), j),
        bk["difference_pair"].at(app(P, a, b, r, j), app(G, a, app(G, b, r), j),
                                  app(P, b, a, r, j), app(G, b, app(G, a, r), j)).symm())
    first = bk.add("seed_difference", first.generalize(*ARGS).intro(spec).generalize(*DATA))
    eqn = first.at(G, P, C).apply(hyp(0, spec))
    invert = eqn.at(a, b, r, j).then(bk["neg_sub"].at(S(b, a, r), S(a, b, r)).symm(),
                                      eqn.at(b, a, r, j).symm().under(neg))
    bk.add("curvature_skew", invert.generalize(*ARGS).intro(spec).generalize(*DATA))
    swap = congr(add, hyp(0, rate).at(a, b, r).under(lambda v: app(v, j)),
                 hyp(1, torsion).at(b, r).under(lambda v: app(G, a, v, j)))
    swap = bk.add("seed_symmetric", swap.generalize(*ARGS).intro(torsion, rate).generalize(*DATA[:2]))

    sym = swap.at(G, P).apply(hyp(2, torsion), hyp(1, rate))
    x, y, z = S(a, b, r), S(b, a, r), S(r, a, b)
    one = eqn.at(a, b, r, j)
    two = eqn.at(b, r, a, j).then(congr(sub, sym.at(b, r, a, j), sym.at(r, b, a, j)))
    three = eqn.at(r, a, b, j).then(sym.at(a, r, b, j).under(lambda t: sub(z, t)))
    loop = congr(cyclic, one, two, three).then(bk["close_cycle"].at(x, y, z))
    bk.add("first_bianchi", loop.generalize(*ARGS).intro(torsion, rate, spec).generalize(*DATA))


def prove_measured(bk):
    G, P, K, C = "G", "P", "K", "C"
    a, b, r, o = "a", "b", "r", "o"
    first, both, observed = first_order(G, P, K), bilinear_along(K), measures(G, K, C)
    c = lam("n", J, O)
    assumed = hyp(1, both)
    left = bk["shift_direction"].at(K).apply(assumed)
    right = bk["shift_vector"].at(K).apply(assumed)
    witnessed = bk["curvature_measured"].at(G, P, K).apply(hyp(2, first), left, right)
    result = curvature_vector(G, P, a, b, r)
    point = bk["observation_unique"].at(G, K, a, b, c, r, app(C, a, b, r), result).apply(
        hyp(0, observed).at(a, b, c, r), witnessed.at(a, b, c, r))
    calc = bk.add("observed_formula", point.generalize(*vector_vars(a, b, r)).intro(
        first, both, observed).generalize(*SQUARES))
    tf, along_tf = torsion_free(G), symmetric_along(K)
    formula_at = calc.at(G, P, K, C).apply(hyp(4, first), hyp(3, both), hyp(0, observed))
    derivative = bk["rate_torsion_free"].at(G, P, K).apply(hyp(4, first), hyp(1, along_tf))
    skew_at = bk["curvature_skew"].at(G, P, C).apply(formula_at)
    cyclic_at = bk["first_bianchi"].at(G, P, C).apply(hyp(2, tf), derivative, formula_at)
    result = bk.add("algebraic_from_rate", skew_at.both(cyclic_at).intro(
        first, both, tf, along_tf, observed).generalize(*SQUARES))

    origin, start = eq(i(o), O), based(o, G, K)
    jet = bk["connection_jet"].at(o, G, K).apply(hyp(5, origin), hyp(4, start))
    known = result.at(G, P, K, C).apply(hyp(0, jet.goal[3]).first(), hyp(4, both),
        hyp(3, tf), hyp(2, along_tf), hyp(1, observed))
    bk.add("measured_bianchi", jet.unpack(P, known).intro(
        origin, start, both, tf, along_tf, observed).generalize(
            (o, D), (G, GAMMA), (K, NEARBY), (C, RATE)))


def prove_chart(bk):
    F, x, C, o, a, d = "F", "x", "C", "o", "a", "d"
    K = along(F, x)
    field, tf = field_bilinear(F), torsion_field(F)
    path = beta_args(K, a, d).symm().transport(
        torsion_free, hyp(0, tf).at(tr.advance(x, d, a)))
    path = bk.add("path_torsion", path.generalize(
        (a, V), (d, D)).intro(tf).generalize((F, FIELD), (x, V)))
    obs = measures(app(F, x), K, C)
    zero = bk["covers"].at(O).apply(bk["mul_zero"].at(O))
    origin = hyp(0, eq(i(o), O))
    start = bk["field_based"].at(o, F, x).apply(origin)
    valid = bk["field_bilinear"].at(F, x).apply(hyp(3, field))
    inherited = path.at(F, x).apply(hyp(2, tf))
    result = bk["measured_bianchi"].at(o, app(F, x), K, C).apply(
        origin, start, valid, hyp(2, tf).at(x), inherited, hyp(1, obs))
    bk.add("chart_first_bianchi", zero.unpack(o, result).intro(field, tf, obs).generalize(
        (F, FIELD), (x, V), (C, RATE)))


def develop(b):
    directions.develop(b)
    differential.prove_chart(b)
    connection.prove_field(b)
    prove_telescope(b)
    prove_first(b)
    prove_measured(b)
    prove_chart(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
