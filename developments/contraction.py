"""Internal Ricci and scalar contractions, with coordinate formulae."""
import argparse
import json

from prooflib import Book, app, beta, binder, eq, exists, forall, hyp, imp, lam, witness
from . import trace as tr
from .jets import beta_args
from .koszul import GRAM, J, V, ext, mutual, signature, slots
from .metric import PAIR, SUM, matrix_product, symmetric, vector_vars
from .ring import R, mul
from .summation import fubini, row_sums
from .trace import BASIS, COORDS, END, diagonal, frame, linear, trace, trace_law
from .transport import RATE

DUAL = (("s", SUM), ("e", BASIS), ("q", COORDS))


def ricci_operator(C, v, w):
    u = binder("u", C, v, w)
    return lam(u, V, app(C, u, w, v))


def ricci(s, e, q, C):
    return lam("v", V, lam("w", V, trace(s, e, q, ricci_operator(C, "v", "w"))))


def ricci_law(s, C, T):
    return forall(vector_vars("v", "w"), trace_law(
        s, ricci_operator(C, "v", "w"), app(T, "v", "w")))


def admits_ricci(C):
    return forall(vector_vars("v", "w"), linear(ricci_operator(C, "v", "w"), True))


def covector(e, T, w):
    k = binder("k", e, T, w)
    return lam(k, J, app(T, app(e, k), w))


def raise_map(e, sharp, T):
    return lam("w", V, app(sharp, covector(e, T, "w")))


def raised(e, flat, T, L):
    return forall(vector_vars("w"), eq(app(flat, app(L, "w")), covector(e, T, "w")))


def scalar_law(s, e, flat, T, u):
    return exists("L", END, ["conj", raised(e, flat, T, "L"), trace_law(s, "L", u)])


def scalar(s, e, q, sharp, T):
    return trace(s, e, q, raise_map(e, sharp, T))


def prove_ricci(b):
    s, e, q, C, T, v, w = "s", "e", "q", "C", "T", "v", "w"
    h, f, a = fubini(s), frame(s, e, q), admits_ricci(C)
    op, result = ricci_operator(C, v, w), ricci(s, e, q, C)
    scope = (*DUAL, (C, RATE))
    value = b["traced"].at(s, e, q, op).apply(hyp(2, h), hyp(1, f), hyp(0, a).at(v, w))
    law = beta_args(result, v, w).symm().transport(lambda z: trace_law(s, op, z), value)
    intro = b.add("ricci_trace", law.generalize(*vector_vars(v, w)).intro(
        h, f, a).generalize(*scope))

    # A single dual frame suffices for uniqueness, even before proving linearity.
    condition = ricci_law(s, C, T)
    read = b["trace_in_frame"].at(s, e, q, op, app(T, v, w)).apply(
        hyp(1, f), hyp(0, condition).at(v, w))
    same = read.symm().then(beta_args(result, v, w).symm())
    unique = b.add("ricci_forced", ext(v, ext(w, same)).intro(f, condition).generalize(
        *scope, (T, PAIR)))
    only = unique.at(s, e, q, C, T).apply(hyp(2, f), hyp(0, condition))
    exists_unique = exists("A", PAIR, ["conj", ricci_law(s, C, "A"),
        forall([(T, PAIR)], imp(condition, eq(T, "A")))])
    exists_part = intro.at(s, e, q, C).apply(hyp(2, h), hyp(1, f), hyp(0, a))
    pair = exists_part.both(only.intro(condition).generalize((T, PAIR)))
    b.add("unique_ricci", witness(exists_unique, result, pair).intro(
        h, f, a).generalize(*scope))


def prove_scalar(b):
    s, e, q, flat, sharp, T = "s", "e", "q", "flat", "sharp", "T"
    w, u, L = "w", "u", "L"
    inv = mutual(flat, sharp)
    op, number = raise_map(e, sharp, T), scalar(s, e, q, sharp, T)
    h, f, linearity = fubini(s), frame(s, e, q), linear(op, True)
    scope = (*DUAL, (flat, END), (sharp, END), (T, PAIR))
    point = beta(op, w).under(lambda t: app(flat, t)).then(
        hyp(1, inv).first().at(covector(e, T, w)))
    traced = b["traced"].at(s, e, q, op).apply(hyp(3, h), hyp(2, f), hyp(0, linearity))
    proof = witness(scalar_law(s, e, flat, T, number), op,
                    point.generalize((w, V)).both(traced))
    intro = b.add("scalar_trace", proof.intro(h, f, inv, linearity).generalize(*scope))

    condition = scalar_law(s, e, flat, T, u)
    data = hyp(0, condition[3])
    same = hyp(2, inv).second().at(app(L, w)).symm().then(
        data.first().at(w).under(lambda t: app(sharp, t)), beta(op, w).symm())
    read = b["trace_in_frame"].at(s, e, q, L, u).apply(hyp(3, f), data.second())
    value = read.symm().then(ext(w, same).under(lambda t: trace(s, e, q, t)))
    unique = b.add("scalar_forced", hyp(0, condition).unpack(L, value).intro(
        f, inv, condition).generalize(*scope, (u, R)))
    only = unique.at(s, e, q, flat, sharp, T, u).apply(
        hyp(3, f), hyp(2, inv), hyp(0, condition))
    exists_unique = exists("r", R, ["conj", scalar_law(s, e, flat, T, "r"),
        forall([(u, R)], imp(condition, eq(u, "r")))])
    exists_part = intro.at(s, e, q, flat, sharp, T).apply(
        hyp(3, h), hyp(2, f), hyp(1, inv), hyp(0, linearity))
    pair = exists_part.both(only.intro(condition).generalize((u, R)))
    b.add("unique_scalar", witness(exists_unique, number, pair).intro(
        h, f, inv, linearity).generalize(*scope))


def projections():
    return lam("m", J, lam("v", V, app("v", "m")))


def ricci_terms(e, C, v, w):
    return lam("a", J, app(C, app(e, "a"), w, v, "a"))


def weighted(e, h, T, reverse=False):
    i, j = ("n", "m") if reverse else ("m", "n")
    return lam("m", J, lam("n", J, mul(
        app(h, "m", "n"), app(T, app(e, i), app(e, j)))))


def prove_coordinates(b):
    s, e, C, v, w, j = "s", "e", "C", "v", "w", "j"
    q = projections()
    op = ricci_operator(C, v, w)
    ej = app(e, j)
    entry = beta(diagonal(e, q, op), j).then(
        beta_args(q, j, app(op, ej)),
        beta(op, ej).under(lambda z: app(z, j)),
        beta(ricci_terms(e, C, v, w), j).symm())
    read = beta_args(ricci(s, e, q, C), v, w).then(ext(j, entry).under(lambda z: app(s, z)))
    b.add("ricci_components", read.generalize((s, SUM), (e, BASIS), (C, RATE),
                                               *vector_vars(v, w)))

    T, h, k = "T", "h", "k"
    scope = ((s, SUM), (e, BASIS), (h, GRAM), (T, PAIR))
    sharp = matrix_product(s, h)
    raised_op = raise_map(e, sharp, T)
    m, n = weighted(e, h, T, True), weighted(e, h, T)
    y = covector(e, T, ej)
    expand = beta_args(sharp, y, j)
    inside = expand.goal[2][2]
    prod = beta(inside, k).then(
        beta(y, k).under(lambda z: mul(app(h, j, k), z)),
        beta_args(m, j, k).symm())
    row = beta(diagonal(e, q, raised_op), j).then(
        beta_args(q, j, app(raised_op, ej)),
        beta(raised_op, ej).under(lambda z: app(z, j)), expand,
        ext(k, prod).under(lambda z: app(s, z)), beta(row_sums(s, m), j).symm())
    first = b.add("raised_diagonal", ext(j, row).under(lambda z: app(s, z)).generalize(*scope))
    # Exchange the two finite indices. Symmetry is needed only for h, never T.
    sym, f = symmetric(h), fubini(s)
    swap = beta_args(m, j, k).then(
        hyp(0, sym).at(j, k).under(lambda z: mul(z, app(T, app(e, k), ej))),
        beta_args(n, k, j).symm()).generalize(*slots(j, k))
    rhs = first.at(s, e, h, T).then(hyp(1, f).at(m, n).apply(swap))
    b.add("scalar_components", rhs.intro(f, sym).generalize(*scope))


def develop(b):
    tr.develop(b)
    prove_ricci(b)
    prove_scalar(b)
    prove_coordinates(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
