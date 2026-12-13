"""Trace invariance under a change of finite dual frame."""
import argparse
import json

from prooflib import app, arr, beta, binder, Book, eq, forall, hyp, imp, lam
from . import algebra, summation
from .jets import beta_args
from .koszul import J, V, ext, signature, slots
from .metric import SUM, vector_vars
from .ring import R, add, mul
from .summation import LABELS, four_sum, fubini, row_sums

END = arr(V, V)
COV = arr(V, R)
BASIS = arr(J, V)
COORDS = arr(J, COV)


def combination(x, a, y):
    return lam("n", J, add(app(x, "n"), mul(a, app(y, "n"))))


def linear(q, vector=False):
    x, a, y = "v0", "r0", "w0"
    u, v = app(q, x), app(q, y)
    rhs = combination(u, a, v) if vector else add(u, mul(a, v))
    return forall([(x, V), (a, R), (y, V)], eq(app(q, combination(x, a, y)), rhs))


def compose(t, L):
    return lam("v1", V, app(t, app(L, "v1")))


def resolution(x, p, t, v):
    return lam("k", J, mul(app(p, "k", v), app(t, app(x, "k"))))


def frame(s, x, p):
    entries = forall(slots("i"), linear(app(p, "i")))
    total = forall([("t", COV)], imp(linear("t"), forall(vector_vars("v"), eq(
        app("t", "v"), app(s, resolution(x, p, "t", "v"))))))
    return ["conj", entries, total]


def diagonal(x, p, L):
    return lam("j", J, app(p, "j", app(L, app(x, "j"))))


def trace(s, x, p, L):
    return app(s, diagonal(x, p, L))


def trace_law(s, L, u):
    x = binder("x", s, L, u)
    p = binder("p", s, L, u, x)
    return forall([(x, BASIS), (p, COORDS)], imp(
        frame(s, x, p), eq(trace(s, x, p, L), u)))


def left_matrix(x, p, y, q, L):
    return lam("i", J, resolution(y, q, compose(app(p, "i"), L), app(x, "i")))


def right_matrix(x, p, y, q, L):
    return lam("j", J, resolution(x, p, app(q, "j"), app(L, app(y, "j"))))


PAIR = (("x", BASIS), ("p", COORDS))
TWO = (*PAIR, ("y", BASIS), ("q", COORDS), ("L", END))


def prove_composite(b):
    t, L, x, y, a = "t", "L", "x", "y", "a"
    ht, hL = linear(t), linear(L, True)
    f = compose(t, L)
    proof = beta(f, combination(x, a, y)).then(
        hyp(0, hL).at(x, a, y).under(lambda v: app(t, v)),
        hyp(1, ht).at(app(L, x), a, app(L, y)),
        summation.congr(lambda u, v: add(u, mul(a, v)), beta(f, x).symm(), beta(f, y).symm()))
    b.add("compose_linear", proof.generalize((x, V), (a, R), (y, V)).intro(ht, hL).generalize(
        (t, COV), (L, END)))


def prove_frames(b):
    s, x, p, y, q, L, i, j = "s", "x", "p", "y", "q", "L", "i", "j"
    left, right = frame(s, x, p), frame(s, y, q)
    end = linear(L, True)
    A, B = left_matrix(x, p, y, q, L), right_matrix(x, p, y, q, L)
    scope = ((s, SUM), *TWO)

    # Expand the linear functional p_i ∘ L in the other frame.
    pi, xi = app(p, i), app(x, i)
    cov = b["compose_linear"].at(pi, L).apply(hyp(2, left).first().at(i), hyp(0, end))
    pairing = hyp(1, right).second().at(compose(pi, L)).apply(cov).at(xi)
    row = beta(diagonal(x, p, L), i).then(
        beta(compose(pi, L), xi).symm(), pairing,
        beta(A, i).symm().under(lambda t: app(s, t)), beta(row_sums(s, A), i).symm())
    formula = ext(i, row).under(lambda t: app(s, t))
    first = b.add("expand_left", formula.intro(left, right, end).generalize(*scope))

    # The second expansion uses q_j on L(y_j).
    qj, yj = app(q, j), app(y, j)
    pairing = hyp(1, left).second().at(qj).apply(hyp(0, right).first().at(j)).at(app(L, yj))
    col = beta(diagonal(y, q, L), j).then(
        pairing, beta(B, j).symm().under(lambda t: app(s, t)), beta(row_sums(s, B), j).symm())
    formula = ext(j, col).under(lambda t: app(s, t))
    second = b.add("expand_right", formula.intro(left, right).generalize(*scope))

    exchanged = beta_args(A, i, j).then(
        beta(compose(pi, L), yj).under(lambda t: mul(app(qj, xi), t)),
        b["mul_comm"].at(app(qj, xi), app(pi, app(L, yj))), beta_args(B, j, i).symm())
    switch = b.add("frame_transpose", exchanged.generalize(*slots(i, j)).generalize(*TWO))
    f, g, e = hyp(2, left), hyp(1, right), hyp(0, end)
    params = [s, x, p, y, q, L]
    result = first.at(*params).apply(f, g, e).then(
        hyp(3, fubini(s)).at(A, B).apply(switch.at(*params[1:])),
        second.at(*params).apply(f, g).symm())
    change = b.add("trace_invariant", result.intro(
        fubini(s), left, right, end).generalize(*scope))

    total = four_sum(s)
    hf = b["four_fubini"].at(s, *LABELS).apply(hyp(3, total))
    same = change.at(*params).apply(hf, f, g, e)
    b.add("trace_in_four", same.intro(total, left, right, end).generalize(
        *scope, *slots(*LABELS)))


def prove_trace_law(b):
    s, L, x, p, y, q, u = "s", "L", "x", "p", "y", "q", "u"
    scope = ((s, SUM), *PAIR, (L, END))
    left, right = frame(s, x, p), frame(s, y, q)
    h, valid = fubini(s), linear(L, True)
    compare = b["trace_invariant"].at(s, x, p, y, q, L).apply(
        hyp(3, h), hyp(2, left), hyp(0, right), hyp(1, valid))
    all_frames = compare.symm().intro(right).generalize(("y", BASIS), ("q", COORDS))
    b.add("traced", all_frames.intro(h, left, valid).generalize(*scope))
    law = trace_law(s, L, u)
    read = hyp(0, law).at(x, p).apply(hyp(1, left))
    b.add("trace_in_frame", read.intro(left, law).generalize(*scope, (u, R)))


def develop(b):
    algebra.develop(b)
    summation.develop(b)
    prove_composite(b)
    prove_frames(b)
    prove_trace_law(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
