"""Transport of a finite dual frame and variation of a trace."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam
from . import parallel as pa
from .adjoint import compare, preserves
from .contracted import dual
from .jets import beta_args
from .koszul import J, V, ext, signature
from .metric import PAIR, SUM, vector_vars
from .parallel import EDGE, inward, inverse, outward
from .ring import add, mul
from .sdg import D, affine, i
from .summation import congr
from .trace import (BASIS, COORDS, COV, END, compose, diagonal, frame, linear,
                    prove_composite, resolution)
from .transport import advance

FRAME = (("s", SUM), ("e", BASIS), ("q", COORDS))
MAPS = (("P", END), ("Q", END))
TRACE = (*FRAME, *MAPS, ("d", D), ("A", END), ("N", END), ("T", END))


def push(e, P):
    return lam("m", J, app(P, app(e, "m")))


def pull(q, Q):
    return lam("m", J, compose(app(q, "m"), Q))


def lift(P, Q, d):
    return forall(vector_vars("u", "v"), eq(
        app(Q, advance(app(P, "u"), d, "v")), advance("u", d, "v")))


def change(P, Q):
    return ["conj", linear(P, True), ["conj", linear(Q, True), inverse(P, Q)]]


def prove_frame(b):
    s, e, q, P, Q, t, v, j = "s", "e", "q", "P", "Q", "t", "v", "j"
    h, g = frame(s, e, q), change(P, Q)
    pairs, moves = hyp(1, h), hyp(0, g)
    y, p = push(e, P), pull(q, Q)
    valid = b["compose_linear"].at(app(q, j), Q).apply(
        pairs.first().at(j), moves.second().first())
    linearity = beta(p, j).symm().transport(linear, valid).generalize((j, J))

    law = linear(t)
    composite = compose(t, P)
    good = b["compose_linear"].at(t, P).apply(hyp(0, law), hyp(1, g).first())
    start = hyp(1, g).second().second().at(v).symm().under(lambda x: app(t, x)).then(
        beta(composite, app(Q, v)).symm())
    unfold = hyp(2, h).second().at(composite).apply(good).at(app(Q, v))
    before, after = resolution(e, q, composite, app(Q, v)), resolution(y, p, t, v)
    entry = beta(before, j).then(
        congr(mul, beta_args(p, j, v).symm(), beta(composite, app(e, j)).then(
            beta(y, j).symm().under(lambda x: app(t, x)))), beta(after, j).symm())
    point = start.then(unfold, ext(j, entry).under(lambda x: app(s, x)))
    resolves = point.generalize((v, V)).intro(law).generalize((t, COV))
    b.add("frame_transport", linearity.both(resolves).intro(h, g).generalize(*FRAME, *MAPS))


def prove_dual(b):
    B, H, f, q, P, Q, j, v = "B", "H", "f", "q", "P", "Q", "j", "v"
    h, g, inv = dual(B, f, q), preserves(B, H, P), inverse(P, Q)
    lifted = beta(push(f, P), j)
    moved = hyp(0, inv).at(v).symm()
    original = hyp(2, h).at(j, app(Q, v))
    reduced = beta_args(pull(q, Q), j, v).symm()
    metric = hyp(1, g)
    left = congr(lambda t, w: app(H, t, w), lifted, moved).then(
        metric.at(app(f, j), app(Q, v)), original.first(), reduced)
    right = congr(lambda t, w: app(H, t, w), moved, lifted).then(
        metric.at(app(Q, v), app(f, j)), original.second(), reduced)
    b.add("dual_transport", left.both(right).generalize((j, J), (v, V)).intro(h, g, inv).generalize(
        (B, PAIR), (H, PAIR), (f, BASIS), (q, COORDS), *MAPS))


def prove_edges(b):
    L, d, u, v, j = "L", "d", "u", "v", "j"
    P, Q, h = outward(L, d), inward(L, d), linear(L, True)
    f = b["outward_linear"].at(L, d).apply(hyp(0, h))
    g = b["inward_linear"].at(L, d).apply(hyp(0, h))
    undo = b["outward_inward"].at(L, d).apply(hyp(0, h))
    b.add("edge_change", f.both(g.both(undo)).intro(h).generalize(*EDGE))

    # The inverse sends a transported value with a d-sized error to the
    # original value with exactly the same error, even if v depends on d.
    inv = b["inward_outward"].at(L, d).apply(hyp(0, h))
    fixed = beta_args(Q, v, j).under(lambda t: mul(i(d), t)).then(
        b["affine_fixed"].at(d, app(v, j), app(L, v, j)))
    action = g.at(app(P, u), i(d), v)
    result = action.under(lambda w: app(w, j)).then(
        beta(action.goal[2], j), congr(add, inv.at(u).under(lambda w: app(w, j)), fixed),
        beta(advance(u, d, v), j).symm())
    b.add("edge_lift", ext(j, result).generalize(*vector_vars(u, v)).intro(h).generalize(*EDGE))


def prove_trace(b):
    s, e, q, P, Q, d, A, N, T = "s", "e", "q", "P", "Q", "d", "A", "N", "T"
    j = "j"
    linearity, h, g, step = linear(s), frame(s, e, q), lift(P, Q, d), compare(P, d, A, N, T)
    y, p = push(e, P), pull(q, Q)
    first, last, rate = diagonal(e, q, A), diagonal(y, p, N), diagonal(e, q, T)
    x = app(e, j)
    value = beta(y, j).under(lambda v: app(N, v)).then(hyp(0, step).at(x))
    read = value.under(lambda t: app(Q, t)).then(hyp(1, g).at(app(A, x), app(T, x)))
    both = hyp(2, h).first().at(j).at(app(A, x), i(d), app(T, x))
    point = beta(last, j).then(beta_args(p, j, app(N, app(y, j))),
        read.under(lambda t: app(q, j, t)), both,
        congr(lambda u, v: affine(u, v, d), beta(first, j).symm(), beta(rate, j).symm()),
        beta(advance(first, d, rate), j).symm())
    whole = ext(j, point).under(lambda t: app(s, t)).then(hyp(3, linearity).at(first, i(d), rate))
    b.add("trace_variation", whole.intro(linearity, h, g, step).generalize(*TRACE))


def develop(b):
    pa.develop(b)
    prove_composite(b)
    prove_frame(b)
    prove_dual(b)
    prove_edges(b)
    prove_trace(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
