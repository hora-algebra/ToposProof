"""Differentiate the intrinsic Ricci and scalar traces in a moving frame."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, lam
from . import moving
from .adjoint import preserves
from .carried import variation
from .contracted import FRAME, dual
from .contraction import ricci_law, ricci_operator
from .jets import beta_args
from .koszul import J, V, ext, signature
from .metric import PAIR, vector_vars
from .moving import MAPS, change, lift, pull, push
from .ring import R
from .sdg import D, affine, i
from .summation import congr
from .trace import END, diagonal, frame, linear, trace, trace_law
from .transport import RATE, advance

SQUARE = (("P", END), ("d", D), ("C", RATE), ("N", RATE), ("T", RATE))
RICCI = (*moving.FRAME, *MAPS, *SQUARE[1:], ("A", PAIR), ("A1", PAIR))
SCALAR = (*FRAME, ("B", PAIR), ("A", PAIR), ("z", R))
STEP = (*FRAME, *MAPS, ("d", D), ("B", PAIR), ("H", PAIR), ("A", PAIR), ("A1", PAIR),
        ("U", PAIR), ("z", R), ("z1", R))


def raised(B, A, L):
    return forall(vector_vars("v", "w"), eq(
        app(B, "v", app(L, "w")), app(A, "v", "w")))


def scalar(s, B, A, z):
    return exists("L", END, ["conj", raised(B, A, "L"), trace_law(s, "L", z)])


def diagonal_pair(e, f, A):
    return lam("m", J, app(A, app(f, "m"), app(e, "m")))


def pair_trace(s, e, f, A):
    return app(s, diagonal_pair(e, f, A))


def pair_step(P, d, A, A1, U):
    return forall(vector_vars("v", "w"), eq(app(A1, app(P, "v"), app(P, "w")),
        affine(app(A, "v", "w"), app(U, "v", "w"), d)))


def prove_ricci(b):
    P, d, C, N, T = "P", "d", "C", "N", "T"
    v, w, a = "v", "w", "a"
    step = variation(P, d, C, N, T)
    first = ricci_operator(C, v, w)
    last = ricci_operator(N, app(P, v), app(P, w))
    slope = ricci_operator(T, v, w)
    point = beta(last, app(P, a)).then(hyp(0, step).at(a, w, v),
        congr(lambda u, z: advance(u, d, z), beta(first, a).symm().under(lambda x: app(P, x)),
              beta(slope, a).symm()))
    move = b.add("ricci_map_step", point.generalize(*vector_vars(v, w, a)).intro(
        step).generalize(*SQUARE))

    s, e, q, Q, A, A1 = "s", "e", "q", "Q", "A", "A1"
    valid, base, good, shifted = linear(s), frame(s, e, q), change(P, Q), lift(P, Q, d)
    left, right = ricci_law(s, C, A), ricci_law(s, N, A1)
    y, p = push(e, P), pull(q, Q)
    new = b["frame_transport"].at(s, e, q, P, Q).apply(hyp(5, base), hyp(4, good))
    carried = move.at(P, d, C, N, T).apply(hyp(2, step)).at(v, w)
    total = b["trace_variation"].at(s, e, q, P, Q, d, first, last, slope).apply(
        hyp(6, valid), hyp(5, base), hyp(3, shifted), carried)
    direction = trace(s, e, q, slope)
    before = hyp(1, left).at(v, w, e, q).apply(hyp(5, base))
    after = hyp(0, right).at(app(P, v), app(P, w), y, p).apply(new)
    result = after.symm().then(total, before.under(lambda z: affine(z, direction, d)))
    b.add("ricci_variation", result.generalize(*vector_vars(v, w)).intro(
        valid, base, good, shifted, step, left, right).generalize(*RICCI))


def prove_scalar(b):
    s, e, f, q, B, A, z, L, j = "s", "e", "f", "q", "B", "A", "z", "L", "j"
    h, g, spec = frame(s, e, q), dual(B, f, q), scalar(s, B, A, z)
    data = hyp(0, spec[3])
    same = beta(diagonal(e, q, L), j).then(
        hyp(2, g).at(j, app(L, app(e, j))).first().symm(),
        data.first().at(app(f, j), app(e, j)), beta(diagonal_pair(e, f, A), j).symm())
    read = data.second().at(e, q).apply(hyp(3, h)).symm().then(ext(j, same).under(lambda t: app(s, t)))
    b.add("scalar_dual_frame", hyp(0, spec).unpack(L, read).intro(h, g, spec).generalize(*SCALAR))


def prove_rate(b):
    s, e, f, q, P, Q, d = "s", "e", "f", "q", "P", "Q", "d"
    B, H, A, A1, U, z, z1 = "B", "H", "A", "A1", "U", "z", "z1"
    j = "j"
    linearity, frame0, dual0 = linear(s), frame(s, e, q), dual(B, f, q)
    valid, iso, step = change(P, Q), preserves(B, H, P), pair_step(P, d, A, A1, U)
    base, dest = scalar(s, B, A, z), scalar(s, H, A1, z1)
    e1, f1, q1 = push(e, P), push(f, P), pull(q, Q)
    a, c, u = diagonal_pair(e, f, A), diagonal_pair(e1, f1, A1), diagonal_pair(e, f, U)
    point = beta(c, j).then(
        congr(lambda v, w: app(A1, v, w), beta(f1, j), beta(e1, j)),
        hyp(0, step).at(app(f, j), app(e, j)),
        congr(lambda x, y: affine(x, y, d), beta(a, j).symm(), beta(u, j).symm()),
        beta(advance(a, d, u), j).symm())
    total = ext(j, point).under(lambda t: app(s, t)).then(hyp(1, linearity).at(a, i(d), u))
    both = b.add("pair_trace_variation", total.intro(linearity, step).generalize(
        *FRAME[:3], (P, END), (d, D), (A, PAIR), (A1, PAIR), (U, PAIR)))

    frame1 = b["frame_transport"].at(s, e, q, P, Q).apply(hyp(6, frame0), hyp(4, valid))
    dual1 = b["dual_transport"].at(B, H, f, q, P, Q).apply(
        hyp(5, dual0), hyp(3, iso), hyp(4, valid).second().second())
    old = b["scalar_dual_frame"].at(s, e, f, q, B, A, z).apply(
        hyp(6, frame0), hyp(5, dual0), hyp(1, base))
    new = b["scalar_dual_frame"].at(s, e1, f1, q1, H, A1, z1).apply(frame1, dual1, hyp(0, dest))
    change_sum = both.at(s, e, f, P, d, A, A1, U).apply(hyp(7, linearity), hyp(2, step))
    answer = new.then(change_sum, old.symm().under(lambda x: affine(x, pair_trace(s, e, f, U), d)))
    b.add("scalar_variation", answer.intro(
        linearity, frame0, dual0, valid, iso, step, base, dest).generalize(*STEP))


def develop(b):
    moving.develop(b)
    prove_ricci(b)
    prove_scalar(b)
    prove_rate(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
