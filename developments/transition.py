"""Contract curvature using frames transported across an overlap.

The two sets of chart data need not solve the field equation. In particular
the theorem about the residual has content away from its zero locus.
"""
import argparse
import json

from prooflib import Book, app, assumptions, beta, eq, exists, forall, hyp, lam
from . import gram, rates, square_change
from .adjoint import preserves
from .contracted import FRAME, dual
from .contraction import projections, ricci_law, ricci_operator
from .einstein import component
from .four import system
from .jets import beta_args
from .koszul import GRAM, J, V, ext, signature, sub
from .metric import PAIR, SUM, pairing, perfect, vector_vars
from .moving import MAPS, change, pull, push
from .observed import measures
from .parallel import inverse
from .rates import diagonal_pair, scalar
from .ring import R, mul
from .square_change import compatible, tensor
from .summation import congr
from .trace import BASIS, COORDS, diagonal, frame
from .transport import GAMMA, NEARBY, RATE

BASE = (("s", SUM), ("e", BASIS), ("q", COORDS))
RICCI = (*BASE, *MAPS, ("C", RATE), ("C1", RATE), ("A", PAIR), ("A1", PAIR))
SCALAR = (*FRAME, *MAPS, ("B", PAIR), ("B1", PAIR), ("A", PAIR), ("A1", PAIR),
          ("z", R), ("z1", R))


def prove_ricci(b):
    s, e, q, P, Q, C, C1, A, A1 = (k for k, _ in RICCI)
    laws = (frame(s, e, q), change(P, Q), inverse(Q, P), tensor(C, C1, P),
            ricci_law(s, C, A), ricci_law(s, C1, A1))
    old, maps, back, curvature, left, right = assumptions(laws)
    y, p = push(e, P), pull(q, Q)
    new = b["frame_transport"].at(s, e, q, P, Q).apply(old, maps)
    v, w, j = "v", "w", "j"
    pv, pw, u = app(P, v), app(P, w), app(e, j)
    first, second = ricci_operator(C, v, w), ricci_operator(C1, pv, pw)
    first_entry = diagonal(e, q, first)
    last_entry = diagonal(y, p, second)
    before = app(C, u, w, v)
    start = app(second, app(y, j))
    middle = beta(y, j).under(lambda t: app(second, t)).then(
        beta(second, app(P, u)), curvature.at(u, w, v))
    move = middle.under(lambda t: app(Q, t)).then(back.at(before), beta(first, u).symm())
    same = beta(last_entry, j).then(beta_args(p, j, start),
        move.under(lambda t: app(q, j, t)), beta(first_entry, j).symm())
    trace = ext(j, same).under(lambda t: app(s, t))
    equal = right.at(pv, pw, y, p).apply(new).symm().then(trace, left.at(v, w, e, q).apply(old))
    b.add("ricci_change", equal.generalize(*vector_vars(v, w)).intro(*laws).generalize(*RICCI))


def prove_scalar(b):
    s, e, f, q, P, Q, B, B1, A, A1, z, z1 = (k for k, _ in SCALAR)
    laws = (frame(s, e, q), dual(B, f, q), change(P, Q), preserves(B, B1, P),
            preserves(A, A1, P), scalar(s, B, A, z), scalar(s, B1, A1, z1))
    old, pairs, maps, metric, ricci, left, right = assumptions(laws)
    y, u, p = push(e, P), push(f, P), pull(q, Q)
    new = b["frame_transport"].at(s, e, q, P, Q).apply(old, maps)
    duals = b["dual_transport"].at(B, B1, f, q, P, Q).apply(pairs, metric, maps.second().second())
    read = b["scalar_dual_frame"]
    before = read.at(s, e, f, q, B, A, z).apply(old, pairs, left)
    after = read.at(s, y, u, p, B1, A1, z1).apply(new, duals, right)
    j = "j"
    match = beta(diagonal_pair(y, u, A1), j).then(
        congr(lambda v, w: app(A1, v, w), beta(u, j), beta(y, j)),
        ricci.at(app(f, j), app(e, j)), beta(diagonal_pair(e, f, A), j).symm())
    same = after.then(ext(j, match).under(lambda t: app(s, t)), before.symm())
    b.add("scalar_change", same.intro(*laws).generalize(*SCALAR))


GEOMETRY = (("s", SUM), ("e", BASIS), ("g", GRAM), ("B", PAIR), ("G", GAMMA),
            ("K", NEARBY), ("C", RATE), ("A", PAIR), ("z", R), ("B1", PAIR),
            ("G1", GAMMA), ("K1", NEARBY), ("C1", RATE), ("A1", PAIR), ("z1", R), *MAPS)
PRESCRIBED = (("l", R), ("c", R), ("S", PAIR), ("l1", R), ("c1", R), ("S1", PAIR))
LOCAL = (*GEOMETRY, *PRESCRIBED)
NAMES = tuple(k for k, _ in LOCAL)


def criteria(s, e, g, B, G, K, C, A, z, B1, G1, K1, C1, A1, z1, P, Q):
    return (system(s, e), perfect(s, g), eq(B, pairing(s, g)),
            measures(G, K, C), ricci_law(s, C, A), scalar(s, B, A, z),
            measures(G1, K1, C1), ricci_law(s, C1, A1), scalar(s, B1, A1, z1),
            change(P, Q), inverse(Q, P), preserves(B, B1, P), compatible(G, K, G1, K1, P))


def inputs(*args):
    *geo, l, c, S, l1, c1, S1 = args
    return (*criteria(*geo), eq(l1, l), eq(c1, c), preserves(S, S1, geo[-2]))


def sides(B, A, z, l, c, S, v, w):
    return component(app(A, v, w), app(B, v, w), z, l), mul(c, app(S, v, w))


def residual(B, A, z, l, c, S):
    return lam("v", V, lam("w", V, sub(*sides(B, A, z, l, c, S, "v", "w"))))


def prove_geometry(b):
    s, e, g, B, G, K, C, A, z, B1, G1, K1, C1, A1, z1, P, Q = NAMES[:len(GEOMETRY)]
    scope = NAMES[:len(GEOMETRY)]
    laws = criteria(*scope)
    q = projections()
    std, good, defined, old, ric, _, new, ric1, _, maps, back, _, valid = assumptions(laws)
    curve = b["curvature_change"].at(G, K, C, G1, K1, C1, P).apply(old, new, valid)
    ricci = b["ricci_change"].at(s, e, q, P, Q, C, C1, A, A1).apply(
        std.second().second().second(), maps, back, curve, ric, ric1)
    carried = b.add("point_ricci", ricci.intro(*laws).generalize(*GEOMETRY))

    some = b["gram_dual"].at(s, e, g).apply(std.first(), std.second().second(), good)
    f = "f"
    obtain = defined.symm().transport(lambda t: exists(f, BASIS, dual(t, f, q)), some)
    hyps = assumptions(laws, 1)
    std, _, _, _, _, sc, _, _, sc1, maps, _, metric, _ = hyps
    compare = b["scalar_change"].at(s, e, f, q, P, Q, B, B1, A, A1, z, z1).apply(
        std.second().second().second(), hyp(0, obtain.goal[3]), maps, metric,
        carried.at(*scope).apply(*hyps), sc, sc1)
    b.add("point_scalar", obtain.unpack(f, compare).intro(*laws).generalize(*GEOMETRY))


def prove_equation(b):
    scope = NAMES[:len(GEOMETRY)]
    s, e, g, B, G, K, C, A, z, B1, G1, K1, C1, A1, z1, P, Q = scope
    l, c, S, l1, c1, S1 = NAMES[len(GEOMETRY):]
    v, w = "v", "w"
    laws = inputs(*NAMES)
    *hyps, same_l, same_c, source = assumptions(laws)
    metric = hyps[11]
    ricci = b["point_ricci"].at(*scope).apply(*hyps)
    sc = b["point_scalar"].at(*scope).apply(*hyps)
    lhs = congr(component, ricci.at(v, w), metric.at(v, w), sc, same_l)
    rhs = congr(mul, same_c, source.at(v, w))
    read = b.add("equation_change", lhs.both(rhs).generalize(*vector_vars(v, w)).intro(
        *laws).generalize(*LOCAL))

    before = residual(B, A, z, l, c, S)
    after = residual(B1, A1, z1, l1, c1, S1)
    sides_eq = read.at(*NAMES).apply(*assumptions(laws)).at(v, w)
    same = beta_args(after, app(P, v), app(P, w)).then(
        congr(sub, sides_eq.first(), sides_eq.second()), beta_args(before, v, w).symm())
    b.add("residual_change", same.generalize(*vector_vars(v, w)).intro(*laws).generalize(*LOCAL))


def book():
    b = Book(signature()["axioms"])
    b.include(rates.book())
    b.include(gram.book())
    b.include(square_change.book())
    prove_ricci(b)
    prove_scalar(b)
    prove_geometry(b)
    prove_equation(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
