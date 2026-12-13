"""The contracted identity as a law of fields observed on infinitesimal edges."""
import argparse
import json

from prooflib import Book, app, eq, forall, hyp, subst
from . import adjoint, contracted as ct, identities, observed, trace_field as tf
from .adjoint import transported, trilinear
from .bianchi import torsion_field
from .connection import FIELD, field_bilinear
from .contracted import FRAME, PAIR_RATE, divergence, dual, skew_derivative
from .holonomy import PAIRING, bilinear, parallel
from .identities import covariant_field
from .jets import signature
from .koszul import V
from .multilinear import multilinear
from .ring import add
from .sdg import D, affine
from .second import bianchi_law, covariant_skew
from .summation import fubini
from .trace import COV, frame, linear
from .trace_field import pair_jet, ricci_field, scalar_field
from .transport import advance
from .variation import NEXT, TENSOR, curvature_field

POINT = (*FRAME, ("B", PAIRING), ("F", FIELD), ("C", TENSOR), ("A", PAIRING),
         ("z", COV), ("x", V))
SOURCE = (*POINT, ("U", PAIR_RATE))
VALUES = tuple(v for v, _ in POINT)


def geometry(s, e, f, q, B, F, C, A, z, x):
    return (linear(s), fubini(s), frame(s, e, q), dual(app(B, x), f, q),
            bilinear(B), parallel(B, F), field_bilinear(F), torsion_field(F),
            curvature_field(F, C), ricci_field(s, C, A), scalar_field(s, B, A, z))


def balance(s, e, f, z, x, U):
    k, d = "k", "d"
    div = divergence(s, e, f, U, k)
    return forall([(k, V), (d, D)], eq(
        app(z, advance(x, d, k)), affine(app(z, x), add(div, div), d)))


def assumptions(laws, depth=0):
    return [hyp(len(laws)-j-1+depth, h) for j, h in enumerate(laws)]


def prove_tensor(bk):
    F, C, x, K = "F", "C", "x", "K"
    h, g = field_bilinear(F), curvature_field(F, C)
    result = bk["chart_curvature"].at(F, x).apply(hyp(1, h))
    term = hyp(0, subst(result.goal[3], result.goal[1], K))
    forced = term.second().at(app(C, x)).apply(hyp(1, g).at(x))
    linearity = forced.symm().transport(lambda z: multilinear(z, 3), term.first().first())
    proof = result.unpack(K, linearity).generalize((x, V))
    bk.add("trilinear_field", proof.intro(h, g).generalize((F, FIELD), (C, TENSOR)))


def prove_contraction(bk):
    s, e, f, q, B, F, C, A, z, x = VALUES
    U, T = "U", "T"
    base, fiber = app(B, x), app(T, x)
    laws = (linear(s), fubini(s), frame(s, e, q), dual(base, f, q),
            field_bilinear(F), transported(F, C, T), ricci_field(s, C, A), pair_jet(F, A, x, U),
            bianchi_law(fiber), covariant_skew(fiber), skew_derivative(base, fiber))
    l, summed, frame0, metric, good, moved, ricci, jet, cyclic, flip, skew = assumptions(laws)
    trace = bk["ricci_jet_is_trace"].at(s, e, q, F, C, T, A, x, U).apply(
        l, frame0, good, moved, ricci, jet)
    point = bk["contracted_bianchi"].at(s, e, f, q, base, fiber, U).apply(
        l, summed, frame0.first(), metric, cyclic, flip, skew, trace)
    scope = (*SOURCE, (T, NEXT))
    contraction = bk.add("contract_derivative", point.intro(*laws).generalize(*scope))

    data = (*geometry(*VALUES), pair_jet(F, A, x, U), covariant_field(F, C, T))
    l, summed, base, metric, bil, iso, field, torsion, curvature, ricci, scalar, jet, given = assumptions(data)
    tri = bk["trilinear_field"].at(F, C).apply(field, curvature)
    motion = bk["transported_derivative"].at(F, C, T).apply(tri, given)
    symmetry = bk["derivative_skew_adjoint"].at(B, F, C, T).apply(
        bil, iso, tri, curvature, given).at(x)
    both = bk["chart_second_bianchi"].at(F, C, T).apply(
        field, torsion, curvature, given).at(x)
    result = contraction.at(*VALUES, U, T).apply(
        l, summed, base, metric, field, motion, ricci, jet, both.second(), both.first(), symmetry)
    bk.add("ricci_contraction", result.intro(*data).generalize(*scope))


def prove_field(bk):
    s, e, f, q, B, F, C, A, z, x = VALUES
    U, T = "U", "T"
    laws = geometry(*VALUES)
    data = (*laws, pair_jet(F, A, x, U))
    exists = bk["covariant_exists"].at(F, C)
    assumed = assumptions(data, 1)
    l, _, base, metric, _, iso, field, _, _, _, scalar, jet = assumed
    known = bk["ricci_contraction"].at(*VALUES, U, T).apply(*assumed, hyp(0, exists.goal[3]))
    point = bk["scalar_from_divergence"].at(s, e, f, q, B, F, A, z, x, U).apply(
        l, base, metric, field, iso, jet, scalar, known)
    bk.add("contracted_field", exists.unpack(T, point).intro(*data).generalize(*SOURCE))

    inputs = (linear(s), frame(s, e, q), field_bilinear(F), curvature_field(F, C), ricci_field(s, C, A))
    l, base, field, curvature, ricci = assumptions(inputs, 1)
    tri = bk["trilinear_field"].at(F, C).apply(field, curvature)
    motion = bk["transported_derivative"].at(F, C, T).apply(tri, hyp(0, exists.goal[3]))
    unique = bk["ricci_jet_exists"].at(s, e, q, F, C, T, A, x).apply(l, base, field, motion, ricci)
    scope = (*tf.RICCI[:5], *tf.RICCI[6:])
    bk.add("unique_covariant_ricci", exists.unpack(T, unique).intro(*inputs).generalize(*scope))


def develop(b):
    for source in (observed, identities, adjoint, ct, tf):
        b.include(source.book())
    prove_tensor(b)
    prove_contraction(b)
    prove_field(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
