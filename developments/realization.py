"""Existence of the whole chain of chart fields for each perfect metric."""
import argparse
import json

from prooflib import Book, assumptions, exists, hyp, subst, witness
from . import balance, identities, metric_field as mf, observed, sections
from .chart import CHART, perfect_field
from .connection import FIELD
from .contraction import projections
from .four import system
from .holonomy import PAIRING
from .metric_field import metric, metric_connection, represents
from .sections import signature
from .trace import COV
from .trace_field import ricci_field, scalar_field
from .variation import TENSOR, curvature_field

STAGES = (("B", PAIRING), ("F", FIELD), ("C", TENSOR), ("A", PAIRING), ("z", COV))
SCOPE = (*CHART, *STAGES)
VALUES = tuple(k for k, _ in SCOPE)


def geometry(s, e, g, B, F, C, A, z):
    return (system(s, e), perfect_field(s, g), represents(s, g, B),
        metric_connection(B, F), curvature_field(F, C), ricci_field(s, C, A),
        scalar_field(s, B, A, z))


def realization(s, e, g, start=0):
    laws = geometry(s, e, g, *(k for k, _ in STAGES))[2:]
    body = None
    for (k, ty), law in reversed(list(zip(STAGES[start:], laws[start:], strict=True))):
        body = exists(k, ty, law if body is None else ["conj", law, body])
    return body


def prove_inputs(b):
    s, e, g, B, F, C, A, _ = VALUES
    q = projections()
    laws = geometry(*VALUES)
    h = laws[:6]
    std, perfect, pair, field, curv, trace = assumptions(h)
    tri = b["trilinear_field"].at(F, C).apply(field.first(), curv)
    sys = std.second().second()
    bil = b["bilinear_ricci"].at(s, e, q, C, A).apply(std.first(), sys.second(), tri, trace)
    unique = b["unique_scalar_field"].at(s, e, g, B, A).apply(
        std.first(), std.second().first(), sys, perfect, pair, bil)
    b.add("metric_scalar_unique", unique.intro(*h).generalize(*SCOPE[:-1]))

    std, _, _, field, curv = assumptions(laws[:5])
    tri = b["trilinear_field"].at(F, C).apply(field.first(), curv)
    answer = b["unique_ricci_field"].at(s, e, q, C).apply(
        std.second().first(), std.second().second().second(), tri)
    b.add("metric_ricci_unique", answer.intro(*laws[:5]).generalize(*SCOPE[:-2]))

    connection = b["unique_curvature_field"].at(F).apply(hyp(0, laws[3]).first())
    b.add("metric_curvature_unique", connection.intro(laws[3]).generalize(*STAGES[0:2]))

    std, perfect, represents_B = assumptions(laws[:3])
    lc = b["intrinsic_levi_civita"].at(s, e, g, B).apply(std.first(),
        std.second().second(), perfect, represents_B)
    b.add("metric_connection_unique", lc.intro(*laws[:3]).generalize(*SCOPE[:4]))


def prove_fields(b):
    s, e, g, B, F, C, A, z = VALUES
    laws = geometry(*VALUES)
    scalar = b["metric_scalar_unique"].at(*VALUES[:-1]).apply(*assumptions(laws[:6]))
    ricci = b["metric_ricci_unique"].at(*VALUES[:-2]).apply(*assumptions(laws[:5]))
    curvature = b["metric_curvature_unique"].at(B, F).apply(hyp(0, laws[3]))
    field = b["metric_connection_unique"].at(s, e, g, B).apply(*assumptions(laws[:3]))

    tail = None
    # Each witness is used only inside the scope of existential elimination.
    for k, some, name in ((4, scalar, "has_scalar"), (3, ricci, "has_contractions"),
                           (2, curvature, "has_curvature"), (1, field, "has_connection")):
        v = STAGES[k][0]
        current = hyp(0, subst(some.goal[3], some.goal[1], v)).first()
        if tail is not None:
            current = current.both(tail.at(*VALUES[:4+k]).apply(*assumptions(laws[:2+k], 1), current))
        answer = some.unpack(v, witness(realization(s, e, g, k), v, current))
        tail = b.add(name, answer.intro(*laws[:2+k]).generalize(*SCOPE[:3+k]))

    canonical = metric(s, g)
    defined = b["metric_realizes"].at(s, g)
    remaining = tail.at(s, e, g, canonical).apply(*assumptions(laws[:2]), defined)
    whole = witness(realization(s, e, g), canonical, defined.both(remaining))
    b.add("fields_from_metric", whole.intro(*laws[:2]).generalize(*CHART))


def develop(b):
    for author in (mf, sections, observed, identities):
        b.include(author.book())
    balance.prove_tensor(b)
    prove_inputs(b)
    prove_fields(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
