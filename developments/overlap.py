"""Change of coordinates on the actual two chart presentations.

Only the geometric clauses are assumed on the two sides. A point on the
overlap carries an invertible linear tangent map, metric and matter matching,
and matching of the two transport paths ending at each infinitesimal corner.
"""
import argparse
import json

from prooflib import Book, app, assumptions
from . import families as f, transition as t
from .connection import along
from .fans import conjunction
from .koszul import V
from .multilinear import part

PAIR = (("data", f.DATA), ("state", f.STATE), ("aux", f.AUX), ("x", V))
OTHER = tuple((k + "1", ty) for k, ty in PAIR)
CONTEXT = (*f.CHART[:2], *PAIR, *OTHER, *t.MAPS)
NAMES = tuple(k for k, _ in CONTEXT)


def at(data, state, aux, x):
    g, _ = f.unpack(state, 2)
    l, c, S = f.unpack(data, 3)
    B, F, C, A, z = f.unpack(aux, 5)
    return (app(g, x), app(B, x), app(F, x), along(F, x), app(C, x), app(A, x),
            app(z, x), app(l, x), app(c, x), app(S, x))


def terms(s, e, data, state, aux, x, data1, state1, aux1, x1, P, Q):
    left = at(data, state, aux, x)
    right = at(data1, state1, aux1, x1)
    return (s, e, *left[:7], *right[1:7], P, Q, *left[7:], *right[7:])


def charts(s, e, data, state, aux, x, data1, state1, aux1, x1, P, Q):
    return tuple(conjunction(f.chart_laws(s, e, ["fst", g], a))
                 for g, a in [(state, aux), (state1, aux1)])


def matching(*args):
    return t.inputs(*terms(*args))[9:]


def signature():
    return t.signature()


def book():
    b = Book(signature()["axioms"])
    b.include(t.book())
    params = terms(*NAMES)
    laws = (*charts(*NAMES), *matching(*NAMES))
    lhs, rhs, *compat = assumptions(laws)
    def traces(chart, x):
        return [part(chart, j).at(x) for j in (4, 5, 6)]
    h = [part(lhs, 0), part(lhs, 1).at("x"), part(lhs, 2).at("x"),
         *traces(lhs, "x"), *traces(rhs, "x1")]
    proof = b["residual_change"].at(*params).apply(*h, *compat)
    b.add("overlap_residual", proof.intro(*laws).generalize(*CONTEXT))
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
