"""Turn pointwise contractions into unique Ricci and scalar fields."""
import argparse
import json

from prooflib import Book, app, assumptions, beta, exists, forall, hyp, lam, witness
from . import chart, gram, ricci
from .adjoint import trilinear
from .chart import perfect_field
from .contraction import DUAL, projections, ricci_law
from .description import description, realizes
from .extension import standard
from .holonomy import PAIRING, bilinear
from .identities import unique
from .jets import beta_args
from .koszul import GRAM, V, ext
from .levi import FRAME
from .metric import PAIR, SUM, pairing, perfect, vector_vars
from .metric_field import METRIC, represents
from .multilinear import multilinear
from .rates import scalar
from .ring import R
from .summation import fubini
from .trace import COV, frame, linear
from .trace_field import ricci_field, scalar_field
from .variation import TENSOR

RICCI = (*DUAL, ("C", TENSOR))
SCALAR = (*FRAME, ("g", GRAM), ("A", PAIR))
FIELDS = (*METRIC, ("A", PAIRING))
SECTION = (("s", SUM), ("B", PAIRING), ("A", PAIRING))


def signature():
    theory = chart.signature()
    theory["axioms"]["describe_scalar"] = description(V, R)
    return theory


def prove_ricci(b):
    s, e, q, C, x, A = "s", "e", "q", "C", "x", "A"
    u = lam(x, V, ricci.ricci(s, e, q, app(C, x)))
    h, f, tri = fubini(s), frame(s, e, q), trilinear(C)
    end = b["ricci_endomorphism"].at(app(C, x)).apply(hyp(0, tri).at(x))
    known = b["ricci_trace"].at(s, e, q, app(C, x)).apply(hyp(2, h), hyp(1, f), end)
    actual = beta(u, x).symm().transport(lambda t: ricci_law(s, app(C, x), t), known)
    found = b.add("ricci_section", actual.generalize((x, V)).intro(h, f, tri).generalize(*RICCI))
    condition = ricci_field(s, C, A)
    point = b["ricci_forced"].at(s, e, q, app(C, x), app(A, x)).apply(
        hyp(2, f), hyp(0, condition).at(x)).then(beta(u, x).symm())
    only = ext(x, point).intro(condition).generalize((A, PAIRING))
    section = found.at(s, e, q, C).apply(hyp(2, h), hyp(1, f), hyp(0, tri))
    answer = unique("K", PAIRING, A, lambda a: ricci_field(s, C, a))
    b.add("unique_ricci_field", witness(answer, u, section.both(only)).intro(h, f, tri).generalize(*RICCI))
    laws = linear(s), f, tri, condition
    l, basis, valid, given = assumptions(laws)
    bil = b["intrinsic_ricci_bilinear"].at(s, e, q, app(C, x), app(A, x)).apply(
        l, basis, valid.at(x), given.at(x))
    b.add("bilinear_ricci", bil.generalize((x, V)).intro(*laws).generalize(*RICCI, (A, PAIRING)))


def pointwise(s, B, A):
    return forall(vector_vars("x"), unique("r", R, "u", lambda t: scalar(
        s, app(B, "x"), app(A, "x"), t)))


def prove_scalar(b):
    s, e, g, A, r, u = "s", "e", "g", "A", "r", "u"
    ctx = linear(s), fubini(s), standard(s, e), perfect(s, g), multilinear(A, 2, False)
    ls, swap, std, inv, bil = assumptions(ctx)
    data = b["scalar_of_pairing"].at(s, e, projections(), g, A).apply(ls, swap, std.second(), inv, bil)
    known = hyp(0, data.goal[3])
    ls, _, std, _, bil = assumptions(ctx, 1)
    constructed = b["gram_scalar"].at(s, e, g, A, r).apply(ls, std, bil, known.first())
    B = pairing(s, g)
    other = scalar(s, B, A, u)
    reverse = b["gram_scalar_coordinates"].at(s, e, g, A, u).apply(assumptions(ctx, 2)[2], hyp(0, other))
    agree = hyp(1, data.goal[3]).second().at(u).apply(reverse)
    both = constructed.both(agree.intro(other).generalize((u, R)))
    target = unique(r, R, u, lambda t: scalar(s, B, A, t))
    result = data.unpack(r, witness(target, r, both))
    answer = b.add("unique_scalar_value", result.intro(*ctx).generalize(*SCALAR))

    B, x = "B", "x"
    laws = linear(s), fubini(s), standard(s, e), perfect_field(s, g), represents(s, g, B), bilinear(A)
    ls, swap, std, perfect_g, represented, valid = assumptions(laws)
    here = answer.at(s, e, app(g, x), app(A, x)).apply(ls, swap, std, perfect_g.at(x), valid.at(x))
    value = represented.at(x).symm().transport(
        lambda k: unique(r, R, u, lambda t: scalar(s, k, app(A, x), t)), here)
    b.add("scalar_pointwise", value.generalize((x, V)).intro(*laws).generalize(*FIELDS))


def relation(s, B, A):
    return lam("x", V, lam("u", R, scalar(s, app(B, "x"), app(A, "x"), "u")))


def prove_field(b):
    s, B, A, x, r, u, v, z, w = "s", "B", "A", "x", "r", "u", "v", "z", "w"
    available, graph = pointwise(s, B, A), relation(s, B, A)
    at_x = hyp(0, available).at(x)
    data = at_x.goal[3]
    intro = beta_args(graph, x, r).symm().transport(lambda t: t, hyp(0, data).first())
    cover = at_x.unpack(r, witness(exists(r, R, app(graph, x, r)), r, intro))
    total = b.add("scalar_total", cover.generalize((x, V)).intro(available).generalize(*SECTION))

    given = hyp(0, data).second()
    def at(y):
        return scalar(s, app(B, x), app(A, x), y)
    eqn = given.at(u).apply(hyp(2, at(u))).then(given.at(v).apply(hyp(1, at(v))).symm())
    agree = hyp(2, available).at(x).unpack(r, eqn)
    same = b.add("scalar_values_agree", agree.intro(at(u), at(v)).generalize(
        (x, V), (u, R), (v, R)).intro(available).generalize(*SECTION))

    left, right = app(graph, x, u), app(graph, x, v)
    graph_eq = same.at(s, B, A).apply(hyp(2, available)).at(x, u, v).apply(
        beta_args(graph, x, u).transport(lambda t: t, hyp(1, left)),
        beta_args(graph, x, v).transport(lambda t: t, hyp(0, right)))
    single = graph_eq.intro(left, right).generalize((x, V), (u, R), (v, R))
    both = total.at(s, B, A).apply(hyp(0, available)).both(single)
    law = b.add("scalar_functional", both.intro(available).generalize(*SECTION))
    selected = b["describe_scalar"].at(graph).apply(law.at(s, B, A).apply(hyp(0, available)))
    h, k = scalar_field(s, B, A, z), scalar_field(s, B, A, w)
    actual = beta_args(graph, x, app(z, x)).transport(lambda t: t, hyp(0, realizes(V, graph, z)).at(x))
    result = selected.unpack(z, witness(exists(z, COV, h), z, actual.generalize((x, V))))
    found = b.add("scalar_section", result.intro(available).generalize(*SECTION))
    eqn = same.at(s, B, A).apply(hyp(2, available)).at(x, app(w, x), app(z, x)).apply(
        hyp(0, k).at(x), hyp(1, h).at(x))
    pair = hyp(0, h).both(ext(x, eqn).intro(k).generalize((w, COV)))
    goal = unique(z, COV, w, lambda t: scalar_field(s, B, A, t))
    full = found.at(s, B, A).apply(hyp(0, available)).unpack(z, witness(goal, z, pair))
    section = b.add("scalar_global", full.intro(available).generalize(*SECTION))

    e, g = "e", "g"
    laws = linear(s), fubini(s), standard(s, e), perfect_field(s, g), represents(s, g, B), bilinear(A)
    given = b["scalar_pointwise"].at(s, e, g, B, A).apply(*assumptions(laws))
    b.add("unique_scalar_field", section.at(s, B, A).apply(given).intro(*laws).generalize(*FIELDS))


def develop(b):
    b.include(gram.book())
    b.include(ricci.book())
    prove_ricci(b)
    prove_scalar(b)
    prove_field(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
