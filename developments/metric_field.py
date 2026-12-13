"""The Levi-Civita field of a perfect coordinate metric preserves its pairing."""
import argparse
import json

from prooflib import Book, app, assumptions, beta, eq, exists, forall, hyp, imp, lam, witness
from . import chart, preservation
from .bianchi import torsion_field
from .chart import CHART, lc, perfect_field, signature
from .compatibility import compatible, variation
from .connection import FIELD, field_bilinear
from .extension import restrict, standard
from .holonomy import PAIRING, bilinear, parallel
from .jets import beta_args
from .koszul import J, V, slots
from .metric import matrix_product, pairing, vector_vars
from .multilinear import multilinear
from .ring import add
from .sdg import D, affine
from .summation import congr
from .trace import linear
from .transport import advance

METRIC = (*CHART, ("B", PAIRING))
DATA = (*METRIC, ("F", FIELD))


def metric(s, g):
    return lam("p", V, pairing(s, app(g, "p")))


def represents(s, g, B):
    return forall(vector_vars("x"), eq(app(B, "x"), pairing(s, app(g, "x"))))


def conditions(s, e, g, B, F):
    return linear(s), standard(s, e), perfect_field(s, g), represents(s, g, B), lc(s, e, g, F)


def prove_metric(b):
    s, e, g, B, x, v, j, k = "s", "e", "g", "B", "x", "v", "j", "k"
    defined = represents(s, g, B)
    self = beta(metric(s, g), x)
    b.add("metric_realizes", self.generalize((x, V)).generalize(CHART[0], CHART[2]))
    value = hyp(0, defined).at(x)
    gx = app(g, x)
    total, basis, field = linear(s), standard(s, e), perfect_field(s, g)
    original = b["gram_bilinear"].at(s, gx).apply(hyp(1, total))
    linearity = value.symm().transport(lambda t: multilinear(t, 2, False), original)
    b.add("metric_bilinear", linearity.generalize((x, V)).intro(total, defined).generalize(
        CHART[0], CHART[2], METRIC[3]))

    ej, ek = app(e, j), app(e, k)
    entry = value.under(lambda t: app(t, ej, ek)).then(
        b["gram_entry"].at(s, e, gx).apply(hyp(1, basis)).at(j, k))
    b.add("metric_entry", entry.generalize((x, V), *slots(j, k)).intro(
        basis, defined).generalize(*METRIC))
    direct = value.under(lambda t: app(t, ej, v)).then(
        b["gram_row"].at(s, e, gx).apply(hyp(1, basis)).at(j, v))
    first = b.add("metric_row", direct.generalize((x, V), (j, J), (v, V)).intro(
        basis, defined).generalize(*METRIC))
    swapped = b["gram_symmetric"].at(s, e, gx).apply(
        hyp(3, total), hyp(2, basis), hyp(1, field).at(x).first())
    equality = value.under(lambda t: app(t, v, ej)).then(
        swapped.at(v, ej), value.symm().under(lambda t: app(t, ej, v)))
    column = equality.then(first.at(s, e, g, B).apply(hyp(2, basis), hyp(0, defined)).at(x, j, v))
    b.add("metric_column", column.generalize((x, V), (j, J), (v, V)).intro(
        total, basis, field, defined).generalize(*METRIC))


def prove_variation(b):
    s, e, g, B, F, x, i, d, j, k = "s", "e", "g", "B", "F", "x", "i", "d", "j", "k"
    data = conditions(s, e, g, B, F)
    total, basis, field, realization, connection = assumptions(data, 1)
    germ = chart.variation(e, g, x)
    point = connection.at(x)
    jet = hyp(0, point.goal[3])
    entries = b["metric_entry"].at(s, e, g, B).apply(basis, realization)
    row = b["metric_row"].at(s, e, g, B).apply(basis, realization)
    col = b["metric_column"].at(s, e, g, B).apply(total, basis, field, realization)
    ei, ej, ek = app(e, i), app(e, j), app(e, k)
    H, flat = app(F, x), matrix_product(s, app(g, x))
    C = restrict(e, H)
    left = beta_args(C, i, j).under(lambda v: app(flat, v, k)).then(
        col.at(x, k, app(H, ei, ej)).symm())
    right = beta_args(C, i, k).under(lambda v: app(flat, v, j)).then(
        row.at(x, j, app(H, ei, ek)).symm())
    slope = jet.second().second().second().at(i, j, k).then(congr(add, left, right))
    destination = advance(x, d, ei)
    evaluated = entries.at(destination, j, k).then(
        beta_args(germ, i, d).symm().under(lambda t: app(t, j, k)), jet.first().at(i, d, j, k),
        congr(lambda a, t: affine(a, t, d), entries.at(x, j, k).symm(), slope))
    result = hyp(0, data[-1]).at(x).unpack("dg", evaluated)
    b.add("metric_coefficients", result.generalize((x, V), (i, J), (d, D), *slots(
        j, k)).intro(*data).generalize(*DATA))


def prove_preservation(b):
    s, e, g, B, F = "s", "e", "g", "B", "F"
    data = conditions(s, e, g, B, F)
    total, basis, _, defined, connection = assumptions(data)
    args = s, e, g, B, F
    pairing_law = b["metric_bilinear"].at(s, g, B).apply(total, defined)
    coeff = b["metric_coefficients"].at(*args).apply(*assumptions(data))
    field = b["field_linearity"].at(s, e, g, F).apply(connection)
    iso = b["coordinate_parallel"].at(s, e, B, F).apply(basis.second(), pairing_law, field, coeff)
    known = b.add("lc_parallel", iso.intro(*data).generalize(*DATA))
    stable = known.at(*args).apply(*assumptions(data))
    expand = b["parallel_compatible"].at(B, F).apply(pairing_law, stable)
    b.add("lc_compatible", expand.intro(*data).generalize(*DATA))



def metric_connection(B, F):
    return ["conj", field_bilinear(F), ["conj", torsion_field(F), parallel(B, F)]]


def intrinsic_connection(B):
    only = forall([("K", FIELD)], imp(metric_connection(B, "K"), eq("K", "F")))
    return exists("F", FIELD, ["conj", metric_connection(B, "F"), only])


def component_jet(e, B, F, x):
    slope = variation(app(B, x), app(F, x), app(e, "i"), app(e, "j"), app(e, "k"))
    return lam("i", J, lam("j", J, lam("k", J, slope)))


def prove_recovery(b):
    s, e, g, B, F, x, i, j, k, d = "s", "e", "g", "B", "F", "x", "i", "j", "k", "d"
    base = conditions(s, e, g, B, F)[:-1]
    jet, H = component_jet(e, B, F, x), app(F, x)
    ei, ej, ek = app(e, i), app(e, j), app(e, k)
    germ, flat, C = chart.variation(e, g, x), matrix_product(s, app(g, x)), restrict(e, H)
    step = beta_args(jet, i, j, k)
    ctx = (*base, compatible(B, F))
    total, std, perfect, realization, metricity = assumptions(ctx)
    data = (s, e, g, B)
    entries = b["metric_entry"].at(*data).apply(std, realization)
    target = advance(x, d, ei)
    expands = beta_args(germ, i, d).under(lambda t: app(t, j, k)).then(
        entries.at(target, j, k).symm(), metricity.at(x, ei, d, ej, ek),
        congr(lambda a, u: affine(a, u, d), entries.at(x, j, k), step.symm()))
    expansion = b.add("recover_variation", expands.generalize(
        (x, V), (i, J), (d, D), *slots(j, k)).intro(*ctx).generalize(*DATA))

    total, std, perfect, realization = assumptions(base)
    row = b["metric_row"].at(*data).apply(std, realization)
    col = b["metric_column"].at(*data).apply(total, std, perfect, realization)
    left = col.at(x, k, app(H, ei, ej)).then(
        beta_args(C, i, j).symm().under(lambda t: app(flat, t, k)))
    right = row.at(x, j, app(H, ei, ek)).then(
        beta_args(C, i, k).symm().under(lambda t: app(flat, t, j)))
    coordinate = step.then(congr(add, left, right))
    lowered = b.add("recover_lowered", coordinate.generalize(
        (x, V), *slots(i, j, k)).intro(*base).generalize(*DATA))

    torsion = torsion_field(F)
    symmetry = beta_args(C, i, j).then(hyp(0, torsion).at(x, ei, ej), beta_args(C, j, i).symm())
    free = b.add("restrict_torsion", symmetry.generalize((x, V), *slots(
        i, j)).intro(torsion).generalize(CHART[1], (F, FIELD)))

    premises = (*base, metric_connection(B, F))
    *given, laws = assumptions(premises)
    pair = b["metric_bilinear"].at(s, g, B).apply(given[0], given[-1])
    compatible_B = b["parallel_compatible"].at(B, F).apply(pair, laws.second().second())
    args = (*data, F)
    along = expansion.at(*args).apply(*given, compatible_B).at(x)
    lowered_law = lowered.at(*args).apply(*given).at(x)
    torsion_law = free.at(e, F).apply(laws.second().first()).at(x)
    result = along.both(laws.first().at(x).both(torsion_law.both(lowered_law)))
    point = witness(chart.point(s, e, g, x, H), jet, result)
    b.add("parallel_lc", point.generalize((x, V)).intro(*premises).generalize(*DATA))


def prove_intrinsic(b):
    s, e, g, B, F, K = "s", "e", "g", "B", "F", "K"
    args = s, e, g, B, F
    data = conditions(*args)
    _, std, _, _, hypothesis = assumptions(data)
    linearity = b["field_linearity"].at(s, e, g, F).apply(hypothesis)
    torsion = b["field_torsion"].at(s, e, g, F).apply(std, hypothesis)
    iso = b["lc_parallel"].at(*args).apply(*assumptions(data))
    properties = b.add("lc_intrinsic", linearity.both(torsion.both(iso)).intro(
        *data).generalize(*DATA))

    base = data[:-1]
    existence = b["levi_civita_field"].at(s, e, g).apply(*assumptions(base)[:3])
    canonical = hyp(0, existence.goal[3])
    result = properties.at(*args).apply(*assumptions(base, 1), canonical.first())
    other = metric_connection(B, K)
    comparable = b["parallel_lc"].at(s, e, g, B, K).apply(*assumptions(base, 2), hyp(0, other))
    same = hyp(1, existence.goal[3]).second().at(K).apply(comparable)
    only = same.intro(other).generalize((K, FIELD))
    unique = witness(intrinsic_connection(B), F, result.both(only))
    theorem = b.add("intrinsic_levi_civita", existence.unpack(F, unique).intro(
        *base).generalize(*METRIC))
    canonical = theorem.at(s, e, g, metric(s, g)).apply(
        *assumptions(base[:3]), b["metric_realizes"].at(s, g))
    b.add("metric_levi_civita", canonical.intro(*base[:3]).generalize(*CHART))


def develop(b):
    b.include(chart.book())
    b.include(preservation.book())
    prove_metric(b)
    prove_variation(b)
    prove_preservation(b)
    prove_recovery(b)
    prove_intrinsic(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
