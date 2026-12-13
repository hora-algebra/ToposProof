"""Construct a unique Levi-Civita field for a perfect internal metric on a chart."""
import argparse
import json

from prooflib import Book, app, arr, eq, exists, forall, hyp, imp, lam, witness
from . import differential, jets, levi
from .connection import FIELD
from .description import description, realizes
from .extension import standard
from .jets import beta_args
from .koszul import GRAM, J, V, ext, slots
from .levi import FRAME, measured, measured_unique
from .metric import perfect
from .ring import O
from .sdg import D, i
from .trace import BASIS, linear
from .transport import GAMMA, advance

METRIC = arr(V, GRAM)
CHART = (*FRAME, ("g", METRIC))


def signature():
    t = jets.signature()
    t["axioms"]["describe_connection"] = description(V, GAMMA)
    return t


def perfect_field(s, g):
    return forall([("x", V)], perfect(s, app(g, "x")))


def variation(e, g, x):
    return lam("m", J, lam("d", D, app(g, advance(x, "d", app(e, "m")))))


def point(s, e, g, x, G):
    return measured(s, e, app(g, x), variation(e, g, x), G)


def pointwise(s, e, g):
    return forall([("x", V)], measured_unique(s, e, app(g, "x"), variation(e, g, "x")))


def lc(s, e, g, F):
    return forall([("x", V)], point(s, e, g, "x", app(F, "x")))


def unique_field(s, e, g):
    return exists("F", FIELD, ["conj", lc(s, e, g, "F"), forall(
        [("K", FIELD)], imp(lc(s, e, g, "K"), eq("K", "F")))])


def relation(s, e, g):
    return lam("x", V, lam("G", GAMMA, point(s, e, g, "x", "G")))


def prove_germ(b):
    s, e, g, x, o = "s", "e", "g", "x", "o"
    a, d, j, k = "a", "d", "j", "k"
    field = perfect_field(s, g)
    germ = variation(e, g, x)
    origin = eq(i(o), O)
    at_zero = b["advance_zero"].at(o, x, app(e, a)).apply(hyp(0, origin))
    base = beta_args(germ, a, o).then(at_zero.under(lambda u: app(g, u)))
    through = b.add("metric_through", base.under(lambda u: app(u, j, k)).generalize(
        *slots(a, j, k)).intro(origin).generalize((o, D), ("e", BASIS), (g, METRIC), (x, V)))
    symmetric = hyp(0, field).at(advance(x, d, app(e, a))).first().at(j, k)
    step = beta_args(germ, a, d)
    sym = step.under(lambda u: app(u, j, k)).then(
        symmetric, step.symm().under(lambda u: app(u, k, j)))
    sym = b.add("metric_symmetry", sym.generalize(
        (a, J), (d, D), *slots(j, k)).intro(field).generalize(*CHART, (x, V)))
    total, dual = linear(s), standard(s, e)
    result = b["lc_from_paths"].at(o, s, e, app(g, x), germ).apply(
        hyp(3, total), hyp(2, dual), hyp(0, origin),
        through.at(o, e, g, x).apply(hyp(0, origin)), hyp(1, field).at(x),
        sym.at(s, e, g, x).apply(hyp(1, field)))
    zero = b["covers"].at(O).apply(b["mul_zero"].at(O))
    b.add("lc_pointwise", zero.unpack(o, result).generalize((x, V)).intro(
        total, dual, field).generalize(*CHART))


def prove_field(b):
    s, e, g, G, H, x = "s", "e", "g", "G", "H", "x"
    F, K, A = "F", "K", "A"
    available, R = pointwise(s, e, g), relation(s, e, g)
    here = hyp(0, available).at(x)
    law = here.goal[3]
    # Eliminate the locally unique witness before invoking description.
    seen = beta_args(R, x, G).symm().transport(lambda t: t, hyp(0, law).first())
    total = here.unpack(G, witness(exists(G, GAMMA, app(R, x, G)), G, seen))
    some = b.add("lc_total", total.generalize((x, V)).intro(available).generalize(*CHART))
    witness_law = measured_unique(s, e, app(g, x), variation(e, g, x))
    canonical = hyp(0, witness_law[3]).second()
    a, z = point(s, e, g, x, H), point(s, e, g, x, A)
    compare = canonical.at(H).apply(hyp(2, a)).then(canonical.at(A).apply(hyp(1, z)).symm())
    only = hyp(2, available).at(x).unpack(G, compare)
    only = b.add("lc_agree", only.intro(a, z).generalize(
        (x, V), (H, GAMMA), (A, GAMMA)).intro(available).generalize(*CHART))

    left, right = app(R, x, G), app(R, x, H)
    from_graph = lambda u, n: beta_args(R, x, u).transport(lambda t: t, hyp(n, app(R, x, u)))
    same = only.at(s, e, g).apply(hyp(2, available)).at(x, G, H).apply(
        from_graph(G, 1), from_graph(H, 0))
    single = same.intro(left, right).generalize((x, V), (G, GAMMA), (H, GAMMA))
    data = some.at(s, e, g).apply(hyp(0, available)).both(single)
    functional = b.add("lc_functional", data.intro(available).generalize(*CHART))
    selected = b["describe_connection"].at(R).apply(functional.at(s, e, g).apply(hyp(0, available)))
    law = beta_args(R, x, app(F, x)).transport(
        lambda t: t, hyp(0, realizes(V, R, F)).at(x))
    found = selected.unpack(F, witness(exists(F, FIELD, lc(s, e, g, F)), F, law.generalize((x, V))))
    existence = b.add("lc_section", found.intro(available).generalize(*CHART))

    known, other = lc(s, e, g, F), lc(s, e, g, K)
    unique = only.at(s, e, g).apply(hyp(2, available)).at(x, app(K, x), app(F, x)).apply(
        hyp(0, other).at(x), hyp(1, known).at(x))
    proof = hyp(0, known).both(ext(x, unique).intro(other).generalize((K, FIELD)))
    some = existence.at(s, e, g).apply(hyp(0, available))
    answer = some.unpack(F, witness(unique_field(s, e, g), F, proof))
    result = b.add("lc_section_unique", answer.intro(available).generalize(*CHART))
    total, dual, field = linear(s), standard(s, e), perfect_field(s, g)
    ready = b["lc_pointwise"].at(s, e, g).apply(hyp(2, total), hyp(1, dual), hyp(0, field))
    b.add("levi_civita_field", result.at(s, e, g).apply(ready).intro(
        total, dual, field).generalize(*CHART))


def prove_properties(b):
    s, e, g, x, F = "s", "e", "g", "x", "F"
    condition = lc(s, e, g, F)
    pointwise = hyp(0, condition).at(x)
    valid = hyp(0, pointwise.goal[3]).second().first()
    result = pointwise.unpack("dg", valid)
    b.add("field_linearity", result.generalize((x, V)).intro(condition).generalize(
        *CHART, (F, FIELD)))
    dual = standard(s, e)
    torsion = b["lc_torsion_free"].at(s, e, app(g, x), variation(e, g, x), app(F, x)).apply(
        hyp(1, dual), pointwise)
    b.add("field_torsion", torsion.generalize((x, V)).intro(dual, condition).generalize(
        *CHART, (F, FIELD)))


def develop(b):
    levi.develop(b)
    differential.prove_chart(b)
    prove_germ(b)
    prove_field(b)
    prove_properties(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
