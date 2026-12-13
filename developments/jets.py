"""Derive the metric jet from symmetric infinitesimal variations."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, exists, forall, hyp, imp, lam, witness
from .description import description, realizes
from .koszul import GRAM, J, JET, VARIATION, ext, slots, symmetric_variation, unique_connection, variation
from .metric import SUM, matrix_product, perfect, prove_frame, prove_metric, prove_separation
from . import koszul
from .ring import O, R, add, mul
from .sdg import D, LINE, affine, expands, i

SLOPE = arr(LINE, R)


def signature():
    spec = koszul.signature()
    spec["axioms"]["describe"] = description(LINE, R)
    return spec


def beta_args(term, *args):
    proof = beta(term, args[0])
    for arg in args[1:]:
        proof = proof.under(lambda t: app(t, arg)).then(beta(proof.goal[2], arg))
    return proof


def slope_graph():
    return lam("f", LINE, lam("u", R, exists("a", R, expands("f", "a", "u"))))


def has_slopes(s):
    return forall([("f", LINE)], exists("a", R, expands("f", "a", app(s, "f"))))


def prove_slopes(b):
    graph = slope_graph()
    f, u, v, a, c, d, s = "f", "u", "v", "a", "c", "d", "s"
    left, right = app(graph, f, u), app(graph, f, v)
    # The KL pair determines a functional slope relation without selecting a point of D.
    mono = b["slope_unique"].at(a, u, c, v)
    same = hyp(1, expands(f, a, u)).at(d).symm().then(
        hyp(0, expands(f, c, v)).at(d)).generalize((d, D))
    hu = beta_args(graph, f, u).transport(lambda p: p, hyp(1, left))
    hv = beta_args(graph, f, v).transport(lambda p: p, hyp(1, right))
    unique = hu.unpack(a, hv.unpack(c, mono.apply(same))).intro(left, right).generalize(
        (f, LINE), (u, R), (v, R))
    law = b["KL"].first().at(f)
    inner = exists(u, R, expands(f, a, u))
    some = witness(exists(a, R, expands(f, a, u)), a, hyp(0, expands(f, a, u)))
    rel = beta_args(graph, f, u).symm().transport(lambda p: p, some)
    total = law.unpack(a, hyp(0, inner).unpack(
        u, witness(exists(u, R, left), u, rel))).generalize((f, LINE))
    functional = b.add("slope_functional", total.both(unique))
    selected = b["describe"].at(graph).apply(functional)
    slopes = beta_args(graph, f, app(s, f)).transport(
        lambda p: p, hyp(0, realizes(LINE, graph, s)).at(f))
    b.add("slope_map", selected.unpack(s, witness(exists(s, SLOPE, has_slopes(s)), s,
                                                slopes.generalize((f, LINE)))))

    o = "o"
    base = eq(i(o), O)
    value = app(s, f)
    expansion = hyp(0, expands(f, a, value))
    constant = expansion.at(o).then(
        hyp(1, base).under(lambda t: add(a, mul(t, value))),
        b["zero_mul"].at(value).under(lambda t: add(a, t)),
        b["add_zero_right"].at(a))
    point = expansion.at(d).then(constant.symm().under(lambda t: affine(t, value, d)))
    fixed = hyp(1, has_slopes(s)).at(f).unpack(a, point.generalize((d, D)))
    b.add("slope_at_origin", fixed.intro(has_slopes(s), base).generalize(
        (s, SLOPE), (o, D), (f, LINE)))


def through(g, family, o):
    return forall(slots("a", "j", "k"), eq(
        app(family, "a", o, "j", "k"), app(g, "j", "k")))


def path(family, a, j, k):
    return lam("e", D, app(family, a, "e", j, k))


def jet(s, family):
    return lam("a", J, lam("j", J, lam("k", J,
               app(s, path(family, "a", "j", "k")))))


def jet_law(g, dg, family):
    unique = forall([("other", JET)], imp(variation(g, "other", family), eq("other", dg)))
    return ["conj", variation(g, dg, family), unique]


def prove_jet(b):
    a, j, k, d, o = "a", "j", "k", "d", "o"
    g, family, s, dg, other = "g", "family", "s", "dg", "other"
    at_zero, base = through(g, family, o), eq(i(o), O)
    curve = path(family, a, j, k)
    value = app(s, curve)
    affine_law = b["slope_at_origin"].at(s, o, curve).apply(
        hyp(2, has_slopes(s)), hyp(1, base)).at(d)
    constant = beta(curve, o).then(hyp(0, at_zero).at(a, j, k))
    formula = beta(curve, d).symm().then(affine_law,
        constant.under(lambda t: affine(t, value, d)),
        beta_args(jet(s, family), a, j, k).symm().under(lambda t: affine(app(g, j, k), t, d)))
    construct = b.add("read_jet", formula.generalize(
        (a, J), (d, D), (j, J), (k, J)).intro(has_slopes(s), base, at_zero).generalize(
            (s, SLOPE), (o, D), (g, GRAM), (family, VARIATION)))

    first = variation(g, dg, family)
    second = variation(g, other, family)
    same = hyp(0, second).at(a, d, j, k).symm().then(
        hyp(1, first).at(a, d, j, k)).generalize((d, D))
    pointwise = b["slope_unique"].at(
        app(g, j, k), app(other, a, j, k), app(g, j, k), app(dg, a, j, k)).apply(same)
    conclude = ext(a, ext(j, ext(k, pointwise))).intro(second).generalize((other, JET))
    unique = b.add("unique_jet", hyp(0, first).both(conclude).intro(first).generalize(
        (g, GRAM), (dg, JET), (family, VARIATION)))

    expansion = construct.at(s, o, g, family).apply(
        hyp(0, has_slopes(s)), hyp(2, base), hyp(1, at_zero))
    found = unique.at(g, jet(s, family), family).apply(expansion)
    result = witness(exists(dg, JET, jet_law(g, dg, family)), jet(s, family), found)
    b.add("metric_jet", b["slope_map"].unpack(s, result).intro(base, at_zero).generalize(
        (o, D), (g, GRAM), (family, VARIATION)))


def prove_lc(b):
    total, g, family, o, dg = "total", "g", "family", "o", "dg"
    base, at_zero = eq(i(o), O), through(g, family, o)
    good, sym = perfect(total, g), symmetric_variation(family)
    some = b["metric_jet"].at(o, g, family).apply(hyp(3, base), hyp(2, at_zero))
    known = hyp(0, jet_law(g, dg, family))
    lc = b["perfect_levi_civita"].at(total, g, dg, family).apply(
        hyp(2, good), hyp(1, sym), known.first())
    answer = exists(dg, JET, ["conj", jet_law(g, dg, family),
                              unique_connection(matrix_product(total, g), dg)])
    result = some.unpack(dg, witness(answer, dg, known.both(lc)))
    b.add("levi_civita_from_paths", result.intro(base, at_zero, good, sym).generalize(
        (o, D), (total, SUM), (g, GRAM), (family, VARIATION)))


def book():
    b = Book(signature()["axioms"])
    koszul.develop(b)
    prove_frame(b)
    prove_separation(b)
    prove_metric(b)
    prove_slopes(b)
    prove_jet(b)
    prove_lc(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
