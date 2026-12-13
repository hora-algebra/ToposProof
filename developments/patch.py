"""Geometry at a point of an open patch, with two supplied arrays of slopes."""
import argparse
import json

from prooflib import Book, app, arr, assumptions, beta, eq, forall, hyp, lam
from . import contraction, extension, four, gram, koszul, levi, observed, ricci, tensorial
from .extension import SCALARS, dot
from .jets import beta_args, signature
from .koszul import CONNECTION, GRAM, J, JET, V, ext
from .metric import PAIR, SUM, matrix_product, symmetric, vector_vars
from .multilinear import multilinear, part
from .ring import R, add, mul
from .sdg import D, i
from .summation import congr
from .trace import BASIS, combination, linear
from .transport import GAMMA, NEARBY, RATE, advance, first_order

TABLE = arr(J, CONNECTION)


def column(family, b, r, j):
    return lam("dir", J, app(family, "dir", b, r, j))


def combine(s, family):
    values = dot(s, "a", column(family, "b", "r", "out"))
    return lam("a", V, lam("b", V, lam("r", V, lam("out", J, values))))


def rows(s, table):
    return lam("p", J, extension.extension(s, app(table, "p")))


def rates(s, table):
    """Contract a family of bilinear maps against a direction."""
    return combine(s, rows(s, table))


def nearby(G, P):
    values = advance(app(G, "b", "r"), "d", app(P, "a", "b", "r"))
    return lam("a", V, lam("d", D, lam("b", V, lam("r", V, values))))


def prove_rates(b):
    s, table, a, r, n, j = "s", "dC", "a", "r", "axis", "j"
    x, k, y = "x", "k", "y"
    F = "family"
    P = combine(s, F)
    laws = linear(s), forall([(n, J)], multilinear(app(F, n), 2))
    law, maps = assumptions(laws)
    z = combination(x, k, y)
    parts = []
    scope = ((s, SUM), (F, arr(J, GAMMA)))
    for slot in range(3):
        def args(t):
            return (a, r)[:slot] + (t,) + (a, r)[slot:]

        def evaluate(t):
            return beta_args(P, *args(t), j)

        def col(t):
            return column(F, *args(t)[1:], j)

        def at(t):
            return app(P, *args(t))

        if slot == 0:
            middle = b["dot_left"].at(s).apply(law).at(col(x), x, k, y)
        else:
            known = maps.at(n)
            pos = slot-1
            step = part(known, pos).at(r, x, k, y).under(lambda t: app(t, j))
            point = beta(col(z), n).then(step, beta(step.goal[2][1], j),
                congr(lambda u, v: add(u, mul(k, v)), beta(col(x), n).symm(),
                      beta(col(y), n).symm()),
                beta(combination(col(x), k, col(y)), n).symm())
            middle = ext(n, point).under(lambda v: dot(s, a, v)).then(
                b["dot_right"].at(s).apply(law).at(a, col(x), k, col(y)))
        value = evaluate(z).then(middle,
            congr(lambda u, v: add(u, mul(k, v)), evaluate(x).symm(), evaluate(y).symm()),
            beta(combination(at(x), k, at(y)), j).symm())
        proof = ext(j, value).generalize(*vector_vars(a, r), *SCALARS)
        item = b.add(f"rates_slot_{slot}", proof.intro(*laws).generalize(*scope))
        parts.append(item.at(s, F).apply(law, maps))
    tensor = parts[0].both(parts[1].both(parts[2]))
    combine_law = b.add("combine_trilinear", tensor.intro(*laws).generalize(*scope))

    total = hyp(0, linear(s))
    family = rows(s, table)
    one = b["extension_bilinear"].at(s, app(table, n)).apply(total)
    bil = beta(family, n).symm().transport(lambda g: multilinear(g, 2), one)
    result = combine_law.at(s, family).apply(total, bil.generalize((n, J)))
    b.add("rates_trilinear", result.intro(linear(s)).generalize((s, SUM), (table, TABLE)))


def prove_nearby(b):
    G, P, N, a, d, u, j = "G", "P", "N", "a", "d", "u", "j"
    x, k, y = "x", "k", "y"
    arrs = ((G, GAMMA), (P, RATE))
    read = beta_args(nearby(G, P), a, d, "b", "r", j).generalize(
        (a, V), (d, D), *vector_vars("b", "r"), (j, J))
    b.add("nearby_expands", read.generalize(*arrs))

    conditions = multilinear(G, 2), multilinear(P, 3), first_order(G, P, N)
    base, tensor, expansion = assumptions(conditions)
    slots = []
    for pos in range(2):
        def args(t):
            return (t, u) if pos == 0 else (u, t)

        def data(t):
            return app(G, *args(t), j), app(P, a, *args(t), j)

        def step(t):
            return expansion.at(a, d, *args(t), j)

        def component(f):
            return f.under(lambda v: app(v, j)).then(beta(f.goal[2], j))

        z = combination(x, k, y)
        before = component(part(base, pos).at(u, x, k, y))
        after = component(part(tensor, pos+1).at(a, u, x, k, y))
        merge = b["affine_combination"].at(*data(x), k, *data(y), d)
        rhs = combination(app(N, a, d, *args(x)), k, app(N, a, d, *args(y)))
        value = step(z).then(congr(lambda v, w: add(v, mul(i(d), w)), before, after),
            merge.symm(), congr(lambda v, w: add(v, mul(k, w)), step(x).symm(), step(y).symm()),
            beta(rhs, j).symm())
        slots.append(ext(j, value).generalize((u, V), *SCALARS))
    along = slots[0].both(slots[1]).generalize((a, V), (d, D))
    law = b.add("along_from_expansion", along.intro(*conditions).generalize(*arrs, (N, NEARBY)))

    L = nearby(G, P)
    first = b["nearby_expands"].at(G, P)
    edge = law.at(G, P, L).apply(*assumptions(conditions[:2]), first)
    b.add("edge_laws", first.both(edge).intro(*conditions[:2]).generalize(*arrs))


def conjoin(*facts):
    a = facts[-1]
    for f in reversed(facts[:-1]):
        a = f.both(a)
    return a


def prove_symbols(b):
    s, e, g, h, dg, M = "s", "e", "g", "h", "dg", "M"
    flat, sharp = matrix_product(s, g), matrix_product(s, h)
    candidate = koszul.christoffel(sharp, dg)
    inv = ["conj", symmetric(h), koszul.mutual(flat, sharp)]
    laws = four.system(s, e), symmetric(g), inv, koszul.symmetric_jet(dg), eq(candidate, M)
    sys, sym, good, variation, link = assumptions(laws)
    gram_symm = b["gram_symmetric"].at(s, e, g).apply(
        sys.first(), sys.second().second(), sym)
    gram_bil = b["gram_bilinear"].at(s, g).apply(sys.first())
    chosen = b["christoffel_law"].at(flat, sharp, dg).apply(good.second(), variation)
    lc = link.transport(lambda m: koszul.levi_civita(flat, dg, m), chosen)
    _, _, other, _, match = assumptions(laws, 1)
    spec = koszul.levi_civita(flat, dg, "Y")
    forced = b["christoffel_unique"].at(flat, sharp, dg, "Y").apply(
        other.second(), hyp(0, spec)).then(match).intro(spec).generalize(("Y", CONNECTION))
    result = conjoin(gram_bil, gram_symm, lc, forced)
    b.add("patch_symbols", result.intro(*laws).generalize(
        (s, SUM), (e, BASIS), (g, GRAM), (h, GRAM), (dg, JET), (M, CONNECTION)))


def prove_extension(b):
    s, e, M, G, table, P = "s", "e", "M", "G", "dC", "P"
    equations = (four.system(s, e), eq(extension.extension(s, M), G), eq(rates(s, table), P))
    sys, edge, slope = assumptions(equations)
    extended = b["extension_law"].at(s, e, M).apply(sys.first(), sys.second().second())
    placed = edge.transport(lambda u: extension.represents(e, M, u), extended)
    tri = slope.transport(lambda t: multilinear(t, 3),
        b["rates_trilinear"].at(s, table).apply(sys.first()))
    b.add("patch_extension", placed.both(tri).intro(*equations).generalize(
        (s, SUM), (e, BASIS), (M, CONNECTION), (G, GAMMA), (table, TABLE), (P, RATE)))


def prove_square(b):
    G, P, N, C = "G", "P", "N", "C"
    laws = (multilinear(G, 2), multilinear(P, 3), eq(nearby(G, P), N),
            eq(tensorial.computed(G, P), C))
    bil, tri, along, link = assumptions(laws)
    expansions = b["edge_laws"].at(G, P).apply(bil, tri)
    first = along.transport(lambda m: first_order(G, P, m), expansions.first())
    curves = along.transport(observed.bilinear_along, expansions.second())
    tensor = link.transport(lambda t: multilinear(t, 3),
        b["computed_tensor"].at(G, P).apply(bil, tri))
    formula = link.transport(lambda t: tensorial.formula(G, P, t),
        b["curvature_formula"].at(G, P))
    measured = b["formula_measures"].at(G, P, N, C).apply(first, curves, formula)
    answer = b.add("patch_square", conjoin(first, curves, tensor, measured).intro(
        *laws).generalize((G, GAMMA), (P, RATE), (N, NEARBY), (C, RATE)))
    full = answer.at(G, P, N, C).apply(*assumptions(laws))
    unique = b["tensor_forced"].at(G, N, C).apply(full.second().second().second())
    b.add("patch_curvature", full.both(unique).intro(*laws).generalize(
        (G, GAMMA), (P, RATE), (N, NEARBY), (C, RATE)))


def prove_ricci(b):
    s, e, C, T, Y = "s", "e", "C", "T", "Y"
    q = contraction.projections()
    found = contraction.ricci(s, e, q, C)
    laws = four.system(s, e), multilinear(C, 3), eq(found, T)
    sys, tri, link = assumptions(laws)
    frame = sys.second().second().second()
    linearity = b["ricci_endomorphism"].at(C).apply(tri)
    traced = b["ricci_trace"].at(s, e, q, C).apply(sys.second().first(), frame, linearity)
    valid = b["ricci_bilinear"].at(s, e, q, C).apply(sys.first(), frame, tri)
    forms = link.transport(lambda v: multilinear(v, 2, False), valid)
    measured = link.transport(lambda v: contraction.ricci_law(s, C, v), traced)
    old, _, match = assumptions(laws, 1)
    spec = contraction.ricci_law(s, C, Y)
    forced = b["ricci_forced"].at(s, e, q, C, Y).apply(
        old.second().second().second(), hyp(0, spec)).then(match).intro(spec).generalize((Y, PAIR))
    b.add("patch_ricci", conjoin(forms, measured, forced).intro(*laws).generalize(
        (s, SUM), (e, BASIS), (C, RATE), (T, PAIR)))


def prove_scalar(b):
    s, e, g, h, T, z, y = "s", "e", "g", "h", "T", "z", "y"
    q = contraction.projections()
    flat, sharp = matrix_product(s, g), matrix_product(s, h)
    found = contraction.scalar(s, e, q, sharp, T)
    good = ["conj", symmetric(h), koszul.mutual(flat, sharp)]
    laws = four.system(s, e), good, multilinear(T, 2, False), eq(found, z)
    sys, inv, bil, link = assumptions(laws)
    frame = sys.second().second().second()
    matrix = b["matrix_linear"].at(s, h).apply(sys.first())
    raised = b["raise_linear"].at(e, sharp, T).apply(matrix, bil)
    trace = b["scalar_trace"].at(s, e, q, flat, sharp, T).apply(
        sys.second().first(), frame, inv.second(), raised)

    def spec(u):
        return contraction.scalar_law(s, e, flat, T, u)

    traced = link.transport(spec, trace)
    old, good, _, match = assumptions(laws, 1)
    forced = b["scalar_forced"].at(s, e, q, flat, sharp, T, y).apply(
        old.second().second().second(), good.second(), hyp(0, spec(y)))
    unique = forced.then(match).intro(spec(y)).generalize((y, R))
    b.add("patch_scalar", traced.both(unique).intro(*laws).generalize(
        (s, SUM), (e, BASIS), (g, GRAM), (h, GRAM), (T, PAIR), (z, R)))


def develop(b):
    for module in (four, levi, observed, ricci, gram):
        b.include(module.book())
    prove_rates(b)
    prove_nearby(b)
    prove_symbols(b)
    prove_extension(b)
    prove_square(b)
    prove_ricci(b)
    prove_scalar(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
