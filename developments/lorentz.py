"""A Lorentz metric by reflection of one coordinate over the internal line."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, lam, subst, witness
from . import four as finite, gram
from .extension import dot, standard
from .fans import conjunction
from .four import AXES, DATA, coordinates, system, total
from .jets import beta_args
from .koszul import GRAM, J, V, ext, signature, slots
from .metric import (PAIR, SUM, four, lorentz, matrix_product, pairing, perfect,
                     spacetime_metric, symmetric, vector_vars)
from .multilinear import part
from .ring import I, O, R, add, mul, neg, vars_r
from .summation import LABELS, congr, four_vectors, scale
from .trace import BASIS, combination, linear

SCOPE = (("s", SUM), ("e", BASIS), ("a", J))
FORMS = (*AXES, ("B", PAIR))


def twice_neg(x):
    return neg(add(x, x))


def reflection(e, a):
    return lam("i", J, combination(app(e, "i"), twice_neg(app(e, a, "i")), app(e, a)))


def entry(z, u, v):
    return add(z, mul(twice_neg(u), v))


def prove_sign(b):
    x, y, z = "x", "y", "z"
    neg_sum = b["neg_add"]
    def collect(a, c):
        return b["neg_mul"].at(add(a, a), c).then(
            b["dist_right"].at(a, a, c).under(neg))
    flip = collect(x, y).then(b["mul_comm"].at(x, y).under(twice_neg), collect(y, x).symm())
    b.add("reflect_factors", flip.generalize(*vars_r(x, y)))
    correction = collect(I, x).then(b["mul_one"].at(x).under(twice_neg), neg_sum.at(x, x))
    opposite = correction.under(lambda t: add(x, t)).then(
        b["add_assoc"].at(x, neg(x), neg(x)).symm(),
        b["add_neg_right"].at(x).under(lambda t: add(t, neg(x))), b["add_zero"].at(neg(x)))
    b.add("reflect_time", opposite.generalize((x, R)))
    unchanged = collect(O, y).then(b["zero_mul"].at(y).under(twice_neg),
        b["add_zero"].at(O).under(neg), b["neg_zero"])
    b.add("reflect_space", unchanged.under(lambda t: add(x, t)).then(
        b["add_zero_right"].at(x)).generalize(*vars_r(x, y)))
    back = b["mul_neg"].at(twice_neg(y), z).under(
        lambda t: add(entry(x, y, z), t)).then(b["undo"].at(x, mul(twice_neg(y), z)))
    b.add("reflect_back", back.generalize(*vars_r(x, y, z)))


def prove_flat(b):
    s, e, a, i, j, v = "s", "e", "a", "i", "j", "v"
    h, std = linear(s), standard(s, e)
    ei, ej, ea = app(e, i), app(e, j), app(e, a)
    delta = hyp(0, std).first()
    symmetry = delta.at(j, ei).symm().then(
        b["dot_swap"].at(s, ej, ei), delta.at(i, ej))
    swap = b.add("basis_symmetric", symmetry.generalize(*slots(i, j)).intro(
        std).generalize(*SCOPE[:2]))
    G = reflection(e, a)
    flat = matrix_product(s, G)
    entry_sym = beta_args(G, i, j).then(congr(add, swap.at(s, e).apply(hyp(0, std)).at(i, j),
        b["reflect_factors"].at(app(ea, i), app(ea, j))), beta_args(G, j, i).symm())
    b.add("reflection_symmetric", entry_sym.generalize(*slots(i, j)).intro(std).generalize(*SCOPE))
    r = twice_neg(app(ea, i))
    lower = beta_args(flat, v, i).then(
        beta(G, i).under(lambda t: dot(s, t, v)),
        b["dot_left"].at(s).apply(hyp(1, h)).at(v, ei, r, ea),
        congr(lambda u, w: add(u, mul(r, w)), delta.at(i, v), delta.at(a, v)))
    b.add("reflection_lower", lower.generalize((v, V), (i, J)).intro(h, std).generalize(*SCOPE))


def prove_perfect(b):
    s, e, a, i, v = "s", "e", "a", "i", "v"
    h, std, pivot = linear(s), standard(s, e), eq(app(e, a, a), I)
    G = reflection(e, a)
    flat = matrix_product(s, G)
    rule = b["reflection_lower"].at(s, e, a).apply(hyp(2, h), hyp(1, std))
    r = app(v, a)
    time = rule.at(v, a).then(
        hyp(0, pivot).under(lambda t: entry(r, t, r)), b["reflect_time"].at(r))
    time = b.add("time_component", time.generalize((v, V)).intro(h, std, pivot).generalize(*SCOPE))
    f = app(e, a, i)
    same = rule.at(app(flat, v), i).then(congr(lambda u, w: entry(u, f, w), rule.at(v, i),
        time.at(s, e, a).apply(hyp(2, h), hyp(1, std), hyp(0, pivot)).at(v)),
        b["reflect_back"].at(app(v, i), f, r))
    inv = b.add("reflection_involutive", ext(i, same).generalize((v, V)).intro(
        h, std, pivot).generalize(*SCOPE))
    identity = inv.at(s, e, a).apply(hyp(2, h), hyp(1, std), hyp(0, pivot))
    symmetric_G = b["reflection_symmetric"].at(s, e, a).apply(hyp(1, std))
    result = symmetric_G.both(witness(perfect(s, G)[2], G, symmetric_G.both(identity.both(identity))))
    b.add("reflection_perfect", result.intro(h, std, pivot).generalize(*SCOPE))



def signed_rows(e, B):
    def row(n, a):
        value = app("v", a)
        return forall(vector_vars("v"), eq(app(B, app(e, a), "v"), neg(value) if n == 0 else value))
    return conjunction([row(n, a) for n, a in enumerate(LABELS)])


def collect(proofs):
    result = proofs[-1]
    for step in reversed(proofs[:-1]):
        result = step.both(result)
    return result


def prove_rows(b):
    s, e, v, a = "s", "e", "v", LABELS[0]
    h, std, known = linear(s), standard(s, e), coordinates(e)
    table = hyp(0, known).second()
    G = reflection(e, a)
    evaluate = b["gram_row"].at(s, e, G).apply(hyp(1, std))
    lower = b["reflection_lower"].at(s, e, a).apply(hyp(2, h), hyp(1, std))
    sign = b["time_component"].at(s, e, a).apply(hyp(2, h), hyp(1, std), part(table, 0))
    rows = [evaluate.at(a, v).then(sign.at(v))]
    for n, i in enumerate(LABELS[1:], start=1):
        u, w = app(v, i), app(v, a)
        step = evaluate.at(i, v).then(lower.at(v, i),
            part(table, n).under(lambda t: entry(u, t, w)), b["reflect_space"].at(u, w))
        rows.append(step)
    proof = collect([row.generalize((v, V)) for row in rows])
    b.add("reflection_rows", proof.intro(h, std, known).generalize(*DATA))


def prove_lorentz(b):
    B, e, v, i = "B", "e", "v", "i"
    table, rows = coordinates(e), signed_rows(e, B)
    matrix, unit = hyp(1, table).second(), hyp(0, rows)
    es = [app(e, a) for a in LABELS]
    diagonal = []
    for n in range(4):
        values = []
        for m in range(4):
            delta = part(matrix, 4*m+n)
            step = part(unit, n).at(es[m])
            if n == 0:
                step = step.then(delta.under(neg))
                if m:
                    step = step.then(b["neg_zero"])
            else:
                step = step.then(delta)
            values.append(step)
        diagonal.extend(values)

    terms = [scale(app(v, a), u) for a, u in zip(LABELS, es)]
    summed = four_vectors(terms)
    restore = b["four_reconstruction"].at(*LABELS, e).apply(hyp(1, table)).at(v)
    def identify(n):
        value = part(unit, n).at(v)
        if n == 0:
            value = value.under(neg).then(b["neg_neg"].at(app(v, LABELS[0])))
        return beta(terms[n], i).then(value.symm().under(lambda a: mul(a, app(es[n], i))))
    point = restore.symm().under(lambda t: app(t, i)).then(
        beta(summed, i), congr(four, *(identify(n) for n in range(4))))
    recovered = b.add("signed_reconstruction", point.generalize((v, V), (i, J)).intro(
        table, rows).generalize(*FORMS))
    full = collect(diagonal).both(recovered.at(*LABELS, e, B).apply(hyp(1, table), unit))
    exact = b.add("lorentz_standard_frame", full.intro(table, rows).generalize(*FORMS))
    goal = lorentz(B)
    layers = []
    for u in es:
        layers.append((goal, u))
        goal = subst(goal[3], goal[1], u)
    proof = exact.at(*LABELS, e, B).apply(hyp(1, table), unit)
    for layer, u in reversed(layers):
        proof = witness(layer, u, proof)
    b.add("signed_lorentz", proof.intro(table, rows).generalize(*FORMS))


def spacetimes():
    s, e, g = "s", "e", "g"
    return exists(s, SUM, exists(e, BASIS, exists(g, GRAM,
        ["conj", system(s, e), spacetime_metric(s, g)])))


def prove_existence(b):
    s, e, g, a = "s", "e", "g", LABELS[0]
    data, known = system(s, e), coordinates(e)
    laws, table = hyp(1, data), hyp(0, known)
    G = reflection(e, a)
    form = pairing(s, G)
    pivot = table.second().first()
    perfectness = b["reflection_perfect"].at(s, e, a).apply(
        laws.first(), laws.second().second(), pivot)
    signed = b["reflection_rows"].at(*LABELS, e, s).apply(laws.first(), laws.second().second(), table)
    lor = b["signed_lorentz"].at(*LABELS, e, form).apply(table, signed)
    actual = b.add("minkowski_metric", perfectness.both(lor).intro(data, known).generalize(*DATA))

    exists_g = exists(g, GRAM, spacetime_metric(s, g))
    proof = witness(exists_g, G, actual.at(*LABELS, e, s).apply(laws, table))
    some = b.add("metric_example", proof.intro(data, known).generalize(*DATA))

    condition = exists(g, GRAM, ["conj", system(s, e), spacetime_metric(s, g)])
    pairing_exists = some.at(*LABELS, e, s).apply(laws, table)
    combined = witness(condition, g, hyp(2, data).both(hyp(0, exists_g[3])))
    pair = b.add("space_in_frame", pairing_exists.unpack(g, combined).intro(
        data, known).generalize(*DATA))

    result = spacetimes()
    model = b["standard_basis"].at(*LABELS, e).apply(table)
    for_sum = subst(result[3], s, total())
    found = witness(for_sum, e, pair.at(*LABELS, e, total()).apply(model, table))
    answer = witness(result, total(), found)
    stack = [finite.finite()]
    for _ in AXES:
        stack.append(stack[-1][3])
    for (x, _), h in zip(reversed(AXES), reversed(stack[:-1]), strict=True):
        answer = hyp(0, h).unpack(x, answer)
    b.add("lorentz_from_four", answer.intro(finite.finite()))


def develop(b):
    b.include(finite.book())
    b.include(gram.book())
    prove_sign(b)
    prove_flat(b)
    prove_perfect(b)
    prove_rows(b)
    prove_lorentz(b)
    prove_existence(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
