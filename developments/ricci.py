"""Derive linearity for both contraction operators on a trilinear curvature."""
import argparse
import json

from prooflib import Book, app, beta, hyp
from . import contraction as c
from .contraction import DUAL, covector, raise_map, ricci, ricci_operator
from .jets import beta_args
from .koszul import GRAM, J, V, ext, signature, slots
from .metric import PAIR, SUM, matrix_product, perfect, vector_vars
from .multilinear import multilinear, part
from .ring import R, add, mul
from .summation import LABELS, congr, four_sum, fubini, plus, scale
from .trace import BASIS, END, combination, diagonal, frame, linear
from .transport import RATE

VALUES = (("x", V), ("k", R), ("y", V))


def prove_sum(b):
    s, x, k, y, j = "s", "x", "k", "y", "j"
    total = four_sum(s)
    known = hyp(0, total)
    scaled = scale(k, y)
    together = plus(x, scaled)
    step = beta(together, j).then(
        beta(scaled, j).under(lambda r: add(app(x, j), r)), beta(combination(x, k, y), j).symm())
    additivity = b["sum_add"].at(s, *LABELS).apply(known)
    homogeneity = b["sum_scale"].at(s, *LABELS).apply(known)
    result = ext(j, step).symm().under(lambda t: app(s, t)).then(
        additivity.at(x, scaled), homogeneity.at(k, y).under(lambda z: add(app(s, x), z)))
    b.add("four_linear", result.generalize(*VALUES).intro(total).generalize(
        (s, SUM), *slots(*LABELS)))


def prove_action(b):
    x, k, y, s, h, j, i = "x", "k", "y", "s", "h", "j", "i"
    a, z = app(h, i, j), combination(x, k, y)
    op = matrix_product(s, h)
    apply = lambda t: beta_args(op, t, i)
    inputs = [apply(t).goal[2][2] for t in (z, x, y)]
    u, p, q = inputs
    left, right = app(x, j), app(y, j)
    step = beta(u, j).then(beta(z, j).under(lambda t: mul(a, t)),
        b["dist"].at(a, left, mul(k, right)),
        b["swap_factor"].at(a, k, right).under(lambda t: add(mul(a, left), t)),
        congr(lambda m, n: add(m, mul(k, n)), beta(p, j).symm(), beta(q, j).symm()),
        beta(combination(p, k, q), j).symm())
    law = linear(s)
    result = apply(z).then(ext(j, step).under(lambda t: app(s, t)),
        hyp(0, law).at(p, k, q),
        congr(lambda m, n: add(m, mul(k, n)), apply(x).symm(), apply(y).symm()),
        beta(combination(app(op, x), k, app(op, y)), i).symm())
    b.add("matrix_linear", ext(i, result).generalize(*VALUES).intro(law).generalize(
        (s, SUM), (h, GRAM)))


def linear_ricci(b):
    C, x, k, y, v, w = "C", "x", "k", "y", "v", "w"
    valid = multilinear(C, 3)
    z = combination(x, k, y)
    op = ricci_operator(C, v, w)
    step = beta(op, z).then(
        part(hyp(0, valid), 0).at(w, v, x, k, y),
        congr(lambda u, t: combination(u, k, t), beta(op, x).symm(), beta(op, y).symm()))
    b.add("ricci_endomorphism", step.generalize(*vector_vars(v, w), *VALUES).intro(
        valid).generalize((C, RATE)))


def prove_bilinear(b):
    s, e, q, C = "s", "e", "q", "C"
    x, k, y, u, j = "x", "k", "y", "u", "j"
    z = combination(x, k, y)
    T = ricci(s, e, q, C)
    scope = (*DUAL, (C, RATE))
    laws = (linear(s), frame(s, e, q), multilinear(C, 3))
    sum_law, dual, tensor = [hyp(2-i, h) for i, h in enumerate(laws)]
    ej, qj = app(e, j), app(q, j)
    pair = lambda m, n: add(m, mul(k, n))

    for pos in (0, 1):
        def args(t):
            return (t, u) if pos == 0 else (u, t)

        def diag(t):
            return diagonal(e, q, ricci_operator(C, *args(t)))

        def entry(t):
            f = ricci_operator(C, *args(t))
            return beta(diag(t), j).then(beta(f, ej).under(lambda v: app(qj, v)))

        slot = part(tensor, 2 - pos).at(ej, u, x, k, y)
        a, c0 = [app(C, ej, *args(t)[::-1]) for t in (x, y)]
        value = entry(z).then(slot.under(lambda v: app(qj, v)),
            dual.first().at(j, a, k, c0), congr(pair, entry(x).symm(), entry(y).symm()),
            beta(combination(diag(x), k, diag(y)), j).symm())
        d = b.add(f"ricci_diagonal_{pos}", ext(j, value).generalize(
            (u, V), *VALUES).intro(laws[1], laws[2]).generalize(*scope))
        point = d.at(s, e, q, C).apply(dual, tensor).at(u, x, k, y)
        step = beta_args(T, *args(z)).then(point.under(lambda v: app(s, v)),
            sum_law.at(diag(x), k, diag(y)),
            congr(pair, beta_args(T, *args(x)).symm(), beta_args(T, *args(y)).symm()))
        b.add(f"ricci_linear_{pos}", step.generalize(
            (u, V), *VALUES).intro(*laws).generalize(*scope))

    def side(pos):
        return b[f"ricci_linear_{pos}"].at(s, e, q, C).apply(sum_law, dual, tensor)

    both = side(0).both(side(1))
    b.add("ricci_bilinear", both.intro(*laws).generalize(*scope))


def prove_raised(b):
    x, k, y, j, e, sharp, T = "x", "k", "y", "j", "e", "sharp", "T"
    z = combination(x, k, y)
    op = raise_map(e, sharp, T)
    h, p = linear(sharp, True), multilinear(T, 2, False)
    a, c0 = covector(e, T, x), covector(e, T, y)
    point = beta(covector(e, T, z), j).then(
        hyp(0, p).second().at(app(e, j), x, k, y),
        congr(lambda u, v: add(u, mul(k, v)), beta(a, j).symm(), beta(c0, j).symm()),
        beta(combination(a, k, c0), j).symm())
    result = beta(op, z).then(
        ext(j, point).under(lambda v: app(sharp, v)), hyp(1, h).at(a, k, c0),
        congr(lambda u, v: combination(u, k, v), beta(op, x).symm(), beta(op, y).symm()))
    b.add("raise_linear", result.generalize(*VALUES).intro(h, p).generalize(
        (e, BASIS), (sharp, END), (T, PAIR)))


def prove_laws(b):
    s, e, q, C, T, g, h = "s", "e", "q", "C", "T", "g", "h"
    frame_law, tri = frame(s, e, q), multilinear(C, 3)
    functor = b["ricci_endomorphism"].at(C).apply(hyp(0, tri))
    data = b["unique_ricci"].at(s, e, q, C).apply(
        hyp(2, fubini(s)), hyp(1, frame_law), functor)
    scope = (*DUAL, (C, RATE))
    b.add("ricci_of_tensor", data.intro(fubini(s), frame_law, tri).generalize(*scope))

    condition = c.ricci_law(s, C, T)
    forced = b["ricci_forced"].at(s, e, q, C, T).apply(hyp(2, frame_law), hyp(0, condition))
    known = b["ricci_bilinear"].at(s, e, q, C).apply(
        hyp(3, linear(s)), hyp(2, frame_law), hyp(1, tri))
    prop = forced.symm().transport(lambda z: multilinear(z, 2, False), known)
    b.add("intrinsic_ricci_bilinear", prop.intro(
        linear(s), frame_law, tri, condition).generalize(*scope, (T, PAIR)))

    flat, sharp = matrix_product(s, g), matrix_product(s, h)
    perfectness = perfect(s, g)
    valid = multilinear(T, 2, False)
    matrix = b["matrix_linear"].at(s, h).apply(hyp(5, linear(s)))
    some = hyp(1, perfectness).second()
    inverse = hyp(0, some.goal[3]).second()
    raised = b["raise_linear"].at(e, sharp, T).apply(matrix, hyp(1, valid))
    law = b["unique_scalar"].at(s, e, q, flat, sharp, T).apply(
        hyp(4, fubini(s)), hyp(3, frame_law), inverse, raised)
    b.add("scalar_of_pairing", some.unpack(h, law).intro(
        linear(s), fubini(s), frame_law, perfectness, valid).generalize(
        *DUAL, (g, GRAM), (T, PAIR)))


def prove_contractions(b):
    s, e, C, T, g = "s", "e", "C", "T", "g"
    q = c.projections()
    finite = four_sum(s)
    dual, tri, good = frame(s, e, q), multilinear(C, 3), perfect(s, g)
    condition = c.ricci_law(s, C, T)
    scope = ((s, SUM), (e, BASIS), (C, RATE), (g, GRAM), *slots(*LABELS))
    interchange = b["four_fubini"].at(s, *LABELS)
    scalar = b["four_linear"].at(s, *LABELS).apply(hyp(4, finite))
    bilinear = b["intrinsic_ricci_bilinear"].at(s, e, q, C, T).apply(
        scalar, hyp(3, dual), hyp(2, tri), hyp(0, condition))
    number = b["scalar_of_pairing"].at(s, e, q, g, T).apply(
        scalar, interchange.apply(hyp(4, finite)), hyp(3, dual), hyp(1, good), bilinear)
    second = number.intro(condition).generalize((T, PAIR))
    first = b["ricci_of_tensor"].at(s, e, q, C).apply(
        interchange.apply(hyp(3, finite)), hyp(2, dual), hyp(1, tri))
    b.add("both_contractions", first.both(second).intro(
        finite, dual, tri, good).generalize(*scope))


def develop(b):
    c.develop(b)
    prove_sum(b)
    prove_action(b)
    linear_ricci(b)
    prove_bilinear(b)
    prove_raised(b)
    prove_laws(b)
    prove_contractions(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
