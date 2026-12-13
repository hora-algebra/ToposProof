"""Extend the metric equation from coordinate vectors to all chart vectors."""
import argparse
import json

from prooflib import Book, app, assumptions, beta, eq, forall, hyp, lam
from . import compatibility as cmp, gram
from .connection import FIELD, field_bilinear
from .contraction import projections
from .differential import chart_ray
from .extension import SCALARS
from .gram import by_frame
from .holonomy import PAIRING, bilinear
from .jets import beta_args, signature
from .koszul import J, V, slots, sub
from .levi import FRAME
from .metric import PAIR, vector_vars
from .multilinear import multilinear, part
from .parallel import outward
from .ring import add, mul
from .sdg import D, affine, i
from .summation import congr
from .trace import COV, END, combination, frame, linear
from .transport import GAMMA, advance

MAP = (*FRAME, ("B", PAIR), ("H", PAIR), ("P", END))
GEOMETRY = (*FRAME, ("B", PAIRING), ("F", FIELD))


def on_basis(e, B, H, P):
    u, v = app(e, "i"), app(e, "j")
    return forall(slots("i", "j"), eq(app(H, app(P, u), app(P, v)), app(B, u, v)))


def on_chart(e, B, F):
    x, k, d = "x", "k", "d"
    u, v = app(e, "i"), app(e, "j")
    start = app(B, x, u, v)
    slope = cmp.variation(app(B, x), app(F, x), k, u, v)
    return forall([*vector_vars(x, k), (d, D), *slots("i", "j")],
        eq(app(B, advance(x, d, k), u, v), affine(start, slope, d)))


def prove_map(b):
    s, e, B, H, P, v, w, i, j = "s", "e", "B", "H", "P", "v", "w", "i", "j"
    x, k, y = "x", "k", "y"
    ei = app(e, i)
    system = frame(s, e, projections())
    h, p = multilinear(H, 2, False), linear(P, True)
    scope = ((H, PAIR), (P, END))
    for pos in range(2):
        def side(t):
            return app(H, v, t) if pos else app(H, t, v)
        step = hyp(0, p).at(x, k, y).under(side).then(
            part(hyp(1, h), pos).at(v, app(P, x), k, app(P, y)))
        b.add(f"pull_linear_{pos}", step.generalize((v, V), *SCALARS).intro(h, p).generalize(*scope))
    laws = (system, multilinear(B, 2, False), h, p, on_basis(e, B, H, P))
    fr, original, target, motion, same = assumptions(laws)
    lin = [b[f"pull_linear_{j}"].at(H, P).apply(target, motion) for j in range(2)]
    row = by_frame(b, s, e, fr, j, same.at(i, j), w,
        lambda t: app(H, app(P, ei), app(P, t)), lambda t: app(B, ei, t),
        lin[1].at(app(P, ei)), original.second().at(ei))
    first = b.add("preserve_row", row.generalize((i, J), (w, V)).intro(*laws).generalize(*MAP))
    known = first.at(s, e, B, H, P).apply(*assumptions(laws)).at(i, w)
    full = by_frame(b, s, e, fr, i, known, v,
        lambda t: app(H, app(P, t), app(P, w)), lambda t: app(B, t, w),
        lin[0].at(app(P, w)), original.first().at(w))
    b.add("preserve_pair", full.generalize(*vector_vars(v, w)).intro(*laws).generalize(*MAP))


def prove_transport(b):
    s, e, B, F, x, k, d, a, j = "s", "e", "B", "F", "x", "k", "d", "a", "j"
    src, dst = app(B, x), app(B, advance(x, d, k))
    law = on_chart(e, B, F)
    l = bilinear(B)
    u, v = app(e, a), app(e, j)
    P = outward(app(F, x, k), d)
    slope = cmp.variation(src, app(F, x), k, u, v)
    term = mul(i(d), slope)
    start = b["pull_pairing"].at(B, F).apply(hyp(1, l)).at(x, k, d, u, v)
    equal = congr(lambda m, n: app(dst, m, n), beta(P, u), beta(P, v)).then(
        start, hyp(0, law).at(x, k, d, a, j).under(lambda t: sub(t, term)),
        b["undo"].at(app(src, u, v), term))
    travel = b.add("preserve_basis", equal.generalize(
        *vector_vars(x, k), (d, D), *slots(a, j)).intro(l, law).generalize(*GEOMETRY[1:]))
    laws = frame(s, e, projections()), l, field_bilinear(F), law
    fr, both, gamma, chart = assumptions(laws)
    entries = travel.at(e, B, F).apply(both, chart).at(x, k, d)
    linearity = b["outward_linear"].at(app(F, x, k), d).apply(gamma.at(x).second().at(k))
    all_pairs = b["preserve_pair"].at(s, e, src, dst, P).apply(
        fr, both.at(x), both.at(advance(x, d, k)), linearity, entries)
    m, n = "m", "n"
    transported = congr(lambda r, t: app(dst, r, t), beta(P, m), beta(P, n))
    result = transported.symm().then(all_pairs.at(m, n))
    b.add("basis_parallel", result.generalize(*vector_vars(x, k), (d, D), *vector_vars(m, n)).intro(
        *laws).generalize(*GEOMETRY))



def coefficients(e, B, F):
    return forall([("x", V), ("a", J), ("d", D), *slots("i", "j")],
        # Here the direction and both arguments are coordinate vectors.
        eq(app(B, advance("x", "d", app(e, "a")), app(e, "i"), app(e, "j")), affine(
            app(B, "x", app(e, "i"), app(e, "j")),
            cmp.variation(app(B, "x"), app(F, "x"), app(e, "a"), app(e, "i"), app(e, "j")), "d")))


def slope(B, G, v, w):
    return lam("t", V, cmp.variation(B, G, "t", v, w))


def prove_direction(b):
    s, e, f, L, x, a, d, k = "s", "e", "f", "L", "x", "a", "d", "k"
    system = frame(s, e, projections())
    ea = app(e, a)
    basis = forall([(a, J), (d, D)], eq(app(f, advance(x, d, ea)),
        affine(app(f, x), app(L, ea), d)))
    source = b["unique_differential"].at(f, x)
    p = source.goal[1]
    known = hyp(0, source.goal[3]).first()
    ray = chart_ray(f, x)
    same = known.first().at(ea, d).symm().then(beta_args(ray, ea, d), hyp(1, basis).at(a, d))
    equal = b["slope_unique"].at(app(f, x), app(p, ea), app(f, x), app(L, ea)).apply(
        same.generalize((d, D)))
    full = b["form_determined"].at(s, e, p, L).apply(
        hyp(3, system), known.second(), hyp(2, linear(L)), equal.generalize((a, J)))
    answer = beta_args(ray, k, d).symm().then(known.first().at(k, d),
        full.under(lambda t: affine(app(f, x), app(t, k), d)))
    law = source.unpack(p, answer).generalize((k, V), (d, D))
    b.add("extend_differential", law.intro(system, linear(L), basis).generalize(
        *FRAME, (f, COV), (x, V), (L, COV)))

    B, G, v, w, y = "B", "G", "v", "w", "y"
    pair, gamma = multilinear(B, 2, False), multilinear(G, 2)
    form = slope(B, G, v, w)
    H, K = hyp(1, pair), hyp(0, gamma).first()
    def left(t):
        return app(B, app(G, t, v), w)

    def right(t):
        return app(B, v, app(G, t, w))

    l = K.at(v, x, k, y).under(lambda t: app(B, t, w)).then(
        H.first().at(w, app(G, x, v), k, app(G, y, v)))
    r = K.at(w, x, k, y).under(lambda t: app(B, v, t)).then(
        H.second().at(v, app(G, x, w), k, app(G, y, w)))
    computed = beta(form, combination(x, k, y)).then(congr(add, l, r),
        b["shuffle"].at(left(x), mul(k, left(y)), right(x), mul(k, right(y))),
        b["dist"].at(k, left(y), right(y)).symm().under(lambda t: add(add(left(x), right(x)), t)),
        congr(lambda u, z: add(u, mul(k, z)), beta(form, x).symm(), beta(form, y).symm()))
    b.add("slope_linear", computed.generalize(*SCALARS).generalize(*vector_vars(v, w)).intro(
        pair, gamma).generalize((B, PAIR), (G, GAMMA)))


def prove_coefficients(b):
    s, e, B, F, x, k, a, d, j, n = "s", "e", "B", "F", "x", "k", "a", "d", "j", "n"
    u, v = app(e, j), app(e, n)
    f = lam("z", V, app(B, "z", u, v))
    L = slope(app(B, x), app(F, x), u, v)
    laws = (frame(s, e, projections()), bilinear(B), field_bilinear(F), coefficients(e, B, F))
    fr, both, gamma, given = assumptions(laws)
    lin = b["slope_linear"].at(app(B, x), app(F, x)).apply(both.at(x), gamma.at(x)).at(u, v)
    ea = app(e, a)

    def evaluate(t):
        return congr(lambda c, r: affine(c, r, d), beta(f, x), beta(L, t))

    point = beta(f, advance(x, d, ea)).then(given.at(x, a, d, j, n), evaluate(ea).symm())
    all_k = b["extend_differential"].at(s, e, f, x, L).apply(fr, lin, point.generalize((a, J), (d, D)))
    result = beta(f, advance(x, d, k)).symm().then(all_k.at(k, d), evaluate(k))
    chart = b.add("vary_direction", result.generalize(*vector_vars(x, k), (d, D), *slots(
        j, n)).intro(*laws).generalize(*GEOMETRY))
    full = b["basis_parallel"].at(s, e, B, F).apply(
        fr, both, gamma, chart.at(s, e, B, F).apply(*assumptions(laws)))
    b.add("coordinate_parallel", full.intro(*laws).generalize(*GEOMETRY))


def develop(b):
    b.include(gram.book())
    b.include(cmp.book())
    prove_map(b)
    prove_transport(b)
    prove_direction(b)
    prove_coefficients(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
