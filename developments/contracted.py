"""Contract the differential Bianchi identity in a pair of dual bases."""
import argparse
import json

from prooflib import Book, app, arr, beta, binders, eq, forall, hyp, lam
from . import algebra, vectors
from .contraction import ricci_operator
from .holonomy import metric_skew
from .jets import beta_args
from .koszul import GRAM, J, V, ext, signature, slots
from .metric import PAIR, SUM, vector_vars
from .ring import I, O, add, neg, vars_r
from .second import RATE2, bianchi_law, covariant_skew
from .summation import congr, double, fubini, plus, row_sums, scale
from .trace import BASIS, COORDS, COV, diagonal, linear, trace

PAIR_RATE = arr(V, PAIR)
BASIS_PAIR = (("s", SUM), ("e", BASIS), ("f", BASIS))
FRAME = (*BASIS_PAIR, ("q", COORDS))
POINT = (*FRAME, ("B", PAIR), ("T", RATE2), ("Q", PAIR_RATE))


def dual(B, f, q):
    j, v = binders(("j", "v"), B, f, q)
    return forall([(j, J), (v, V)], ["conj",
        eq(app(B, app(f, j), v), app(q, j, v)), eq(app(B, v, app(f, j)), app(q, j, v))])


def linear_forms(q):
    return forall(slots("j"), linear(app(q, "j")))


def skew_derivative(B, T):
    return forall(vector_vars("k"), metric_skew(B, app(T, "k")))


def contracted(s, e, q, T, Q):
    k, v, w = "k", "v", "w"
    return forall(vector_vars(k, v, w), eq(app(Q, k, v, w),
        trace(s, e, q, ricci_operator(app(T, k), v, w))))


def div_terms(e, f, Q, w):
    return lam("i", J, app(Q, app(e, "i"), app(f, "i"), w))


def grad_terms(e, f, Q, w):
    return lam("i", J, app(Q, w, app(f, "i"), app(e, "i")))


def divergence(s, e, f, Q, w):
    return app(s, div_terms(e, f, Q, w))


def gradient(s, e, f, Q, w):
    return app(s, grad_terms(e, f, Q, w))


def identity(s, e, f, Q):
    w = "w"
    div = divergence(s, e, f, Q, w)
    return forall(vector_vars(w), eq(add(div, div), gradient(s, e, f, Q, w)))


def prove_sum(b):
    s, M, N, i, j = "s", "M", "N", "i", "j"
    h, g = linear(s), fubini(s)
    pair = forall(slots(i, j), eq(app(N, i, j), add(app(M, i, j), app(M, j, i))))
    # A finite sum of a matrix plus its transpose counts every entry twice.
    D = lam(i, J, lam(j, J, app(M, j, i)))
    transposed = beta_args(D, j, i).symm().generalize(*slots(i, j))
    same = hyp(1, g).at(M, D).apply(transposed)
    row = plus(app(M, i), app(D, i))
    step = hyp(0, pair).at(i, j).then(
        beta_args(D, i, j).symm().under(lambda z: add(app(M, i, j), z)), beta(row, j).symm())
    total = b["form_sum"].at(s).apply(hyp(2, h))
    u, v = row_sums(s, M), row_sums(s, D)
    values = beta(row_sums(s, N), i).then(
        ext(j, step).under(lambda t: app(s, t)), total.at(app(M, i), app(D, i)),
        congr(add, beta(u, i).symm(), beta(v, i).symm()), beta(plus(u, v), i).symm())
    fold = ext(i, values).under(lambda t: app(s, t)).then(
        total.at(u, v), same.symm().under(lambda z: add(double(s, M), z)))
    b.add("count_twice", fold.intro(h, g, pair).generalize((s, SUM), (M, GRAM), (N, GRAM)))


def prove_sign(b):
    f, x, y, z, j = "f", "x", "y", "z", "j"
    eqn = eq(add(add(x, y), neg(z)), O)
    same = b["negative_of"].at(add(x, y), neg(z)).apply(hyp(0, eqn)).then(b["neg_neg"].at(z))
    b.add("sum_equals", same.symm().intro(eqn).generalize(*vars_r(x, y, z)))
    h = linear(f)
    reverse = forall(slots(j), eq(app(x, j), neg(app(y, j))))
    unit = b["negative_unit"]
    point = hyp(0, reverse).at(j).then(unit.at(app(y, j)).symm(), beta(scale(neg(I), y), j).symm())
    action = ext(j, point).under(lambda t: app(f, t)).then(
        b["form_scale"].at(f).apply(hyp(1, h)).at(neg(I), y), unit.at(app(f, y)))
    b.add("form_negative", action.intro(h, reverse).generalize((f, COV), *vector_vars(x, y)))


def prove_cyclic(bk):
    T, k, a, w, v, j = "T", "k", "a", "w", "v", "j"
    h, g = bianchi_law(T), covariant_skew(T)
    x, y, z = app(T, k, a, w, v), app(T, a, w, k, v), app(T, w, a, k, v)
    fixed = add(app(x, j), app(y, j))
    step = hyp(0, g).at(w, k, a, v, j).symm().under(lambda t: add(fixed, t)).then(
        hyp(1, h).at(k, a, w, v, j))
    summed = bk["sum_equals"].at(app(x, j), app(y, j), app(z, j)).apply(step)
    result = ext(j, summed.then(beta(plus(x, y), j).symm()))
    bk.add("cyclic_addition", result.generalize(*vector_vars(k, a, w, v)).intro(
        h, g).generalize((T, RATE2)))


def prove_pair(bk):
    B, T, f, q, a, k, w, i, j = "B", "T", "f", "q", "a", "k", "w", "i", "j"
    d, h = dual(B, f, q), linear_forms(q)
    g, m = covariant_skew(T), skew_derivative(B, T)
    # q_j T(a,w,k,f_i) = -q_i T(a,w,k,f_j) = q_i T(a,k,w,f_j).
    fi, fj = app(f, i), app(f, j)
    u, v, t = app(T, a, w, k, fi), app(T, a, w, k, fj), app(T, a, k, w, fj)
    pair = hyp(0, m).at(a, w, k, fi, fj)
    coordinates = congr(add, hyp(3, d).at(j, u).second(), hyp(3, d).at(i, v).first())
    negative = bk["negative_of"].at(app(q, j, u), app(q, i, v)).apply(coordinates.symm().then(pair))
    flip = bk["form_negative"].at(app(q, i), t, v).apply(
        hyp(2, h).at(i), hyp(1, g).at(a, k, w, fj))
    same = negative.then(flip.symm())
    scope = ((B, PAIR), (T, RATE2), (f, BASIS), (q, COORDS))
    bk.add("interchange_slots", same.generalize(*vector_vars(a, k, w), *slots(i, j)).intro(
        d, h, g, m).generalize(*scope))


def matrix(e, f, q, T, w, grad):
    k, v, r = (w, app(f, "i"), app(e, "i")) if grad else (app(e, "i"), app(f, "i"), w)
    return lam("i", J, diagonal(e, q, ricci_operator(app(T, k), v, r)))


def prove_matrix(bk):
    s, e, f, q, B, T, Q, w, i, j = "s", "e", "f", "q", "B", "T", "Q", "w", "i", "j"
    h, d, g = linear_forms(q), dual(B, f, q), bianchi_law(T)
    skew, m = covariant_skew(T), skew_derivative(B, T)
    M, N = (matrix(e, f, q, T, w, grad) for grad in (False, True))
    scope = ((e, BASIS), (f, BASIS), (q, COORDS), (T, RATE2), (w, V))
    for grad, term, label in ((False, M, "div"), (True, N, "grad")):
        k, v, r = (w, app(f, i), app(e, i)) if grad else (app(e, i), app(f, i), w)
        lower = beta(ricci_operator(app(T, k), v, r), app(e, j))
        point = beta_args(term, i, j).then(lower.under(lambda z: app(q, j, z)))
        bk.add(label + "_entry", point.generalize(*scope, *slots(i, j)))
        data = contracted(s, e, q, T, Q)
        values = grad_terms(e, f, Q, w) if grad else div_terms(e, f, Q, w)
        row = beta(values, i).then(hyp(0, data).at(k, v, r),
            beta(term, i).symm().under(lambda z: app(s, z)), beta(row_sums(s, term), i).symm())
        total = ext(i, row).under(lambda z: app(s, z))
        bk.add(label + "_trace", total.generalize((w, V)).intro(data).generalize(
            *FRAME, (T, RATE2), (Q, PAIR_RATE)))
    k, a, v = app(e, i), app(e, j), app(f, i)
    same = bk["cyclic_addition"].at(T).apply(hyp(2, g), hyp(1, skew)).at(k, a, w, v)
    change = bk["interchange_slots"].at(B, T, f, q).apply(
        hyp(3, d), hyp(4, h), hyp(1, skew), hyp(0, m)).at(a, k, w, i, j)
    push = bk["form_sum"].at(app(q, j)).apply(hyp(4, h).at(j)).at(
        app(T, k, a, w, v), app(T, a, w, k, v))
    expand = bk["div_entry"].at(e, f, q, T, w)
    step = bk["grad_entry"].at(e, f, q, T, w, i, j).then(
        same.under(lambda z: app(q, j, z)), push,
        congr(add, expand.at(i, j).symm(), change.then(expand.at(j, i).symm())))
    bk.add("contracted_pair", step.generalize((w, V), *slots(i, j)).intro(
        h, d, g, skew, m).generalize(*POINT[1:-1]))


def prove_identity(bk):
    s, e, f, q, B, T, Q, w = "s", "e", "f", "q", "B", "T", "Q", "w"
    h, d, g = linear_forms(q), dual(B, f, q), bianchi_law(T)
    skew, m = covariant_skew(T), skew_derivative(B, T)
    inputs = (linear(s), fubini(s), h, d, g, skew, m, contracted(s, e, q, T, Q))
    assumed = [hyp(7 - j, p) for j, p in enumerate(inputs)]
    M, N = (matrix(e, f, q, T, w, grad) for grad in (False, True))
    combine = bk["contracted_pair"].at(e, f, q, B, T).apply(*assumed[2:-1]).at(w)
    twice = bk["count_twice"].at(s, M, N).apply(*assumed[:2], combine)
    def trace_of(label):
        return bk[label + "_trace"].at(s, e, f, q, T, Q).apply(assumed[-1]).at(w)
    step = congr(add, trace_of("div"), trace_of("div")).then(twice.symm(), trace_of("grad").symm())
    bk.add("contracted_bianchi", step.generalize((w, V)).intro(*inputs).generalize(*POINT))


def develop(b):
    algebra.develop(b)
    vectors.prove_vector(b)
    prove_sum(b)
    prove_sign(b)
    prove_cyclic(b)
    prove_pair(b)
    prove_matrix(b)
    prove_identity(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
