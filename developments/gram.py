"""Pairing and metric duals from a perfect Gram matrix in a standard frame."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, lam, witness
from . import contraction, extension, rates, ricci
from .contracted import dual
from .contraction import projections
from .extension import SCALARS, dot, products, standard
from .jets import beta_args
from .koszul import GRAM, J, V, ext, signature, slots
from .metric import PAIR, SUM, matrix_product, pairing, perfect, symmetric, vector_vars
from .multilinear import multilinear
from .ring import R, add, mul
from .summation import congr
from .trace import BASIS, combination, frame, linear

MATRIX = (("s", SUM), ("g", GRAM))
DATA = (("s", SUM), ("e", BASIS), ("g", GRAM))


def by_frame(b, s, e, system, index, point, argument, lhs, rhs, lp, rp):
    """Reduce equality in a linear argument to equality on standard vectors."""
    x, k, y, u = "linX", "linK", "linY", "arg"
    basis = app(e, index)
    f, g = (lam(u, V, fn(u)) for fn in (lhs, rhs))

    def law(H, proof):
        z = combination(x, k, y)
        step = beta(H, z).then(proof.at(x, k, y), congr(lambda a, c: add(a, mul(k, c)),
            beta(H, x).symm(), beta(H, y).symm()))
        return step.generalize((x, V), (k, R), (y, V))

    values = beta(f, basis).then(point, beta(g, basis).symm())
    same = b["form_determined"].at(s, e, f, g).apply(
        system, law(f, lp), law(g, rp), values.generalize((index, J)))
    return beta(f, argument).symm().then(same.under(lambda t: app(t, argument)), beta(g, argument))


def prove_pairing(b):
    s, e, g, v, x, k, y, i, j = "s", "e", "g", "v", "x", "k", "y", "i", "j"
    form, flat = pairing(s, g), matrix_product(s, g)
    total = linear(s)
    law = hyp(0, total)
    z = combination(x, k, y)
    left = b["dot_left"].at(s).apply(law).at(app(flat, v), x, k, y)
    right = b["matrix_linear"].at(s, g).apply(law).at(x, k, y).under(
        lambda t: dot(s, v, t)).then(
            b["dot_right"].at(s).apply(law).at(v, app(flat, x), k, app(flat, y)))

    def slot(step, flip):
        def at(t):
            return beta_args(form, v, t) if flip else beta_args(form, t, v)
        return at(z).then(step, congr(lambda u, w: add(u, mul(k, w)),
            at(x).symm(), at(y).symm())).generalize((v, V), *SCALARS)

    bil = slot(left, False).both(slot(right, True))
    b.add("gram_bilinear", bil.intro(total).generalize(*MATRIX))
    std = standard(s, e)
    ei, ej = app(e, i), app(e, j)
    delta = hyp(0, std).first()
    row = beta_args(form, ei, v).then(delta.at(i, app(flat, v)))
    basis = b.add("gram_row", row.generalize((i, J), (v, V)).intro(std).generalize(*DATA))
    # Evaluate the lowered vector on e_j by commuting one scalar product.
    r = lam("a", J, app(g, i, "a"))
    prod = beta_args(flat, ej, i).goal[2][2]
    n = "n"
    step = beta(prod, n).then(b["mul_comm"].at(app(g, i, n), app(ej, n)),
        beta(r, n).symm().under(lambda a: mul(app(ej, n), a)), beta(products(ej, r), n).symm())
    expand = basis.at(s, e, g).apply(hyp(0, std)).at(i, ej).then(
        beta_args(flat, ej, i), ext(n, step).under(lambda a: app(s, a)), delta.at(j, r), beta(r, j))
    entry = b.add("gram_entry", expand.generalize(*slots(i, j)).intro(std).generalize(*DATA))

    sym = symmetric(g)
    system = hyp(1, std)
    gram = entry.at(s, e, g).apply(system)
    agree = gram.at(i, j).then(hyp(0, sym).at(i, j), gram.at(j, i).symm())
    both = b["gram_bilinear"].at(s, g).apply(hyp(2, total))
    result = b["symmetric_from_entries"].at(s, e, form).apply(
        system.second(), both, agree.generalize(*slots(i, j)))
    b.add("gram_symmetric", result.intro(total, std, sym).generalize(*DATA))


def prove_symmetry(b):
    s, e, B, i, j, v, w = "s", "e", "B", "i", "j", "v", "w"
    ei, ej = app(e, i), app(e, j)
    system, bilinear = frame(s, e, projections()), multilinear(B, 2, False)
    entries = forall(slots(i, j), eq(app(B, ei, ej), app(B, ej, ei)))
    fr, both, agree = hyp(2, system), hyp(1, bilinear), hyp(0, entries)
    same = by_frame(b, s, e, fr, j, agree.at(i, j), v, lambda u: app(B, ei, u),
        lambda u: app(B, u, ei), both.second().at(ei), both.first().at(ei))
    scope = (s, SUM), (e, BASIS), (B, PAIR)
    partial = b.add("swap_on_basis", same.generalize((i, J), (v, V)).intro(
        system, bilinear, entries).generalize(*scope))
    point = partial.at(s, e, B).apply(fr, both, agree).at(i, w)
    result = by_frame(b, s, e, fr, i, point, v, lambda u: app(B, u, w),
        lambda u: app(B, w, u), both.first().at(w), both.second().at(w))
    b.add("symmetric_from_entries", result.generalize(*vector_vars(v, w)).intro(
        system, bilinear, entries).generalize(*scope))


def prove_dual(b):
    s, e, g, h, i, v, f = "s", "e", "g", "h", "i", "v", "f"
    total, std, good = linear(s), standard(s, e), perfect(s, g)
    B, flat, q = pairing(s, g), matrix_product(s, g), projections()
    some = hyp(0, good).second()
    sharp = matrix_product(s, h)
    raised = lam("n", J, app(sharp, app(e, "n")))
    basis = hyp(2, std)
    inverse = hyp(0, some.goal[3]).second()
    symmetric_B = b["gram_symmetric"].at(s, e, g).apply(hyp(3, total), basis, hyp(1, good).first())
    fi, ei = app(raised, i), app(e, i)
    right = beta_args(B, v, fi).then(
        beta(raised, i).under(lambda t: dot(s, v, app(flat, t))),
        inverse.first().at(ei).under(lambda t: dot(s, v, t)),
        b["dot_swap"].at(s, v, ei), basis.first().at(i, v), beta_args(q, i, v).symm())
    left = symmetric_B.at(fi, v).then(right)
    result = left.both(right).generalize((i, J), (v, V))
    found = witness(exists(f, BASIS, dual(B, f, q)), raised, result)
    b.add("gram_dual", some.unpack(h, found).intro(total, std, good).generalize(*DATA))

    a, z = "a", "z"
    left, right = dual(B, a, q), dual(B, z, q)
    # Both columns lower to the same covector. No choice of a global inverse.
    j = "j"
    row = b["gram_row"].at(s, e, g).apply(hyp(4, std))
    def column(F, p):
        return row.at(j, app(F, i)).symm().then(p.at(i, app(e, j)).second())
    match = column(a, hyp(2, left)).then(column(z, hyp(1, right)).symm())
    inv = hyp(0, some.goal[3]).second().second()
    same = inv.at(app(a, i)).symm().then(
        ext(j, match).under(lambda t: app(sharp, t)), inv.at(app(z, i)))
    proof = hyp(2, good).second().unpack(h, ext(i, same))
    b.add("gram_dual_unique", proof.intro(std, good, left, right).generalize(
        *DATA, (a, BASIS), (z, BASIS)))


def prove_scalar(b):
    s, e, g, A, z, L, v, w, i = "s", "e", "g", "A", "z", "L", "v", "w", "i"
    flat, B = matrix_product(s, g), pairing(s, g)
    total, std, bil = linear(s), standard(s, e), multilinear(A, 2, False)
    original, intrinsic = contraction.scalar_law(s, e, flat, A, z), rates.scalar(s, B, A, z)
    row = b["gram_row"].at(s, e, g)
    known = hyp(0, original[3])
    basis = hyp(3, std)
    value = row.apply(basis).at(i, app(L, w)).then(
        known.first().at(w).under(lambda a: app(a, i)), beta(contraction.covector(e, A, w), i))
    inner = b["gram_bilinear"].at(s, g).apply(hyp(4, total))
    all_v = by_frame(b, s, e, basis.second(), i, value, v, lambda u: app(B, u, app(L, w)),
        lambda u: app(A, u, w), inner.first().at(app(L, w)), hyp(2, bil).first().at(w))
    raised = all_v.generalize(*vector_vars(v, w))
    result = witness(intrinsic, L, raised.both(known.second()))
    scope = (*DATA, (A, PAIR), (z, R))
    b.add("gram_scalar", hyp(0, original).unpack(L, result).intro(
        total, std, bil, original).generalize(*scope))
    known = hyp(0, intrinsic[3])
    point = row.apply(hyp(2, std)).at(i, app(L, w)).symm().then(
        known.first().at(app(e, i), w), beta(contraction.covector(e, A, w), i).symm())
    coordinates = ext(i, point).generalize((w, V))
    result = witness(original, L, coordinates.both(known.second()))
    b.add("gram_scalar_coordinates", hyp(0, intrinsic).unpack(L, result).intro(
        std, intrinsic).generalize(*scope))


def prove_swap(b):
    s, x, y, i = "s", "x", "y", "i"
    swap = beta(products(x, y), i).then(b["mul_comm"].at(app(x, i), app(y, i)),
        beta(products(y, x), i).symm())
    b.add("dot_swap", ext(i, swap).under(lambda t: app(s, t)).generalize(
        (s, SUM), *vector_vars(x, y)))


def develop(b):
    extension.develop(b)
    ricci.prove_action(b)
    prove_symmetry(b)
    prove_pairing(b)
    prove_swap(b)
    prove_dual(b)
    prove_scalar(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
