"""Perfect coordinate metrics and a local Lorentz frame, in the internal language."""
import argparse
import json

from prooflib import Book, app, arr, binder, binders, eq, exists, forall, hyp, imp, lam
from .fans import conjunction
from .koszul import (GRAM, J, JET, V, VARIATION, develop as calculus,
                     ext, mutual, signature, slots, symmetric_variation,
                     variation)
from .ring import I, O, R, add, mul, neg

SUM = arr(V, R)
PAIR = arr(V, V, R)
FRAME = ("e0", "e1", "e2", "e3")


def vector_vars(*ns):
    return [(x, V) for x in ns]


def matrix_product(total, g):
    # The same expression interprets lowering by g and raising by its inverse.
    v, a, b = binders(("v", "a", "b"), total, g)
    return lam(v, V, lam(a, J, app(total, lam(b, J, mul(
        app(g, a, b), app(v, b))))))


def symmetric(g):
    a, b = binders(("a", "b"), g)
    return forall(slots(a, b), eq(app(g, a, b), app(g, b, a)))


def perfect(total, g):
    h = binder("h", total, g)
    flat = matrix_product(total, g)
    inverse = ["conj", symmetric(h), mutual(flat, matrix_product(total, h))]
    return ["conj", symmetric(g), exists(h, GRAM, inverse)]


def pairing(total, g):
    x, y, a = binders(("x", "y", "a"), total, g)
    return lam(x, V, lam(y, V, app(total, lam(a, J, mul(
        app(x, a), app(matrix_product(total, g), y, a))))))


def four(a, b, c, d):
    return add(add(a, b), add(c, d))


def reconstruct(q, frame, v, i):
    def term(n):
        value = app(q, frame[n], v)
        return mul(neg(value) if n == 0 else value, app(frame[n], i))
    return four(*(term(n) for n in range(4)))


def frame_law(q, frame=FRAME):
    gram = [eq(app(q, x, y), O if i != j else (I if i else neg(I)))
            for i, x in enumerate(frame) for j, y in enumerate(frame)]
    spans = forall([("v", V), ("i", J)], eq(
        app("v", "i"), reconstruct(q, frame, "v", "i")))
    return ["conj", conjunction(gram), spans]


def lorentz(q):
    p = frame_law(q)
    for x in reversed(FRAME):
        p = exists(x, V, p)
    return p


def spacetime_metric(total, g):
    return ["conj", perfect(total, g), lorentz(pairing(total, g))]


def prove_frame(b):
    q, v, w, i = "q", "v", "w", "i"
    agrees = forall(vector_vars("t"), eq(app(q, "t", v), app(q, "t", w)))
    frame = frame_law(q)
    split = hyp(1, frame).second()
    proof = split.at(v, i)
    for n, e in enumerate(FRAME):
        def stage(a):
            coeff = [app(q, t, w if j < n else v) if j != n else a
                     for j, t in enumerate(FRAME)]
            return four(*(mul(neg(r) if j == 0 else r, app(t, i))
                          for j, (r, t) in enumerate(zip(coeff, FRAME))))
        proof = proof.then(hyp(0, agrees).at(e).under(stage))
    same = ext(i, proof.then(split.at(w, i).symm()))
    b.add("frame_separates", same.intro(frame, agrees).generalize(
        (q, PAIR), *vector_vars(*FRAME, v, w)))


def prove_separation(b):
    q, v, w = "q", "v", "w"
    agrees = forall(vector_vars("t"), eq(app(q, "t", v), app(q, "t", w)))
    possible = lorentz(q)
    steps = [possible]
    for _ in FRAME:
        steps.append(steps[-1][3])
    # Each existential has a fresh local witness. None escapes into the conclusion.
    sep = b["frame_separates"].at(q, *FRAME, v, w).apply(
        hyp(0, steps[-1]), hyp(len(FRAME), agrees))
    for j in reversed(range(len(FRAME))):
        sep = hyp(0 if j else 1, steps[j]).unpack(FRAME[j], sep)
    formal = b.add("lorentz_separates", sep.intro(possible, agrees).generalize(
        (q, PAIR), *vector_vars(v, w)))
    g, total = "g", "total"
    good = spacetime_metric(total, g)
    at = formal.at(pairing(total, g), v, w)
    same = at.goal[2][1]
    claim = at.apply(hyp(1, good).second(), hyp(0, same))
    b.add("spacetime_separates", claim.intro(good, same).generalize(
        (total, SUM), (g, GRAM), *vector_vars(v, w)))


def prove_metric(b):
    total, g, dg, family = "total", "g", "dg", "family"
    flat, sharp = matrix_product(total, g), matrix_product(total, "h")
    good = perfect(total, g)
    sym, expansion = symmetric_variation(family), variation(g, dg, family)
    some = hyp(2, good).second()
    inverse = hyp(0, some.goal[3]).second()
    result = b["levi_civita_from_variation"].at(flat, sharp, g, dg, family).apply(
        inverse, hyp(2, sym), hyp(1, expansion))
    proof = some.unpack("h", result)
    b.add("perfect_levi_civita", proof.intro(good, sym, expansion).generalize(
        (total, SUM), (g, GRAM), (dg, JET), (family, VARIATION)))


def book():
    b = Book(signature()["axioms"])
    calculus(b)
    prove_frame(b)
    prove_separation(b)
    prove_metric(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
