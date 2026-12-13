"""Trilinearity of the curvature measured by infinitesimal transport."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp, lam
from . import algebra
from .jets import beta_args
from .koszul import J, V, ext, signature, sub
from .metric import vector_vars
from .multilinear import multilinear, part
from .ring import R, add, mul, vars_r
from .summation import congr
from .trace import combination
from .transport import GAMMA, RATE, curvature_vector

DATA = (("G", GAMMA), ("P", RATE), ("C", RATE))


def formula(G, P, C):
    return forall(vector_vars("a", "b", "r"), eq(
        app(C, "a", "b", "r"), curvature_vector(G, P, "a", "b", "r")))


def computed(G, P):
    return lam("a", V, lam("b", V, lam("r", V, curvature_vector(G, P, "a", "b", "r"))))


def alternate(x, y, z, w):
    return add(sub(x, y), sub(z, w))


def block(*args):
    return lam("n", J, alternate(*(app(v, "n") for v in args)))


def affine(x, k, y):
    return add(x, mul(k, y))


def prove_block(b):
    x, y, z, w, k, p, q, r, s = "x", "y", "z", "w", "k", "p", "q", "r", "s"
    left, right = (x, y, z, w), (p, q, r, s)
    diff = b["difference_pair"].at(x, mul(k, p), y, mul(k, q)).then(
        b["mul_sub"].at(k, p, q).symm().under(lambda a: add(sub(x, y), a)))
    sub_law = b.add("subtract_combination", diff.generalize(*vars_r(x, y, p, q, k)))
    together = congr(add, sub_law.at(x, y, p, q, k), sub_law.at(z, w, r, s, k)).then(
        b["shuffle"].at(sub(x, y), mul(k, sub(p, q)), sub(z, w), mul(k, sub(r, s))),
        b["dist"].at(k, sub(p, q), sub(r, s)).symm().under(lambda a: add(alternate(*left), a)))
    linear = b.add("scalar_block", together.generalize(*vars_r(*left, *right, k)))
    j = "j"
    inputs = [combination(a, k, u) for a, u in zip(left, right)]
    out = combination(block(*left), k, block(*right))
    value = beta(block(*inputs), j).then(
        congr(alternate, *(beta(v, j) for v in inputs)),
        linear.at(*(app(v, j) for v in (*left, *right)), k),
        congr(lambda a, u: affine(a, k, u), beta(block(*left), j).symm(),
              beta(block(*right), j).symm()), beta(out, j).symm())
    b.add("vector_block", ext(j, value).generalize(*vector_vars(*left, *right), (k, R)))


def terms(G, P, a, b, r):
    return (app(P, a, b, r), app(P, b, a, r), app(G, a, app(G, b, r)),
            app(G, b, app(G, a, r)))


def arguments(pos, u, v, variable):
    return [(variable, u, v), (u, variable, v), (u, v, variable)][pos]


def prove_slots(bk):
    G, P, C = "G", "P", "C"
    u, v, x, k, y = "u", "v", "x", "k", "y"
    valid = [multilinear(G, 2), multilinear(P, 3), formula(G, P, C)]
    g, p, spec = [hyp(2-i, h) for i, h in enumerate(valid)]
    joined = combination(x, k, y)
    for pos in range(3):
        def args(t):
            return arguments(pos, u, v, t)

        def expand(t):
            return spec.at(*args(t))

        def nested(a, b, r):
            if a == joined:
                return part(g, 0).at(app(G, b, r), x, k, y)
            if b == joined:
                inside = part(g, 0).at(r, x, k, y)
                left, right = app(G, x, r), app(G, y, r)
            else:
                inside = part(g, 1).at(b, x, k, y)
                left, right = app(G, b, x), app(G, b, y)
            return inside.under(lambda t: app(G, a, t)).then(part(g, 1).at(a, left, k, right))

        a, b, r = args(joined)
        left, right = terms(G, P, *args(x)), terms(G, P, *args(y))
        inputs = [part(p, pos).at(u, v, x, k, y),
                  part(p, (1, 0, 2)[pos]).at(*((v, u) if pos == 2 else (u, v)), x, k, y),
                  nested(a, b, r), nested(b, a, r)]
        point = expand(joined).then(
            congr(block, *inputs), bk["vector_block"].at(*left, *right, k),
            congr(lambda t, z: combination(t, k, z), expand(x).symm(), expand(y).symm()))
        bk.add("curvature_slot_" + str(pos), point.generalize(
            (u, V), (v, V), (x, V), (k, R), (y, V)).intro(*valid).generalize(*DATA))

    def slot(n):
        return bk["curvature_slot_" + str(n)].at(G, P, C).apply(g, p, spec)

    all_slots = slot(0).both(slot(1).both(slot(2)))
    bk.add("curvature_trilinear", all_slots.intro(*valid).generalize(*DATA))


def prove_tensor(bk):
    G, P, a, b, r = "G", "P", "a", "b", "r"
    result = computed(G, P)
    definition = beta_args(result, a, b, r).generalize(*vector_vars(a, b, r))
    given = bk.add("curvature_formula", definition.generalize(*DATA[:2]))
    g, p = multilinear(G, 2), multilinear(P, 3)
    linear = bk["curvature_trilinear"].at(G, P, result).apply(hyp(1, g), hyp(0, p), given.at(G, P))
    bk.add("computed_tensor", linear.intro(g, p).generalize(*DATA[:2]))


def develop(b):
    algebra.develop(b)
    prove_block(b)
    prove_slots(b)
    prove_tensor(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
