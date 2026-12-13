"""Identify the component formula for ∇C with variation after transport."""
import argparse
import json

from prooflib import Book, app, beta, eq, forall, hyp
from . import parallel as pa
from .jets import beta_args
from .koszul import J, V, ext, signature, sub
from .metric import vector_vars
from .multilinear import multilinear, part
from .parallel import EDGE, outward
from .ring import add, mul, neg, vars_r
from .sdg import D, affine, i
from .summation import congr
from .transport import RATE, advance, move

ARGS = (*vector_vars("a", "b", "r"), ("j", J))
TRAVEL = (*EDGE, ("C", RATE), ("N", RATE), ("Y", RATE))
FULL = (*TRAVEL, ("T", RATE))


def expansion(C, N, Y, d):
    a, b, r, j = "a", "b", "r", "j"
    return forall(ARGS, eq(app(N, a, b, r, j), affine(
        app(C, a, b, r, j), app(Y, a, b, r, j), d)))


def corrected(L, C, Y, T):
    a, b, r, j = "a", "b", "r", "j"
    return forall(ARGS, eq(app(T, a, b, r, j),
        sub(sub(add(app(Y, a, b, r, j), app(L, app(C, a, b, r), j)), app(C, a, b, app(L, r), j)),
            add(app(C, app(L, a), b, r, j), app(C, a, app(L, b), r, j)))))


def variation(P, d, C, N, T):
    a, b, r = "a", "b", "r"
    return forall(vector_vars(a, b, r), eq(app(N, app(P, a), app(P, b), app(P, r)),
        advance(app(P, app(C, a, b, r)), d, app(T, a, b, r))))


def prove_output(bk):
    x, y, g, v, l, r, d = "x", "y", "g", "v", "l", "r", "d"
    z = sub(sub(sub(y, v), r), l)
    # (y+g)-v-(l+r) = ((y-v)-r)-l+g.
    step = bk["move_last"].at(y, g, neg(v)).under(lambda t: sub(t, add(l, r))).then(
        bk["move_last"].at(sub(y, v), g, neg(add(l, r))),
        bk["add_comm"].at(l, r).under(lambda t: add(sub(sub(y, v), t), g)),
        bk["sub_sum"].at(sub(y, v), r, l).under(lambda t: add(t, g)))
    base = sub(x, mul(i(d), g))
    point = step.under(lambda s: affine(base, s, d)).then(
        bk["add_comm"].at(z, g).under(lambda t: affine(base, t, d)),
        bk["dist"].at(i(d), g, z).under(lambda t: add(base, t)),
        bk["add_assoc"].at(base, mul(i(d), g), mul(i(d), z)).symm(),
        bk["restore"].at(x, mul(i(d), g)).under(lambda t: add(t, mul(i(d), z))))
    bk.add("output_adjustment", point.generalize((d, D), *vars_r(x, y, g, v, l, r)))


def slope(C, Y, L, args, pos, j):
    u = app(Y, *args, j)
    for k in reversed(range(pos, 3)):
        changed = list(args)
        changed[k] = app(L, args[k])
        u = sub(u, app(C, *changed, j))
    return u


def prove_inputs(bk):
    L, d, C, N, Y, j = "L", "d", "C", "N", "Y", "j"
    h, g = multilinear(N, 3), expansion(C, N, Y, d)
    xs = ["a", "b", "r"]
    before = None
    for pos in (2, 1, 0):
        moved = [move(t, d, app(L, t)) if k > pos else t for k, t in enumerate(xs)]
        t, u = xs[pos], app(L, xs[pos])
        rest = moved[:pos] + moved[pos + 1:]

        def use(z):
            return app(N, *moved[:pos], z, *moved[pos + 1:])
        def scalar(z):
            return app(use(z), j)
        linear = part(hyp(1, h), pos).at(*rest, t, neg(i(d)), u)
        left = bk["negative_advance"].at(d, t, u).symm().under(scalar).then(
            linear.under(lambda z: app(z, j)), beta(linear.goal[2], j),
            bk["negative_step"].at(d, scalar(t), scalar(u)))
        value = hyp(0, g) if before is None else before.at(
            L, d, C, N, Y).apply(hyp(1, h), hyp(0, g))
        changed = [u if k == pos else z for k, z in enumerate(xs)]
        point = left.then(congr(lambda p, q: sub(p, mul(i(d), q)),
            value.at(*xs, j), value.at(*changed, j)), bk["moving_argument"].at(
                d, app(C, *xs, j), slope(C, Y, L, xs, pos + 1, j),
                app(C, *changed, j), slope(C, Y, L, changed, pos + 1, j)))
        before = bk.add("carried_input_" + str(pos), point.generalize(*ARGS).intro(
            h, g).generalize(*TRAVEL))


def prove_variation(bk):
    L, d, C, N, Y, T, j = "L", "d", "C", "N", "Y", "T", "j"
    a, b, r = "a", "b", "r"
    h, g, condition = multilinear(N, 3), expansion(C, N, Y, d), corrected(L, C, Y, T)
    P = outward(L, d)
    V0, V1 = app(C, a, b, r), app(T, a, b, r)
    start = congr(lambda u, v, w: app(N, u, v, w, j), beta(P, a), beta(P, b), beta(P, r))
    inputs = bk["carried_input_0"].at(L, d, C, N, Y).apply(
        hyp(2, h), hyp(1, g)).at(a, b, r, j)
    output = beta(advance(app(P, V0), d, V1), j).then(
        congr(lambda u, v: affine(u, v, d), beta_args(P, V0, j), hyp(0, condition).at(a, b, r, j)),
        bk["output_adjustment"].at(d, app(V0, j), app(Y, a, b, r, j), app(L, V0, j),
            app(C, a, b, app(L, r), j), app(C, app(L, a), b, r, j), app(C, a, app(L, b), r, j)))
    result = ext(j, start.then(inputs, output.symm()))
    bk.add("carried_curvature", result.generalize(*vector_vars(a, b, r)).intro(
        h, g, condition).generalize(*FULL))


def develop(b):
    pa.develop(b)
    prove_output(b)
    prove_inputs(b)
    prove_variation(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
