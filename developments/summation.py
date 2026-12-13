"""Finite sums and interchange, with the four-term case derived explicitly."""
from prooflib import app, beta, eq, forall, hyp, imp, lam, refl
from .koszul import GRAM, J, V, ext, slots
from .metric import SUM, four, vector_vars
from .ring import R, add, mul, vars_r

LABELS = ("i0", "i1", "i2", "i3")


def congr(fn, *steps):
    """Generate one transport per argument, using fresh binders from prooflib."""
    args = [step.goal[1] for step in steps]
    start = fn(*args)
    proof = refl(start)
    for j, step in enumerate(steps):
        proof = step.transport(
            lambda t: eq(start, fn(*args[:j], t, *args[j+1:])), proof)
        args[j] = step.goal[2]
    return proof


def plus(x, y):
    return lam("n", J, add(app(x, "n"), app(y, "n")))


def scale(a, x):
    return lam("n", J, mul(a, app(x, "n")))


def four_sum(s, labels=LABELS):
    return forall(vector_vars("v"), eq(
        app(s, "v"), four(*(app("v", i) for i in labels))))


def additive(s):
    return forall(vector_vars("x", "y"), eq(
        app(s, plus("x", "y")), add(app(s, "x"), app(s, "y"))))


def homogeneous(s):
    return forall([("a", R), ("x", V)], eq(
        app(s, scale("a", "x")), mul("a", app(s, "x"))))


def row_sums(s, matrix):
    return lam("row", J, app(s, app(matrix, "row")))


def double(s, matrix):
    return app(s, row_sums(s, matrix))


def transpose(x, y):
    return forall(slots("i", "j"), eq(app(x, "i", "j"), app(y, "j", "i")))


def fubini(s):
    return forall([("X", GRAM), ("Y", GRAM)], imp(
        transpose("X", "Y"), eq(double(s, "X"), double(s, "Y"))))


def eval_four(evaluation, f):
    """Expose the values of a lambda at the four labels."""
    return evaluation.at(f).then(congr(four, *(beta(f, i) for i in LABELS)))


def prove_four(b):
    a, c, d, e, f, g, h, k = "a", "c", "d", "e", "f", "g", "h", "k"
    lhs, rhs = [a, c, d, e], [f, g, h, k]
    move = b["shuffle"]
    group = move.at(add(a, c), add(d, e), add(f, g), add(h, k)).then(
        congr(add, move.at(a, c, f, g), move.at(d, e, h, k)))
    group = b.add("four_add", group.generalize(*vars_r(*lhs, *rhs)))
    dist = b["dist"]
    product = dist.at(a, add(c, d), add(e, f)).then(
        congr(add, dist.at(a, c, d), dist.at(a, e, f)))
    product = b.add("four_mul", product.generalize(*vars_r(a, c, d, e, f)))

    s, x, y = "s", "x", "y"
    spec = four_sum(s)
    ev = hyp(0, spec)
    scope = ((s, SUM), *slots(*LABELS))
    additivity = eval_four(ev, plus(x, y)).then(
        group.at(*(app(v, i) for v in (x, y) for i in LABELS)).symm(),
        congr(add, ev.at(x).symm(), ev.at(y).symm()))
    b.add("sum_add", additivity.generalize(*vector_vars(x, y)).intro(spec).generalize(*scope))
    factor = eval_four(ev, scale(a, x)).then(
        product.at(a, *(app(x, i) for i in LABELS)).symm(),
        ev.at(x).symm().under(lambda t: mul(a, t)))
    b.add("sum_scale", factor.generalize((a, R), (x, V)).intro(spec).generalize(*scope))


def four_vectors(vs):
    return lam("n", J, four(*(app(v, "n") for v in vs)))


def prove_fubini(b):
    s, i = "s", "i"
    x, y, z, w = vs = ("x", "y", "z", "w")
    together = plus(plus(x, y), plus(z, w))
    opened = beta(together, i).then(congr(add, beta(plus(x, y), i), beta(plus(z, w), i)),
                                   beta(four_vectors(vs), i).symm())
    law = additive(s)
    additivity = hyp(0, law)
    combine = ext(i, opened).symm().under(lambda t: app(s, t)).then(
        additivity.at(plus(x, y), plus(z, w)),
        congr(add, additivity.at(x, y), additivity.at(z, w)))
    combine = b.add("sum_four_vectors", combine.generalize(*vector_vars(*vs)).intro(
        law).generalize((s, SUM)))

    spec = four_sum(s)
    X, Y = "X", "Y"
    same = transpose(X, Y)
    known, equality = hyp(1, spec), hyp(0, same)
    columns = [app(Y, t) for t in LABELS]
    row = beta(row_sums(s, X), i).then(
        known.at(app(X, i)), congr(four, *(equality.at(i, t) for t in LABELS)),
        beta(four_vectors(columns), i).symm())
    add_law = b["sum_add"].at(s, *LABELS).apply(known)
    exchange = ext(i, row).under(lambda t: app(s, t)).then(
        combine.at(s).apply(add_law).at(*columns),
        eval_four(known, row_sums(s, Y)).symm())
    answer = exchange.intro(same).generalize((X, GRAM), (Y, GRAM))
    b.add("four_fubini", answer.intro(spec).generalize((s, SUM), *slots(*LABELS)))


def develop(b):
    prove_four(b)
    prove_fubini(b)
