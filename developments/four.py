"""Finite labels, coordinate reconstruction and the internal four-frame."""
import argparse
import json

from prooflib import Book, app, arr, beta, eq, exists, forall, hyp, lam, witness
from . import algebra, ricci, summation, vectors
from .contraction import projections
from .extension import SCALARS, dot, products, standard
from .fans import conjunction
from .jets import beta_args
from .koszul import J, V, ext, signature, slots
from .line import cases, either
from .metric import SUM, four, vector_vars
from .multilinear import part
from .ring import I, O, R, add, mul
from .summation import LABELS, congr, eval_four, four_sum, four_vectors, fubini, scale
from .trace import BASIS, COV, combination, linear, resolution

AXES = (*slots(*LABELS), ("e", BASIS))
DATA = (*AXES, ("s", SUM))


def enumeration():
    a, b, c, d = (eq("i", i) for i in LABELS)
    return forall(slots("i"), either(either(a, b), either(c, d)))


def delta(e):
    return conjunction([eq(app(e, i, j), I if i == j else O) for i in LABELS for j in LABELS])


def coordinates(e):
    return ["conj", enumeration(), delta(e)]


def finite():
    p = coordinates("e")
    for x, t in reversed(AXES):
        p = exists(x, t, p)
    return p


def total():
    return lam("v", V, four(*(app("v", i) for i in LABELS)))


def system(s, e):
    return ["conj", linear(s), ["conj", fubini(s), standard(s, e)]]


def prove_cases(b):
    p, i = "p", "i"
    items = [app(p, j) for j in LABELS]
    spec = enumeration()
    all_cases = hyp(4, spec).at(i)

    def arm(n):
        equality = hyp(0, eq(i, LABELS[n])).symm()
        return equality.transport(lambda t: app(p, t), hyp(5 - n, items[n]))

    def pair(n):
        return cases(hyp(0, either(*(eq(i, j) for j in LABELS[n:n+2]))), arm(n), arm(n+1))

    result = cases(all_cases, pair(0), pair(2))
    b.add("label_cases", result.generalize((i, J)).intro(spec, *items).generalize(
        *slots(*LABELS), (p, arr(J, "Prop"))))


def on_labels(b, known, i, predicate, values):
    pred = lam(i, J, predicate(i))
    items = [beta(pred, j).symm().transport(lambda t: t, proof)
             for j, proof in zip(LABELS, values, strict=True)]
    all_i = b["label_cases"].at(*LABELS, pred).apply(known, *items)
    return beta(pred, i).transport(lambda t: t, all_i.at(i))


def prove_reduce(b):
    a = "a"
    for n in range(4):
        def pair(j):
            if n == j:
                return b["add_zero_right"].at(a)
            return b["add_zero"].at(a if n == j+1 else O)
        split = congr(add, pair(0), pair(2))
        step = split.then(b["add_zero_right" if n < 2 else "add_zero"].at(a))
        b.add(f"reduce_{n}", step.generalize((a, R)))


def prove_delta(b):
    e, s, i, v = "e", "s", "i", "v"
    law, finite = coordinates(e), four_sum(s)
    basis, count = hyp(1, law), hyp(0, finite)
    table = basis.second()
    terms = [scale(app(v, j), app(e, j)) for j in LABELS]
    expanded = four_vectors(terms)

    def evaluate(n, k, flip):
        j = LABELS[k]
        z = app(v, j)
        pos = 4*k+n if flip else 4*n+k
        entry = part(hyp(0, law).second() if flip else table, pos)
        if flip:
            step = beta(terms[k], LABELS[n]).then(entry.under(lambda a: mul(z, a)),
                b["mul_comm"].at(z, I if n == k else O))
        else:
            step = entry.under(lambda a: mul(a, z))
        return step.then(b["mul_one" if n == k else "zero_mul"].at(z))

    points = []
    columns = []
    for n, a in enumerate(LABELS):
        collapse = b[f"reduce_{n}"].at(app(v, a))
        row = eval_four(count, products(app(e, a), v)).then(
            congr(four, *(evaluate(n, k, False) for k in range(4))), collapse)
        col = beta(expanded, a).then(
            congr(four, *(evaluate(n, k, True) for k in range(4))), collapse)
        scope = (*AXES, (v, V))
        points.append(b.add(f"row_{n}", row.intro(law, finite).generalize(
            *DATA, (v, V))).at(*LABELS, e, s, v).apply(basis, count))
        columns.append(b.add(f"column_{n}", col.intro(law).generalize(
            *scope)).at(*LABELS, e, v).apply(hyp(0, law)))

    recovered = on_labels(b, basis.first(), i, lambda t: eq(dot(s, app(e, t), v), app(v, t)), points)
    b.add("four_kronecker", recovered.generalize((i, J), (v, V)).intro(
        law, finite).generalize(*DATA))
    expansion = on_labels(b, hyp(0, law).first(), i,
        lambda t: eq(app(expanded, t), app(v, t)), columns)
    b.add("four_reconstruction", ext(i, expansion).generalize((v, V)).intro(law).generalize(*AXES))



def prove_frame(b):
    s, e, t, v, x, k, y, j = "s", "e", "t", "v", "x", "k", "y", "j"
    q = projections()
    z = combination(x, k, y)
    components = beta_args(q, j, z).then(beta(z, j),
        congr(lambda a, c: add(a, mul(k, c)), beta_args(q, j, x).symm(), beta_args(q, j, y).symm()))
    project = b.add("projection_linear", components.generalize((j, J), *SCALARS))
    law, count, form = coordinates(e), four_sum(s), linear(t)
    basis = hyp(2, law)
    terms = [scale(app(v, a), app(e, a)) for a in LABELS]
    summed = b["sum_four_vectors"].at(t).apply(
        b["form_sum"].at(t).apply(hyp(0, form))).at(*terms)
    mixed = b["form_scale"].at(t).apply(hyp(0, form))
    def entry(a):
        return mixed.at(app(v, a), app(e, a)).then(
            beta_args(q, a, v).symm().under(lambda r: mul(r, app(t, app(e, a)))))
    expanded = b["four_reconstruction"].at(*LABELS, e).apply(basis).at(v)
    value = expanded.symm().under(lambda u: app(t, u)).then(
        summed, congr(four, *(entry(a) for a in LABELS)),
        eval_four(hyp(1, count), resolution(e, q, t, v)).symm())
    reconstruct = value.generalize((v, V)).intro(form).generalize((t, COV))
    entries = b["four_kronecker"].at(*LABELS, e, s).apply(hyp(1, law), hyp(0, count))
    result = entries.both(project.both(reconstruct))
    b.add("four_standard", result.intro(law, count).generalize(*DATA))


def prove_system(b):
    e, s, v = "e", "s", "v"
    known, count = coordinates(e), four_sum(s)
    h = hyp(0, count)
    summed = b["four_linear"].at(s, *LABELS).apply(h)
    swap = b["four_fubini"].at(s, *LABELS).apply(h)
    basis = b["four_standard"].at(*LABELS, e, s).apply(hyp(1, known), h)
    result = b.add("coordinate_system", summed.both(swap.both(basis)).intro(
        known, count).generalize(*DATA))

    family = exists(e, BASIS, system(s, e))
    goal = exists(s, SUM, family)
    specific = result.at(*LABELS, e, total()).apply(
        hyp(0, known), beta(total(), v).generalize((v, V)))
    concrete = b.add("standard_basis", specific.intro(known).generalize(*AXES))
    some = witness(exists(e, BASIS, system(total(), e)), e,
        concrete.at(*LABELS, e).apply(hyp(0, known)))
    conclusion = witness(goal, total(), some)
    stack = [finite()]
    for _ in AXES:
        stack.append(stack[-1][3])
    for (x, _), h in zip(reversed(AXES), reversed(stack[:-1]), strict=True):
        conclusion = hyp(0, h).unpack(x, conclusion)
    b.add("frame_from_four", conclusion.intro(finite()))


def develop(b):
    algebra.develop(b)
    summation.develop(b)
    ricci.prove_sum(b)
    vectors.prove_vector(b)
    prove_cases(b)
    prove_reduce(b)
    prove_delta(b)
    prove_frame(b)
    prove_system(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
