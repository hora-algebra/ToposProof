"""Small commutative-group proofs for alternating three-slot expressions."""
from prooflib import Book
from . import algebra
from .bianchi import cyclic, prove_telescope
from .koszul import signature, sub
from .ring import add, neg, vars_r
from .summation import congr


def edge(h, p, q):
    return add(h, sub(p, q))


def prove_cycles(b):
    x, y, z, p, q, r, s, t, u = "x", "y", "z", "p", "q", "r", "s", "t", "u"
    first, second = (x, y, z), (p, q, r)
    shuffle = b["shuffle"]
    a = add(z, r)
    joined = shuffle.at(x, p, y, q).under(lambda v: add(v, a)).then(
        shuffle.at(add(x, y), add(p, q), z, r))
    b.add("cyclic_pairs", joined.generalize(*vars_r(*first, *second)))
    diff = b["difference_pair"]
    D = sub(z, r)
    together = diff.at(x, y, p, q).symm().under(lambda v: add(v, D)).then(
        diff.at(add(x, y), z, add(p, q), r).symm())
    group = b.add("cyclic_differences", together.generalize(*vars_r(*first, *second)))
    fold = b["cyclic_pairs"].at(x, y, z, sub(p, q), sub(q, r), sub(r, p)).then(
        b["close_cycle"].at(p, q, r).under(lambda v: add(cyclic(x, y, z), v)),
        b["add_zero_right"].at(cyclic(x, y, z)))
    close = b.add("edge_cycle", fold.generalize(*vars_r(*first, *second)))

    # The reversed cycle runs through its last two slots in reverse order.
    fwd = [edge(x, p, q), edge(y, q, r), edge(z, r, p)]
    rev = [edge(z, s, t), edge(x, u, s), edge(y, t, u)]
    reverse = b["move_last"].at(*rev).then(close.at(z, y, x, s, t, u),
        b["add_comm"].at(z, y).under(lambda v: add(v, x)),
        b["add_comm"].at(add(y, z), x), b["add_assoc"].at(x, y, z).symm())
    result = group.at(*fwd, *rev).then(
        congr(sub, close.at(*first, *second), reverse), b["add_neg_right"].at(cyclic(*first)))
    b.add("alternating_cycle", result.generalize(*vars_r(*first, *second, s, t, u)))


def prove_split(b):
    x, y, z, w = "x", "y", "z", "w"
    swap = b["sub_pair"].at(x, y, z, w).then(
        b["neg_sub"].at(y, w).symm().under(lambda a: add(sub(x, z), a)))
    collect = b.add("split_sub", swap.generalize(*vars_r(x, y, z, w)))
    a, d, c, e = "a", "d", "c", "e"
    change = b["difference_pair"].at(x, y, z, w).symm().under(
        lambda v: sub(sub(v, sub(a, d)), sub(c, e)))
    change = change.then(collect.at(add(x, y), add(z, w), a, d).under(
        lambda v: sub(v, sub(c, e))),
        collect.at(sub(add(x, y), a), sub(add(z, w), d), c, e))
    b.add("collect_alternation", change.generalize(*vars_r(x, y, z, w, a, d, c, e)))

    # Group the symmetric terms and the two terms involving Γ(·,Γ(·,·)).
    step = b["move_last"].at(x, y, z).under(lambda v: add(v, add(w, a))).then(
        b["shuffle"].at(add(x, z), y, w, a),
        b["add_assoc"].at(x, z, w).under(lambda v: add(v, add(y, a))))
    inside, outside = add(x, add(z, w)), add(y, a)
    normal = step.under(lambda v: sub(sub(v, c), d)).then(
        b["add_assoc"].at(inside, outside, neg(c)).under(lambda v: sub(v, d)),
        b["move_last"].at(inside, sub(outside, c), neg(d)))
    # Here d is the direction-slot correction and c the cyclic translate.
    b.add("group_derivative", normal.generalize(*vars_r(x, y, z, w, a, c, d)))


def develop(b):
    prove_telescope(b)
    prove_cycles(b)
    prove_split(b)


def book():
    b = Book(signature()["axioms"])
    algebra.develop(b)
    develop(b)
    return b.source()
