"""How much logic does complete reducibility of the scalar line require?"""
import argparse
import json

from prooflib import (Book, Fact, app, arr, beta, eq, exists, forall, hyp, imp, lam,
                      refl, witness)
from .linear import conj, fold_mem, iff, space, unfold_mem
from .ring import I, O, R, add, mul, neg, prove_ring, ring, vars_r

PRED = arr(R, "Prop")
END = arr(R, R)
FALSE = ["bot"]


def either(p, q):
    return ["disj", p, q]


def left(h, q):
    return Fact(either(h.goal, q), ["left", h.proof])


def right(p, h):
    return Fact(either(p, h.goal), ["right", h.proof])


def cases(h, first, second):
    return Fact(first.goal, ["cases", h.goal, h.proof, first.proof, second.proof])


def field():
    spec = ring()
    axioms = space()["axioms"]
    for k in ("nontrivial", "field"):
        spec["axioms"][k] = axioms[k]
    return spec


def as_space():
    """A checked interpretation of the vector-space signature on the field itself."""
    target = field()
    b = Book(target["axioms"])
    ops = {k: k for k in target["operations"]}
    x, y, z = "x", "y", "z"
    sub = lam(x, R, lam(y, R, add(x, neg(y))))
    ops.update(vzero=O, plus="add", minus=sub, vneg="neg", smul="mul")
    proofs = {k: b[k].proof for k in target["axioms"]}
    for k, name in {
        "v_zero": "add_zero", "v_neg": "add_neg", "v_assoc": "add_assoc",
        "v_comm": "add_comm", "unit": "mul_one", "action": "mul_assoc", "scale_sum": "dist",
    }.items():
        proofs[k] = b[name].proof
    stage = beta(sub, x)
    value = stage.under(lambda f: app(f, y)).then(beta(stage.goal[2], y))
    proofs["v_sub"] = value.generalize(*vars_r(x, y)).proof
    comm = b["mul_comm"]
    right = comm.at(add(x, y), z).then(
        b["dist"].at(z, x, y),
        comm.at(z, x).under(lambda t: add(t, mul(z, y))),
        comm.at(z, y).under(lambda t: add(mul(x, z), t)))
    proofs["sum_scale"] = right.generalize(*vars_r(x, y, z)).proof
    return dict(sorts={"R": R, "V": R}, operations=ops, proofs=proofs)


def subspace(p):
    x, y, a = "x", "y", "a"
    sums = forall(vars_r(x, y), imp(app(p, x), imp(app(p, y), app(p, add(x, y)))))
    scale = forall(vars_r(a, x), imp(app(p, x), app(p, mul(a, x))))
    return conj(app(p, O), conj(sums, scale))


def projection(p, f):
    x, y, a = "x", "y", "a"
    adds = forall(vars_r(x, y), eq(app(f, add(x, y)), add(app(f, x), app(f, y))))
    scale = forall(vars_r(a, x), eq(app(f, mul(a, x)), mul(a, app(f, x))))
    lands = forall(vars_r(x), app(p, app(f, x)))
    fixes = forall(vars_r(x), imp(app(p, x), eq(app(f, x), x)))
    return conj(conj(adds, scale), conj(lands, fixes))


def reducible():
    return forall([("p", PRED)], imp(subspace("p"), exists("f", END, projection("p", "f"))))


def em():
    return forall([("t", "Prop")], either("t", imp("t", FALSE)))


def encoded(t):
    return lam("x", R, either(t, eq("x", O)))


def prove_rank_one(b):
    x, a = "x", "a"
    prod = b["mul_comm"].at(x, I).then(b["mul_one"].at(x))
    unit = b.add("unit_right", prod.generalize((x, R)))
    # Exhibit the one-vector basis including uniqueness of the coordinate.
    h = eq(mul(a, I), x)
    unique = unit.at(a).symm().then(hyp(0, h)).intro(h).generalize((a, R))
    body = conj(eq(mul("c", I), x), forall(vars_r(a), imp(h, eq(a, "c"))))
    b.add("basis_one", witness(exists("c", R, body), x, prod.both(unique)).generalize((x, R)))


def prove_obstruction(b):
    t, x, y, a, f = "t", "x", "y", "a", "f"
    p = encoded(t)
    px, py = app(p, x), app(p, y)
    p0 = fold_mem(p, O, right(t, refl(O)))

    # t ∨ (x = 0) defines a subspace without deciding t.
    split = unfold_mem(p, x, hyp(1, px))
    known = fold_mem(p, add(x, y), left(hyp(0, t), eq(add(x, y), O)))
    total = hyp(0, eq(x, O)).under(lambda u: add(u, y)).then(b["add_zero"].at(y))
    zero = total.symm().transport(lambda u: app(p, u), hyp(1, py))
    add_p = cases(split, known, zero).intro(px, py).generalize(*vars_r(x, y))

    split = unfold_mem(p, x, hyp(0, px))
    known = fold_mem(p, mul(a, x), left(hyp(0, t), eq(mul(a, x), O)))
    vanish = hyp(0, eq(x, O)).under(lambda u: mul(a, u)).then(b["mul_zero"].at(a))
    zero = fold_mem(p, mul(a, x), right(t, vanish))
    mul_p = cases(split, known, zero).intro(px).generalize(*vars_r(a, x))
    sub = b.add("encoded_subspace", p0.both(add_p.both(mul_p)).generalize((t, "Prop")))

    # For a retraction f, f(1) lies in this subspace. If f(1) = 0,
    # then t would force f(1) = 1, contradicting nontriviality.
    pr = projection(p, f)
    h = hyp(0, pr)
    decision = unfold_mem(p, app(f, I), h.second().first().at(I))
    keep = left(hyp(0, t), imp(t, FALSE))
    p1 = fold_mem(p, I, left(hyp(0, t), eq(I, O)))
    fixed = hyp(2, pr).second().second().at(I).apply(p1)
    absurd = b["nontrivial"].apply(hyp(1, eq(app(f, I), O)).symm().then(fixed))
    deny = right(t, absurd.intro(t))
    decides = cases(decision, keep, deny)
    choose = hyp(0, reducible()).at(p).apply(sub.at(t))
    excluded = choose.unpack(f, decides).generalize((t, "Prop"))
    b.add("reducible_implies_em", excluded.intro(reducible()))


def prove_converse(b):
    p, a, x, y = "p", "a", "x", "y"
    p1, px = app(p, I), app(p, x)
    sub = subspace(p)
    ex = exists("f", END, projection(p, "f"))
    # P(1) implies P=top. Use the identity.
    identity = lam("t", R, "t")
    times = hyp(1, sub).second().second().at(x, I).apply(hyp(0, p1))
    all_x = b["unit_right"].at(x).transport(lambda u: app(p, u), times)
    lands = fold_mem_value(p, identity, x, all_x).generalize(*vars_r(x))
    fixes = beta(identity, x).intro(px).generalize(*vars_r(x))
    adds = beta(identity, add(x, y)).then(
        beta(identity, x).symm().under(lambda t: add(t, y)),
        beta(identity, y).symm().under(lambda t: add(app(identity, x), t)))
    scales = beta(identity, mul(a, x)).then(
        beta(identity, x).symm().under(lambda t: mul(a, t)))
    linear = adds.generalize(*vars_r(x, y)).both(scales.generalize(*vars_r(a, x)))
    full = witness(ex, identity, linear.both(lands.both(fixes)))

    # If P(1) fails, every member is zero by the discrete field law.
    not_p1 = imp(p1, FALSE)
    inv = eq(mul(x, y), I)
    times = hyp(4, sub).second().second().at(y, x).apply(hyp(2, px))
    holds = b["mul_comm"].at(y, x).then(hyp(0, inv)).transport(lambda z: app(p, z), times)
    contradiction = hyp(3, not_p1).apply(holds)
    bad = Fact(eq(x, O), ["absurd", contradiction.proof])
    unit = hyp(0, exists(y, R, inv))
    vanish = cases(b["field"].at(x), hyp(0, eq(x, O)), unit.unpack(y, bad))
    only = b.add("proper_subspace", vanish.intro(px).generalize((x, R)).intro(
        sub, not_p1).generalize((p, PRED)))
    zero = lam("t", R, O)
    lands = fold_mem_value(p, zero, x, hyp(1, sub).first()).generalize(*vars_r(x))
    mem_zero = only.at(p).apply(hyp(2, sub), hyp(1, not_p1)).at(x).apply(hyp(0, px))
    fixes = beta(zero, x).then(mem_zero.symm()).intro(px).generalize(*vars_r(x))
    adds = beta(zero, add(x, y)).then(
        b["add_zero"].at(O).symm(), beta(zero, x).symm().under(lambda t: add(t, O)),
        beta(zero, y).symm().under(lambda t: add(app(zero, x), t)))
    scales = beta(zero, mul(a, x)).then(
        b["mul_zero"].at(a).symm(), beta(zero, x).symm().under(lambda t: mul(a, t)))
    linear = adds.generalize(*vars_r(x, y)).both(scales.generalize(*vars_r(a, x)))
    trivial = witness(ex, zero, linear.both(lands.both(fixes)))
    split = cases(hyp(1, em()).at(p1), full, trivial)
    b.add("em_implies_reducible", split.intro(sub).generalize((p, PRED)).intro(em()))


def fold_mem_value(p, f, x, h):
    return beta(f, x).symm().transport(lambda t: app(p, t), h)


def book():
    b = Book(field()["axioms"])
    prove_ring(b)
    prove_rank_one(b)
    prove_obstruction(b)
    prove_converse(b)
    b.add("line_iff_em", iff(b["reducible_implies_em"], b["em_implies_reducible"]))
    return b.source()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("part", choices=["theory", "book", "as-space"])
    print(json.dumps({"theory": field, "book": book, "as-space": as_space}[p.parse_args().part]()))
