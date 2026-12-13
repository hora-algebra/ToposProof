"""Generate an axiomatic SDG theory and ToposProof source, without a model."""
import argparse
import json

from prooflib import (Book, app, arr, atom, beta, eq, exists, forall, hyp, imp,
                      lam, subst, witness)

from .ring import O, R, add, mul, prove_arithmetic, prove_ring, ring, vars_r

D = atom("D")
LINE = arr(D, R)


def i(d):
    return app("inc", d)


def affine(a, b, d):
    return add(a, mul(i(d), b))


def expands(f, a, b):
    return forall([("d", D)], eq(app(f, "d"), affine(a, b, "d")))


def sdg(kl=True):
    spec = ring()
    spec["sorts"].append("D")
    spec["operations"]["inc"] = arr(D, R)
    ax = spec["axioms"]
    x, y, d, e = "x", "y", "d", "e"
    ax["square_zero"] = forall([(d, D)], eq(mul(i(d), i(d)), O))
    ax["monic"] = forall([(d, D), (e, D)], imp(eq(i(d), i(e)), eq(d, e)))
    ax["covers"] = forall([(x, R)], imp(eq(mul(x, x), O), exists(d, D, eq(i(d), x))))
    if kl:
        # The canonical map R × R → R^D is internally surjective and injective.
        onto = forall([("f", LINE)], exists("a", R, exists("b", R, expands("f", "a", "b"))))
        same = forall([(d, D)], eq(affine("a", "b", d), affine(x, y, d)))
        mono = forall(vars_r("a", "b", x, y), imp(same, ["conj", eq("a", x), eq("b", y)]))
        ax["KL"] = ["conj", onto, mono]
    return spec


def prove_kl(b):
    a, u, x, y, d = "a", "b", "x", "y", "d"
    mono = b.add("affine_injective", b["KL"].second())
    at = mono.at(a, u, x, y)
    same = at.goal[1]
    unique = at.apply(hyp(0, same)).second().intro(same)
    slope = b.add("slope_unique", unique.generalize(*vars_r(a, u, x, y)))

    # If every d annihilates u, the pairs (0,u) and (0,0) agree on D.
    premise = forall([(d, D)], eq(mul(i(d), u), O))
    rhs = b["mul_zero"].at(i(d))
    compare = hyp(0, premise).at(d).then(rhs.symm()).under(lambda z: add(O, z))
    cancel = slope.at(O, u, O, O).apply(compare.generalize((d, D)))
    b.add("KL_cancel", cancel.intro(premise).generalize((u, R)))


def prove_affine_product(b):
    """Multiply first-order expansions and cancel the quadratic term."""
    a, u, c, v, d = "a", "u", "c", "v", "d"
    t, du, dv = i(d), mul(i(d), u), mul(i(d), v)
    assoc, swap = b["mul_assoc"], b["swap_factor"]
    uv = mul(u, v)
    mixed = assoc.at(t, u, dv).then(
        swap.at(u, t, v).under(lambda w: mul(t, w)),
        assoc.at(t, t, uv).symm(),
        b["square_zero"].at(d).under(lambda w: mul(w, uv)),
        b["zero_mul"].at(uv),
    )
    vanish = b.add("quadratic_vanishes", mixed.generalize((d, D), *vars_r(u, v)))
    ac, uc, av = mul(a, c), mul(u, c), mul(a, v)
    left = b["dist_right"].at(a, du, c).then(
        assoc.at(t, u, c).under(lambda w: add(ac, w)))
    right = b["dist_right"].at(a, du, dv).then(
        vanish.at(d, u, v).under(lambda w: add(mul(a, dv), w)),
        b["add_zero_right"].at(mul(a, dv)), swap.at(a, t, v))
    prod = b["dist"].at(add(a, du), c, dv).then(
        left.under(lambda w: add(w, mul(add(a, du), dv))),
        right.under(lambda w: add(add(ac, mul(t, uc)), w)),
        b["add_assoc"].at(ac, mul(t, uc), mul(t, av)),
        b["dist"].at(t, uc, av).symm().under(lambda w: add(ac, w)))
    b.add("affine_product", prod.generalize(*vars_r(a, u, c, v), (d, D)))


END = arr(R, R)


def derivative(f, x, u):
    d = "d"
    return forall([(d, D)], eq(app(f, add(x, i(d))), affine(app(f, x), u, d)))


def prove_differentiation(b):
    f, g, x, a, u, v, d, z = "f", "g", "x", "a", "u", "v", "d", "z"
    fx, gx = app(f, x), app(g, x)
    path = lam(d, D, app(f, add(x, i(d))))
    # Use existence locally. No point of D or global choice of derivatives is supplied.
    zero = b.add("origin_exists", b["covers"].at(O).apply(b["mul_zero"].at(O)))
    expansion = b["KL"].first().at(path)
    slope_exists = hyp(0, subst(expansion.goal[3], expansion.goal[1], a))
    expansion_at = hyp(1, subst(slope_exists.goal[3], slope_exists.goal[1], u))
    iz = hyp(0, eq(i(z), O))
    xz = iz.under(lambda w: add(x, w)).then(b["add_zero_right"].at(x))
    constant = xz.symm().under(lambda w: app(f, w)).then(
        beta(path, z).symm(), expansion_at.at(z),
        iz.under(lambda w: add(a, mul(w, u))),
        b["zero_mul"].at(u).under(lambda w: add(a, w)),
        b["add_zero_right"].at(a))
    linear = beta(path, d).symm().then(
        expansion_at.at(d), constant.symm().under(lambda w: add(w, mul(i(d), u))))
    goal = exists(u, R, derivative(f, x, u))
    seen = witness(goal, u, linear.generalize((d, D)))
    local = expansion.unpack(a, slope_exists.unpack(u, zero.unpack(z, seen)))
    b.add("derivative_exists", local.generalize((f, END), (x, R)))

    df, df2 = derivative(f, x, u), derivative(f, x, v)
    same = hyp(1, df).at(d).symm().then(hyp(0, df2).at(d))
    unique = b["slope_unique"].at(fx, u, fx, v).apply(same.generalize((d, D)))
    b.add("derivative_unique", unique.intro(df, df2).generalize((f, END), *vars_r(x, u, v)))

    dg = derivative(g, x, v)
    fg = lam("t", R, mul(app(f, "t"), app(g, "t")))
    y = add(x, i(d))
    slope = add(mul(u, gx), mul(fx, v))
    chain = beta(fg, y).then(
        hyp(1, df).at(d).under(lambda w: mul(w, app(g, y))),
        hyp(0, dg).at(d).under(lambda w: mul(affine(fx, u, d), w)),
        b["affine_product"].at(fx, u, gx, v, d),
        beta(fg, x).symm().under(lambda w: affine(w, slope, d)))
    rule = chain.generalize((d, D)).intro(df, dg)
    b.add("product_rule", rule.generalize((f, END), (g, END), *vars_r(x, u, v)))


def book():
    b = Book(sdg()["axioms"])
    prove_ring(b)
    prove_kl(b)
    prove_arithmetic(b)
    prove_affine_product(b)
    prove_differentiation(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "without-KL", "book"])
    choice = parser.parse_args().output
    print(json.dumps(book() if choice == "book" else sdg(choice == "theory")))
