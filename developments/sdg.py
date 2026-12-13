"""Generate an axiomatic SDG theory and ToposProof source, without a model."""
import argparse
import json

from prooflib import Book, app, arr, atom, eq, exists, forall, hyp, imp

from .ring import O, R, add, mul, prove_ring, ring, vars_r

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


def book():
    b = Book(sdg()["axioms"])
    prove_ring(b)
    prove_kl(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "without-KL", "book"])
    choice = parser.parse_args().output
    print(json.dumps(book() if choice == "book" else sdg(choice == "theory")))
