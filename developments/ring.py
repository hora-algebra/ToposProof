"""A commutative ring with unit, possibly trivial."""
from prooflib import app, arr, atom, eq, forall

R = atom("R")
O, I = "zero", "one"


def add(x, y):
    return app("add", x, y)


def mul(x, y):
    return app("mul", x, y)


def neg(x):
    return app("neg", x)


def vars_r(*names):
    return [(x, R) for x in names]


def ring():
    ops = {O: R, I: R, "add": arr(R, R, R), "mul": arr(R, R, R), "neg": arr(R, R)}
    x, y, z = "x", "y", "z"

    def law(vs, left, right):
        return forall(vars_r(*vs), eq(left, right))

    axioms = {
        "add_zero": law("x", add(O, x), x),
        "add_neg": law("x", add(neg(x), x), O),
        "add_comm": law("xy", add(x, y), add(y, x)),
        "add_assoc": law("xyz", add(add(x, y), z), add(x, add(y, z))),
        "mul_one": law("x", mul(I, x), x),
        "mul_comm": law("xy", mul(x, y), mul(y, x)),
        "mul_assoc": law("xyz", mul(mul(x, y), z), mul(x, mul(y, z))),
        "dist": law("xyz", mul(x, add(y, z)), add(mul(x, y), mul(x, z))),
    }
    return dict(sorts=["R"], operations=ops, axioms=axioms)


def prove_ring(b):
    x = "x"
    z = mul(x, O)
    # z = x0 = x(0+0) = z+z. Insert this in (-z)+z and reassociate.
    double = b["add_zero"].at(O).symm().under(lambda u: mul(x, u)).then(b["dist"].at(x, O, O))
    inverse = b["add_neg"].at(z)
    zero_eq = inverse.symm().then(
        double.under(lambda u: add(neg(z), u)),
        b["add_assoc"].at(neg(z), z, z).symm(),
        inverse.under(lambda u: add(u, z)),
        b["add_zero"].at(z),
    )
    rz = b.add("mul_zero", zero_eq.symm().generalize((x, R)))
    b.add("zero_mul", b["mul_comm"].at(O, x).then(rz.at(x)).generalize((x, R)))
