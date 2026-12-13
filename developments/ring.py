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


def prove_arithmetic(b):
    x, y, z = "x", "y", "z"
    comm, assoc = b["mul_comm"], b["mul_assoc"]
    b.add("add_zero_right",
          b["add_comm"].at(x, O).then(b["add_zero"].at(x)).generalize((x, R)))
    b.add("swap_factor", assoc.at(x, y, z).symm().then(
        comm.at(x, y).under(lambda w: mul(w, z)), assoc.at(y, x, z)
    ).generalize(*vars_r(x, y, z)))
    b.add("dist_right", comm.at(add(x, y), z).then(
        b["dist"].at(z, x, y),
        comm.at(z, x).under(lambda w: add(w, mul(z, y))),
        comm.at(z, y).under(lambda w: add(mul(x, z), w))
    ).generalize(*vars_r(x, y, z)))
