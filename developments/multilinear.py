"""Object-language linearity in one argument of a curried map."""
from prooflib import app, eq, forall
from .fans import conjunction
from .metric import vector_vars
from .ring import R, add, mul
from .trace import combination
from .koszul import V


def slot(f, arity, position, vector=True):
    rest = ["fix" + str(i) for i in range(arity - 1)]
    x, r, y = "v0", "r0", "w0"

    def at(v):
        return app(f, *rest[:position], v, *rest[position:])

    rhs = combination(at(x), r, at(y)) if vector else add(at(x), mul(r, at(y)))
    return forall([*vector_vars(*rest), (x, V), (r, R), (y, V)],
                  eq(at(combination(x, r, y)), rhs))


def multilinear(f, arity, vector=True):
    return conjunction([slot(f, arity, j, vector) for j in range(arity)])


def part(proof, j):
    for _ in range(j):
        proof = proof.second()
    return proof.first() if proof.goal[0] == "conj" else proof
