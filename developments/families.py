"""The internal solution object on a coordinate space, over arbitrary data.

The data are a cosmological term, coupling and source. The fields are a
metric and an observer. Only the five auxiliary fields are existential.
"""
import argparse
import json
from prooflib import Book, Fact, app, arr, assumptions, eq, exists, forall, hyp, subst
from . import realization as stage
from .chart import METRIC, CHART
from .conservation import field
from .fans import conjunction
from .holonomy import PAIRING, bilinear
from .koszul import V, ext
from .metric import lorentz
from .multilinear import part
from .observer import observer
from .realization import STAGES, signature
from .summation import congr
from .trace import COV


def product(a, b, *rest):
    return ["prod", a, product(b, *rest) if rest else b]


def unpack(t, n):
    for _ in range(n-1):
        yield ["fst", t]
        t = ["snd", t]
    yield t


DATA = product(COV, COV, PAIRING)
STATE = product(METRIC, arr(V, V))
AUX = product(*(ty for _, ty in STAGES))
CONTEXT = (*CHART[:2], ("data", DATA), ("state", STATE))
NAMES = tuple(k for k, _ in CONTEXT)


def chart_laws(s, e, g, aux):
    return stage.geometry(s, e, g, *unpack(aux, len(STAGES)))


def full(s, e, data, state, aux):
    cosmological, coupling, source = unpack(data, 3)
    metric, velocity = unpack(state, 2)
    return expanded(s, e, cosmological, coupling, source, metric, velocity,
                    *unpack(aux, len(STAGES)))


def expanded(s, e, cosmological, coupling, source, metric, velocity,
             pairing, connection, curvature, ricci, scalar):
    laws = conjunction(stage.geometry(s, e, metric, pairing, connection, curvature, ricci, scalar))
    causal = forall([("x", V)], ["conj", lorentz(app(pairing, "x")),
                                  observer(app(pairing, "x"), app(velocity, "x"))])
    equation = field(pairing, ricci, scalar, cosmological, coupling, source)
    return ["conj", laws, conjunction([causal, bilinear(source), equation])]


def solution(s, e, data, state):
    return exists("aux", AUX, full(s, e, data, state, "aux"))


def prove_steps(b):
    """Read uniqueness out of the four existence-and-uniqueness theorems."""
    scope, values = stage.SCOPE, stage.VALUES
    for j, name in enumerate(("connection", "curvature", "ricci", "scalar"), start=1):
        n = len(CHART) + j
        ty = STAGES[j][1]
        earlier = list(stage.geometry(*values)[:2+j])
        def condition(t):
            args = list(values)
            args[n] = t
            return stage.geometry(*args)[2+j]
        prefix = values[:n]
        prev = assumptions(earlier, 2)
        existence = b["metric_" + name + "_unique"]
        if j == 2:
            some = existence.at(*prefix[-2:]).apply(prev[-1])
        else:
            some = existence.at(*prefix).apply(*prev)
        both = hyp(0, subst(some.goal[3], some.goal[1], "found")).second()
        left, right = condition("lhs"), condition("rhs")
        proof = both.at("lhs").apply(hyp(2, left)).then(
            both.at("rhs").apply(hyp(1, right)).symm())
        b.add("determined_" + name, some.unpack("found", proof).intro(
            *earlier, left, right).generalize(*scope[:n], ("lhs", ty), ("rhs", ty)))


def pair(a, b):
    return ["pair", a, b]


def same_tuple(x, y, equalities):
    if len(equalities) == 1:
        return equalities[0]
    def eta(t):
        return Fact(eq(pair(*unpack(t, 2)), t), ["eta"])
    tail = same_tuple(["snd", x], ["snd", y], equalities[1:])
    return eta(x).symm().then(congr(pair, equalities[0], tail), eta(y))


def prove_aux(b):
    s, e, g = "s", "e", "g"
    left, right = "aux1", "aux2"
    u, v = (list(unpack(t, len(STAGES))) for t in (left, right))
    p, q = (conjunction(chart_laws(s, e, g, t)) for t in (left, right))
    h, k = hyp(1, p), hyp(0, q)
    # A pairing is fixed pointwise by its matrix. Later fields require the
    # previously identified fields as inputs. Name each equality to share it.
    pairing = ext("x", part(h, 2).at("x").then(part(k, 2).at("x").symm()))
    params = (*CHART, (left, AUX), (right, AUX))
    def save(name, proof):
        fact = b.add("read_" + name, proof.intro(p, q).generalize(*params))
        return fact.at(s, e, g, left, right).apply(h, k)
    known = [save("pairing", pairing)]
    for j, name in enumerate(("connection", "curvature", "ricci", "scalar"), start=1):
        law = part(k, 2+j)
        for i, match in enumerate(known):
            def replace(t):
                args = [*u[:i], t, *v[i+1:]]
                return stage.geometry(s, e, g, *args)[2+j]
            if replace(u[i]) != replace(v[i]):
                law = match.symm().transport(replace, law)
        step = b["determined_" + name].at(s, e, g, *u[:j], u[j], v[j])
        proof = step.apply(*(part(h, i) for i in range(3+j)), law)
        known.append(save(name, proof))
    unique = same_tuple(left, right, known)
    found = b.add("determined_geometry", unique.intro(p, q).generalize(*params))
    ls, rs = full(*NAMES, left), full(*NAMES, right)
    answer = found.at(s, e, ["fst", "state"], left, right).apply(
        hyp(1, ls).first(), hyp(0, rs).first())
    b.add("determined_auxiliary", answer.intro(ls, rs).generalize(
        *CONTEXT, (left, AUX), (right, AUX)))


def book():
    b = Book(signature()["axioms"])
    b.include(stage.book())
    prove_steps(b)
    prove_aux(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
