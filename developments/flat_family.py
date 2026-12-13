"""Constant-in-spacetime vacuum families with an explicit timelike observer."""
import argparse
import json

from prooflib import Book, app, beta, hyp
from . import families, vacuum
from .jets import beta_args
from .koszul import V, signature
from .lorentz import collect
from .metric import lorentz, pairing, spacetime_metric
from .multilinear import part
from .observer import observer
from .ring import O, R, add, mul
from .summation import congr
from .trace import combination
from .vacuum import CURVE, FLAT, GAMMA, RICCI, UNIT, constant

PARAMS = (*vacuum.DATA, ("velocity", V))
SOURCES = (FLAT, UNIT, RICCI)


def states(g, v):
    return constant(g), constant(v)


def auxiliaries(s, g):
    return constant(pairing(s, g)), GAMMA, CURVE, RICCI, FLAT


def expanded(s, e, g, v):
    return families.expanded(s, e, *SOURCES, *states(g, v), *auxiliaries(s, g))


def prove_source(b):
    x, v, r, w, t = "x", "v", "r", "w", "t"
    def linear(j):
        def zero(a):
            return beta_args(RICCI, x, a, t) if j == 0 else beta_args(RICCI, x, t, a)
        rhs = congr(lambda a, c: add(a, mul(r, c)), zero(v), zero(w)).then(
            b["add_zero"].at(mul(r, O)), b["mul_zero"].at(r))
        return zero(combination(v, r, w)).then(rhs.symm()).generalize(
            (t, V), (v, V), (r, R), (w, V))
    src = linear(0).both(linear(1)).generalize((x, V))
    b.add("zero_source_bilinear", src)


def prove_family(b):
    s, e, g, v, x = "s", "e", "g", "velocity", "x"
    q = pairing(s, g)
    data = vacuum.system(s, e), spacetime_metric(s, g), observer(q, v)
    flat = b["flat_spacetime"].at(s, e, g).apply(hyp(2, data[0]), hyp(1, data[1]))
    signature = part(flat, 1).at(x)
    laws = collect([part(flat, 0), signature.first().generalize((x, V)),
                    *(part(flat, j) for j in range(2, 7))])
    # The observer is supplied over the whole parameter. Local frame
    # existence by itself cannot select such a field.
    frame = part(flat, 2).at(x).symm().transport(lorentz, signature.second())
    time = beta(constant(q), x).symm().transport(lambda t: observer(t, v), hyp(0, data[2]))
    obs = beta(constant(v), x).symm().transport(lambda t: observer(app(constant(q), x), t), time)
    causal = frame.both(obs).generalize((x, V))
    answer = collect([laws, causal, b["zero_source_bilinear"], part(flat, 7)])
    b.add("observed_vacuum", answer.intro(*data).generalize(*PARAMS))


def book():
    b = Book(signature()["axioms"])
    b.include(vacuum.book())
    prove_source(b)
    prove_family(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
