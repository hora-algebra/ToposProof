"""Conservation for a perfect metric, with the dual and both jets constructed."""
import argparse
import json

from prooflib import Book, app, assumptions, exists, hyp, subst, witness
from . import equation, realization
from .chart import lc
from .conservation import field, regular, stationary, vanishes
from .contracted import PAIR_RATE, dual
from .contraction import projections
from .holonomy import PAIRING
from .identities import unique
from .koszul import V
from .metric import pairing
from .metric_field import METRIC
from .realization import SCOPE, VALUES, geometry
from .sections import signature
from .trace import BASIS, COV
from .trace_field import pair_jet, scalar_jet

MATTER = (("x", V), ("l", COV), ("c", COV), ("S", PAIRING))
COUPLED = (*SCOPE, *MATTER)
TEST = (*COUPLED, ("f", BASIS), ("W", PAIR_RATE))
NAMES = tuple(n for n, _ in COUPLED)


def assumptions_for(s, e, g, B, F, C, A, z, x, l, c, S):
    return (*geometry(s, e, g, B, F, C, A, z),
            field(B, A, z, l, c, S), stationary(c, x), stationary(l, x), regular(app(c, x)))


def dual_basis(B, x):
    return unique("f", BASIS, "p", lambda u: dual(app(B, x), u, projections()))


def prove_duality(b):
    s, e, g, B, *_ = VALUES
    x, f, p = "x", "f", "p"
    laws = geometry(*VALUES)[:3]
    std, perfect, _ = assumptions(laws)
    shape = std.second().second()
    gx, q = app(g, x), projections()
    M = pairing(s, gx)
    some = b["gram_dual"].at(s, e, gx).apply(std.first(), shape, perfect.at(x))
    std, perfect, _ = assumptions(laws, 2)
    other = dual(M, p, q)
    compare = b["gram_dual_unique"].at(s, e, gx, p, f).apply(
        std.second().second(), perfect.at(x), hyp(0, other), hyp(1, some.goal[3]))
    only = compare.intro(other).generalize((p, BASIS))
    def predicate(pair):
        return unique(f, BASIS, p, lambda u: dual(pair, u, q))
    existence = some.unpack(f, witness(predicate(M), f, hyp(0, some.goal[3]).both(only)))
    result = hyp(0, laws[2]).at(x).symm().transport(predicate, existence)
    b.add("metric_dual_basis", result.generalize((x, V)).intro(*laws).generalize(*METRIC))


def prove_rate(b):
    s, e, g, B, F, C, A, z, x, l, c, S = NAMES
    f, W, u = "f", "W", "u"
    q = projections()
    basic = (*geometry(*VALUES), field(B, A, z, l, c, S), dual(app(B, x), f, q), pair_jet(F, S, x, W))
    args = (s, e, f, q, B, F, C, A, z, x, l, c, S, W)
    for name, target, last in (("variable_source", "metric_variable", scalar_jet(c, x, u)),
                               ("constant_source", "metric_balance", stationary(c, x))):
        laws = (*basic, last)
        std, _, represents, connection, obs, ric, trace, solution, metric, rate, extra = assumptions(laws)
        bilinear = b["metric_bilinear"].at(s, g, B).apply(std.first(), represents)
        inputs = (std.first(), std.second().first(), std.second().second().second(), metric,
                  bilinear, connection.second().second(), connection.first(), connection.second().first(),
                  obs, ric, trace, solution, rate, extra)
        variable = target == "metric_variable"
        proof = b[name].at(*args, *((u,) if variable else ())).apply(*inputs)
        scope = (*TEST, (u, COV)) if variable else TEST
        b.add(target, proof.intro(*laws).generalize(*scope))

    laws = (*assumptions_for(*NAMES), *basic[-2:])
    inputs = assumptions(laws)
    exact = b["metric_balance"].at(*NAMES, f, W).apply(*inputs[:8], *inputs[-2:], inputs[8])
    zero = b["conservation_of_regular"].at(s, e, f, l, x, c, W).apply(inputs[10], exact, inputs[9])
    b.add("metric_zero_divergence", zero.intro(*laws).generalize(*TEST))


def prove_conservation(b):
    s, e, g, B, F, C, A, z, x, l, c, S = NAMES
    f, W = "f", "W"
    laws = assumptions_for(*NAMES)
    duals = b["metric_dual_basis"].at(s, e, g, B).apply(*assumptions(laws)[:3]).at(x)
    jet = b["covariant_pair_exists"].at(F, S, x)
    local = subst(jet.goal[3], jet.goal[1], W)
    used = hyp(0, local)
    zero = b["metric_zero_divergence"].at(*NAMES, f, W).apply(
        *assumptions(laws, 2), hyp(1, duals.goal[3]).first(), used.first())
    answer = exists(W, PAIR_RATE, ["conj", local, vanishes(s, e, f, W)])
    real = jet.unpack(W, witness(answer, W, used.both(zero)))
    goal = exists(f, BASIS, ["conj", duals.goal[3], answer])
    data = duals.unpack(f, witness(goal, f, hyp(0, duals.goal[3]).both(real)))
    b.add("metric_conservation", data.intro(*laws).generalize(*COUPLED))


def prove_variable(b):
    s, e, g, B, F, C, A, z, x, l, c, S = NAMES
    f, W, u = "f", "W", "u"
    laws = assumptions_for(*NAMES)[:8]
    step = (*laws, dual(app(B, x), f, projections()), pair_jet(F, S, x, W))
    rate = b["linear_scalar_jet"].at(c, x)
    value = hyp(0, rate.goal[3])
    law = b["metric_variable"].at(*NAMES, f, W, u).apply(*assumptions(step, 1), value.first())
    answer = exists(u, COV, ["conj", rate.goal[3], law.goal])
    result = rate.unpack(u, witness(answer, u, value.both(law)))
    scalar = b.add("coupling_rate", result.intro(*step).generalize(*TEST))

    jet = b["covariant_pair_exists"].at(F, S, x)
    local = subst(jet.goal[3], jet.goal[1], W)
    used = hyp(0, local)
    closed = scalar.at(*NAMES, f, W).apply(*assumptions(step[:-1], 1), used.first())
    data = exists(W, PAIR_RATE, ["conj", local, answer])
    right = jet.unpack(W, witness(data, W, used.both(closed)))
    stress = b.add("source_rate", right.intro(*step[:-1]).generalize(*TEST[:-1]))
    duals = b["metric_dual_basis"].at(s, e, g, B).apply(*assumptions(laws)[:3]).at(x)
    given = hyp(0, duals.goal[3])
    law = stress.at(*NAMES, f).apply(*assumptions(laws, 1), given.first())
    complete = exists(f, BASIS, ["conj", duals.goal[3], data])
    result = duals.unpack(f, witness(complete, f, given.both(law)))
    b.add("source_response", result.intro(*laws).generalize(*COUPLED))


def prove_coordinate(b):
    s, e, g, B, F, *_ = NAMES
    data = assumptions_for(*NAMES)
    for size, premise, name in ((8, "source_response", "lc_response"),
                                (11, "metric_conservation", "lc_conservation")):
        laws = (*data[:3], lc(s, e, g, F), *data[4:size])
        std, perfect, pair, condition, *rest = assumptions(laws)
        derived = b["lc_intrinsic"].at(s, e, g, B, F).apply(
            std.first(), std.second().second(), perfect, pair, condition)
        result = b[premise].at(*NAMES).apply(std, perfect, pair, derived, *rest)
        b.add(name, result.intro(*laws).generalize(*COUPLED))


def develop(b):
    b.include(realization.book())
    b.include(equation.book())
    prove_duality(b)
    prove_rate(b)
    prove_conservation(b)
    prove_variable(b)
    prove_coordinate(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
