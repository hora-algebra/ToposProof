"""From a measured Einstein field to source balance, with no derivative axioms."""
import argparse
import json

from prooflib import Book, app, assumptions, exists, hyp, subst, witness
from . import balance as geo, conservation as source
from .balance import POINT, VALUES, geometry
from .conservation import field, stationary, unit, vanishes
from .contracted import PAIR_RATE
from .holonomy import PAIRING
from .jets import signature
from .trace import COV
from .trace_field import pair_jet, scalar_jet

COUPLED = (*POINT, ("l", COV), ("c", COV), ("S", PAIRING))
SOLUTION = (*COUPLED, ("W", PAIR_RATE))


def inputs(s, e, f, q, B, F, C, A, z, x, l, c, S):
    return (*geometry(s, e, f, q, B, F, C, A, z, x), field(B, A, z, l, c, S))


def prove_source(bk):
    s, e, f, q, B, F, C, A, z, x = VALUES
    l, c, S, W, U, u = "l", "c", "S", "W", "U", "u"
    case = (*VALUES, l, c, S)
    laws = (*inputs(*case), pair_jet(F, S, x, W))
    probes = (s, e, f, q, F, B, A, z, l, x, c, S, U, W)
    h = geometry(*VALUES)
    outer = assumptions(h)
    ricci = bk["unique_covariant_ricci"].at(s, e, q, F, C, A, x).apply(
        *(outer[j] for j in (0, 2, 6, 8, 9)))
    given = hyp(0, subst(ricci.goal[3], ricci.goal[1], U)).first()
    equation = bk["contracted_field"].at(*VALUES, U).apply(*assumptions(h, 1), given)
    body = exists(U, PAIR_RATE, ["conj", pair_jet(F, A, x, U), geo.balance(s, e, f, z, x, U)])
    result = ricci.unpack(U, witness(body, U, given.both(equation)))
    combined = bk.add("ricci_balance_exists", result.intro(*h).generalize(*POINT))

    for name, label, extra in (
            ("variable_coupling", "variable_source", scalar_jet(c, x, u)),
            ("field_balance", "constant_source", stationary(c, x))):
        ctx = (*laws, extra)
        read = combined.at(*VALUES).apply(*assumptions(ctx)[:11])
        ls, _, fr, metric, _, iso, _, _, _, _, _, solution, stress, extra_proof = assumptions(ctx, 1)
        given = hyp(0, read.goal[3])
        args = (*probes, u) if name == "variable_coupling" else probes
        result = bk[name].at(*args).apply(ls, fr, metric, iso, given.first(), given.second(),
                                          solution, stress, extra_proof)
        variables = (*SOLUTION, (u, COV)) if name == "variable_coupling" else SOLUTION
        bk.add(label, read.unpack(U, result).intro(*ctx).generalize(*variables))


def prove_energy(bk):
    s, e, f, q, B, F, C, A, z, x = VALUES
    l, c, S, W = "l", "c", "S", "W"
    case = (*VALUES, l, c, S)
    laws = (*inputs(*case), stationary(c, x), stationary(l, x), unit(app(c, x)))
    ctx = (*laws, pair_jet(F, S, x, W))
    *h, fixed_c, fixed_l, invertible, rate = assumptions(ctx)
    equation = bk["constant_source"].at(*case, W).apply(*h, rate, fixed_c)
    regular = bk["unit_regular"].at(app(c, x)).apply(invertible)
    result = bk["conservation_of_regular"].at(s, e, f, l, x, c, W).apply(regular, equation, fixed_l)
    arbitrary = bk.add("conservation_on_chart", result.intro(*ctx).generalize(*SOLUTION))

    # Record existence and uniqueness in the conclusion. There is no need
    # to supply a source derivative as part of the input field data.
    derived = bk["covariant_pair_exists"].at(F, S, x)
    body = subst(derived.goal[3], derived.goal[1], W)
    law = hyp(0, body)
    zero = arbitrary.at(*case, W).apply(*assumptions(laws, 1), law.first())
    goal = exists(W, PAIR_RATE, ["conj", body, vanishes(s, e, f, W)])
    concluded = derived.unpack(W, witness(goal, W, law.both(zero)))
    bk.add("conserved_source", concluded.intro(*laws).generalize(*COUPLED))


def develop(b):
    b.include(geo.book())
    b.include(source.book())
    prove_source(b)
    prove_energy(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
