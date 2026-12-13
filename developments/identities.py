"""From the transport law alone to the differential Bianchi identity."""
import argparse
import json

from prooflib import Book, app, beta, eq, exists, forall, hyp, imp, lam, subst, witness
from . import cyclic, second, variation, vectors
from .bianchi import torsion_field
from .connection import FIELD, along, field_bilinear
from .jets import beta_args, signature
from .koszul import V, ext
from .metric import vector_vars
from .observed import measures
from .second import ARGS, covariant
from .tensorial import computed
from .transport import observed
from .variation import NEXT, SCOPE, TENSOR, abstract, calculated, curvature_field, field_jet

FIELDS = (("F", FIELD), ("C", TENSOR))
DERIVATIVE = (*FIELDS, ("Y", NEXT), ("T", NEXT))


def correction(F, C, Y, T):
    return forall(vector_vars("x"), covariant(*(app(K, "x") for K in (F, C, Y, T))))


def covariant_field(F, C, T):
    return exists("Y", NEXT, ["conj", field_jet(C, "Y", 3), correction(F, C, "Y", T)])


def unique(T, typ, W, predicate):
    only = forall([(W, typ)], imp(predicate(W), eq(W, T)))
    return exists(T, typ, ["conj", predicate(T), only])


def prove_curvature(bk):
    F, C, P, x, a, b, r = "F", "C", "P", "x", "a", "b", "r"
    G, N = app(F, x), app(P, x)
    valid, jet = field_bilinear(F), field_jet(F, P, 2)
    result = lam(x, V, computed(G, N))
    def observation(z):
        return measures(G, along(F, x), z)

    local = bk["field_bilinear"].at(F, x).apply(hyp(1, valid))
    first = bk["jet_along"].at(F, P, x).apply(hyp(0, jet))
    witness_at = bk["curvature_measured"].at(G, N, along(F, x)).apply(first,
        bk["shift_direction"].at(along(F, x)).apply(local),
        bk["shift_vector"].at(along(F, x)).apply(local))
    point = beta_args(computed(G, N), a, b, r).symm().transport(
        lambda z: observed(G, along(F, x), a, b, "c", r, z),
        witness_at.at(a, b, "c", r))
    verified = beta(result, x).symm().transport(observation,
        point.generalize(*vector_vars(a, b, "c", r)))
    all_points = bk.add("field_observation", verified.generalize((x, V)).intro(
        valid, jet).generalize(*SCOPE[:2]))

    given = bk["curvature_coefficients"].at(F, P, C).apply(
        hyp(2, valid), hyp(1, jet), hyp(0, curvature_field(F, C)))
    value = given.at(x, a, b, r).then(beta_args(result, x, a, b, r).symm())
    for v in (r, b, a, x):
        value = ext(v, value)
    only = bk.add("field_formula", value.intro(valid, jet, curvature_field(F, C)).generalize(
        *SCOPE[:2], ("C", TENSOR)))
    found = all_points.at(F, P).apply(hyp(1, valid), hyp(0, jet))
    agree = only.at(F, P, "W").apply(hyp(2, valid), hyp(1, jet),
                                       hyp(0, curvature_field(F, "W")))
    answer = found.both(agree.intro(curvature_field(F, "W")).generalize(("W", TENSOR)))
    goal = unique(C, TENSOR, "W", lambda z: curvature_field(F, z))
    jet_exists = bk["connection_derivative_exists"].at(F)
    bk.add("unique_curvature_field", jet_exists.unpack(P, witness(
        goal, result, answer)).intro(valid).generalize((F, FIELD)))


def prove_covariant(bk):
    F, C, Y, T, W, x = "F", "C", "Y", "T", "W", "x"
    args = ((x, V), *ARGS)
    xs = [v for v, _ in args]
    local = covariant(app(F, x), app(C, x), app(Y, x), app(T, x))
    for _ in ARGS:
        local = local[3]
    result = abstract(args, local[2])
    value = beta_args(result, *xs).generalize(*args)
    found = witness(exists(T, NEXT, correction(F, C, Y, T)), result, value)
    exists_at = bk.add("correction_exists", found.generalize(*DERIVATIVE[:-1]))

    left, right = correction(F, C, Y, T), correction(F, C, Y, W)
    same = hyp(0, right).at(*xs).then(hyp(1, left).at(*xs).symm())
    for v in reversed(xs):
        same = ext(v, same)
    only = bk.add("correction_unique", same.intro(left, right).generalize(*DERIVATIVE, (W, NEXT)))

    h, g = covariant_field(F, C, T), covariant_field(F, C, W)
    data = hyp(0, g[3])
    change = hyp(1, subst(h[3], Y, "Z"))
    same = bk["tensor_derivative_unique"].at(C, "Z", Y).apply(change.first(), data.first())
    agree = only.at(F, C, "Z", T, W).apply(change.second(),
        same.transport(lambda z: correction(F, C, z, W), data.second()))
    answer = hyp(1, h).unpack("Z", hyp(1, g).unpack(Y, agree))
    fixed = bk.add("covariant_unique", answer.intro(h, g).generalize(*FIELDS, (T, NEXT), (W, NEXT)))

    jet = bk["tensor_derivative_exists"].at(C)
    calculated_at = exists_at.at(F, C, Y)
    both = hyp(1, jet.goal[3]).both(hyp(0, calculated_at.goal[3]))
    candidate = witness(h, Y, both)
    construct = witness(exists(T, NEXT, h), T, candidate)
    total = bk.add("covariant_exists", jet.unpack(Y, calculated_at.unpack(
        T, construct)).generalize(*FIELDS))
    uniqueness = fixed.at(F, C, T, W).apply(hyp(1, h), hyp(0, g)).intro(g).generalize((W, NEXT))
    goal = unique(T, NEXT, W, lambda z: covariant_field(F, C, z))
    answer = total.at(F, C).unpack(T, witness(goal, T, hyp(0, h).both(uniqueness)))
    bk.add("unique_covariant_field", answer.generalize(*FIELDS))


def prove_chart(bk):
    F, P, Z, C, Y, T, x = "F", "P", "Z", "C", "Y", "T", "x"
    field, tf = field_bilinear(F), torsion_field(F)
    first, second_jet = field_jet(F, P, 2), field_jet(P, Z, 3)
    obs, spec = curvature_field(F, C), calculated(F, P, C)
    rate, output = field_jet(C, Y, 3), correction(F, C, Y, T)
    scope = (*SCOPE, *DERIVATIVE[1:])
    hx = bk["hessian_symmetric"].at(F, P, Z).apply(hyp(4, first), hyp(3, second_jet)).at(x)
    dx = bk["curvature_derivative"].at(F, P, Z, C, Y).apply(
        hyp(6, field), hyp(4, first), hyp(3, second_jet), hyp(2, spec), hyp(1, rate)).at(x)
    data = (app(F, x), app(P, x), app(C, x), app(Z, x), app(Y, x), app(T, x))
    common = (hyp(6, field).at(x), hyp(2, spec).at(x), dx, hyp(0, output).at(x))
    negative = bk["covariant_skew"].at(*data).apply(*common)
    cyclic_at = bk["second_bianchi"].at(*data).apply(hyp(5, tf).at(x), hx, *common)
    both = bk.add("second_from_fields", negative.both(cyclic_at).generalize((x, V)).intro(
        field, tf, first, second_jet, spec, rate, output).generalize(*scope))

    # Existential elimination leaves only geometry in the statement.
    given = covariant_field(F, C, T)
    k = bk["connection_derivative_exists"].at(F)
    z = bk["tensor_derivative_exists"].at(P)
    formula = bk["curvature_coefficients"].at(F, P, C).apply(
        hyp(6, field), hyp(2, first), hyp(4, obs))
    info = hyp(0, given[3])
    identity = both.at(F, P, Z, C, Y, T).apply(hyp(6, field), hyp(5, tf),
        hyp(2, first), hyp(1, second_jet), formula, info.first(), info.second())
    result = k.unpack(P, z.unpack(Z, hyp(2, given).unpack(Y, identity)))
    bk.add("chart_second_bianchi", result.intro(field, tf, obs, given).generalize(
        *FIELDS, (T, NEXT)))


def develop(b):
    variation.develop(b)
    vectors.develop(b)
    cyclic.prove_cycles(b)
    cyclic.prove_split(b)
    second.prove_covariant(b)
    second.prove_identity(b)
    prove_curvature(b)
    prove_covariant(b)
    prove_chart(b)


def book():
    b = Book(signature()["axioms"])
    develop(b)
    return b.source()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", choices=["theory", "book"])
    print(json.dumps(book() if parser.parse_args().output == "book" else signature()))
