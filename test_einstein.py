"""End-to-end sign checks for the variable cosmological and source terms."""
import unittest

from developments import conservation as c, einstein as en, stress
from developments.koszul import HALF, sub
from gravity.geometry import checked
import link
from prooflib import app, eq, forall, imp
import theory as th
import toposproof as tp


def statement(ctx, assumptions, result):
    for h in reversed(assumptions):
        result = imp(h, result)
    return forall(ctx, result)


class Einstein(unittest.TestCase):
    def test_coefficients(self):
        stress_plan, e = checked("Stress"), checked("Einstein")
        self.assertEqual((len(stress_plan.steps), len(e.steps)), (43, 44))
        self.assertNotIn("two_halves", stress_plan.axioms)
        self.assertIn("two_halves", e.axioms)
        s, e, f, q, F, B, A, z, l, x, U, Y = scope = tuple(n for n, _ in en.TENSOR)
        w, d = "w", "d"
        div = c.divergence(s, e, f, Y, w)
        result = forall([(w, c.V), (d, c.D)], eq(app(l, c.advance(x, d, w)),
                        c.affine(app(l, x), div, d)))
        goal = statement(en.TENSOR, en.einstein_inputs(*scope), result)
        t = th.Theory(en.signature())
        self.assertEqual(tp.elaborate(en.book()["theorems"][-1]["goal"], t.ops),
                         tp.elaborate(goal, t.ops))
        # The object-language field law uses the Ricci tensor plus
        # (Λ - Scal / 2)g with the same order of the two tensor slots.
        v = "v"
        expected = forall(c.vector_vars(x, v, w), eq(c.add(app(A, x, v, w),
            c.mul(sub(app(l, x), c.mul(HALF, app(z, x))), app(B, x, v, w))),
            c.mul(app("c", x), app("S", x, v, w))))
        self.assertEqual(c.field(B, A, z, l, "c", "S"), expected)

    def test_energy_and_variable_coupling(self):
        plan = checked("Conservation")
        self.assertEqual(len(plan.steps), 73)
        names = {s.name for s in plan.steps}
        self.assertTrue({"covariant_pair_exists", "divergence_einstein", "divergence_product",
                         "regular_nilpotent", "variable_coupling", "unit_regular"} <= names)
        t, src = th.Theory(c.signature()), c.book()
        rows = {r["name"]: r for r in src["theorems"]}
        s, e, f, q, F, B, A, z, l, x, k, S, U, W = scope = tuple(n for n, _ in c.COUPLED)
        u, w, d = "u", "w", "d"
        correction = stress.weighted(s, e, f, u, app(S, x), w)
        div = c.mul(app(k, x), c.divergence(s, e, f, W, w))

        def check(name, ctx, assumptions, conclusion):
            goal = statement(ctx, assumptions, conclusion)
            self.assertEqual(tp.elaborate(rows[name]["goal"], t.ops), tp.elaborate(goal, t.ops))

        def gradient(a):
            return forall([(w, c.V), (d, c.D)], eq(app(l, c.advance(x, d, w)),
                c.affine(app(l, x), a, d)))

        hypotheses = c.inputs(*scope)
        check("variable_coupling", c.VARIABLE, (*hypotheses, c.scalar_jet(k, x, u)),
              gradient(c.add(correction, div)))
        flat = (*hypotheses, c.stationary(k, x))
        check("field_balance", c.COUPLED, flat, gradient(div))
        flat = (*flat, c.stationary(l, x))
        check("energy_momentum", c.COUPLED, (*flat, c.unit(app(k, x))), c.vanishes(s, e, f, W))
        check("regular_nilpotent", [(d, c.D)], [c.regular(c.i(d))], eq(c.I, c.O))
        # Drop any hypothesis justifying cancellation from the final step.
        rows["energy_momentum"]["goal"] = statement(c.COUPLED, flat, c.vanishes(s, e, f, W))
        with self.assertRaises(ValueError):
            link.plan(t, src, ["energy_momentum"])

    def test_last_cancellation_over_dual_numbers(self):
        # Only the ring calculation. This is not a model of KL in sets.
        def times(x, y):
            return (x[0] * y[0], x[0] * y[1] + x[1] * y[0])
        kappa, div, zero = (0, 1), (0, 5), (0, 0)
        self.assertNotEqual(kappa, zero)
        self.assertEqual(times(kappa, div), zero)
        self.assertNotEqual(div, zero)


class MeasuredEquation(unittest.TestCase):
    def test_end_to_end(self):
        from developments import equation as eqn
        from developments import balance as g
        from prooflib import exists
        p = checked("Equation")
        self.assertEqual(len(p.steps), 253)
        self.assertEqual(set(p.axioms), {"KL", "covers", "describe", "square_zero",
            "two_halves", "add_assoc", "add_comm", "add_neg", "add_zero", "dist",
            "mul_assoc", "mul_comm", "mul_one"})
        necessary_steps = {"square_transport", "chart_second_bianchi", "chart_curvature",
            "contracted_bianchi", "carried_curvature", "derivative_skew_adjoint",
            "differentiate_ricci", "differentiate_scalar", "ricci_balance_exists",
            "variable_coupling", "divergence_einstein", "covariant_pair_exists", "unit_regular"}
        self.assertTrue(necessary_steps <= {step.name for step in p.steps})
        s, e, f, q, B, F, C, A, z, x, l, k, S = [n for n, _ in eqn.COUPLED]
        W, other = "W", "Vprime"
        laws = [g.linear(s), g.fubini(s), g.frame(s, e, q), g.dual(app(B, x), f, q),
            g.bilinear(B), g.parallel(B, F), g.field_bilinear(F), g.torsion_field(F),
            g.curvature_field(F, C), g.ricci_field(s, C, A), g.scalar_field(s, B, A, z),
            c.field(B, A, z, l, k, S)]
        unique = forall([(other, c.PAIR_RATE)], imp(c.pair_jet(F, S, x, other), eq(other, W)))
        record = ["conj", c.pair_jet(F, S, x, W), unique]
        result = exists(W, c.PAIR_RATE, ["conj", record, c.vanishes(s, e, f, W)])
        t, src = th.Theory(eqn.signature()), eqn.book()
        rows = {r["name"]: r["goal"] for r in src["theorems"]}

        def same(name, scope, hypotheses, conclusion):
            actual = tp.elaborate(rows[name], t.ops)
            goal = statement(scope, hypotheses, conclusion)
            self.assertEqual(actual, tp.elaborate(goal, t.ops))

        same("conserved_source", eqn.COUPLED,
            [*laws, c.stationary(k, x), c.stationary(l, x), c.unit(app(k, x))], result)
        probe = c.pair_jet(F, S, x, W)
        same("constant_source", eqn.SOLUTION, [*laws, probe, c.stationary(k, x)],
             c.law(s, e, f, l, x, k, W))
        same("variable_source", [*eqn.SOLUTION, ("u", c.COV)],
             [*laws, probe, c.scalar_jet(k, x, "u")], c.variable_law(s, e, f, l, x, k, S, W, "u"))
