"""Check the ingredients of the laws read on a product of sheaves."""
from pathlib import Path
import unittest

from comparison import relative
from developments import connection, conservation, directions, holonomy
from developments.metric import vector_vars
from developments.rates import scalar
from prooflib import app, forall, subst


class Relative(unittest.TestCase):
    def test_terms(self):
        root = Path(__file__).resolve().parent
        self.assertEqual(relative.render(), (root / "comparison/RelativeTerms.lean").read_text())
        terms = {k: body for k, _, body in relative.terms()}
        self.assertEqual(terms["along"], connection.along("F", "x"))
        self.assertEqual(terms["symmetric"], directions.torsion_free("G"))
        self.assertEqual(terms["scalar"], scalar("s", "q", "A", "z"))

    def test_edge(self):
        terms = {k: body for k, _, body in relative.terms()}
        law = subst(terms["parallel"], "q", app("B", "x"))
        law = subst(law, "G", app("F", "x"))
        self.assertEqual(forall(vector_vars("x"), law), holonomy.parallel("B", "F"))
        self.assertNotEqual(terms["along"], ["lam", "a", connection.V,
            ["lam", "d", connection.D, app("F", "x")]])

    def test_composition(self):
        terms = {k: body for k, _, body in relative.terms()}
        law = terms["equation"]
        for t in ("q", "A", "z", "l", "k", "S"):
            law = subst(law, t, app(t, "x"))
        actual = forall(vector_vars("x"), law)
        self.assertEqual(actual, conservation.field("q", "A", "z", "l", "k", "S"))
        self.assertNotEqual(actual, conservation.field("q", "A", "z", "k", "l", "S"))
