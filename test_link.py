from dataclasses import replace
from pathlib import Path
import subprocess
import sys
import unittest

from developments import sdg, tangent
import link
import theory as th
import wire

ROOT = Path(__file__).resolve().parent


class Linking(unittest.TestCase):
    def test_closed_and_linked(self):
        theory = th.Theory(sdg.sdg())
        book = sdg.book()
        goals = ("product_rule", "KL_cancel")
        plan = link.plan(theory, book, goals)
        self.assertEqual(plan.digest(),
                         "eb8e7aa2fb7cf7113463bdb7fbf12cb23215e553054c9110f5bf70f6da13f53c")
        available = {}
        seen = {}
        for step in plan.steps:
            packet = wire.decode(step.data)
            for name, premise in zip(step.inputs, packet.premises, strict=True):
                if name in plan.axioms:
                    self.assertEqual(seen.setdefault(name, premise), premise)
                else:
                    self.assertEqual(available[name], premise)
            available[step.name] = packet.goal
        self.assertEqual(set(seen), set(plan.axioms))
        for name in goals:
            monolithic, meta = wire.from_theory(theory, th.compile_book(theory, book, name))
            data = wire.encode(monolithic, meta["sorts"])
            self.assertEqual(wire.decode(data).goal, available[name])
        self.assertEqual(len(plan.steps), 11)
        self.assertIn("proof_KL_cancel.in_model F", link.render(plan))

    def test_reuse_rechecks_original_rows(self):
        from prooflib import Book
        inputs = sdg.sdg()
        src = sdg.book()
        target = ["product_rule"]
        report = link.plan(th.Theory(inputs), src, target).digest()
        b = Book(inputs["axioms"])
        b.include(src)
        b.include(sdg.book())
        self.assertEqual(report, link.plan(th.Theory(inputs), b.source(), target).digest())
        changed = sdg.book()
        changed["theorems"][-1]["proof"] = ["truth"]
        with self.assertRaisesRegex(ValueError, "conflicting"):
            b.include(changed)
        with self.assertRaises(ValueError):
            b.include({"theorems": src["theorems"][:1] * 2})
        with self.assertRaises(ValueError):
            b.include(dict(src, axioms={"extra": ["top"]}))
        with self.assertRaises(ValueError):
            b.include({"theorems": [{"name": "KL", "goal": ["top"], "proof": ["truth"]}]})
        # A malformed first occurrence must still fail in the kernel.
        raw = Book(inputs["axioms"])
        raw.include(changed)
        with self.assertRaises(ValueError):
            link.plan(th.Theory(inputs), raw.source(), target)


    def test_module_boundaries(self):
        plan = link.plan(th.Theory(sdg.sdg()), sdg.book(), ["product_rule", "KL_cancel"])
        for packed in (False, True):
            one = link.render(plan, "Full", packed=packed)
            self.assertEqual(link.modules(plan, "Full", packed=packed, budget=len(one)), [("Full", one)])
            whole = [line for line in one.splitlines()
                     if line.startswith(("def ", "noncomputable def ", "theorem "))]
            for budget in (1, len(plan.steps[0].data), 2000):
                parts = link.modules(plan, "Full", packed=packed, budget=budget)
                previous = "backend.Graph" if packed else "metatheory.Link"
                index, split = 0, []
                for name, text in parts:
                    self.assertTrue(text.startswith("import " + previous + "\n"))
                    previous = name
                    count = text.count("def packet")
                    self.assertGreater(count, 0)
                    if count > 1:
                        size = sum(len(s.data) for s in plan.steps[index:index + count])
                        self.assertLessEqual(size, budget)
                    index += count
                    split.extend(line for line in text.splitlines()
                                 if line.startswith(("def ", "noncomputable def ", "theorem ")))
                self.assertEqual(index, len(plan.steps))
                self.assertEqual(parts[-1][0], "Full")
                self.assertEqual(split, whole)
        for invalid in (0, -1, True, "512"):
            with self.assertRaises(ValueError):
                link.modules(plan, budget=invalid)
        with self.assertRaises(ValueError):
            link.modules(replace(plan, steps=()))


    def test_identical_packet_reuse(self):
        t = th.Theory(sdg.sdg())
        p = link.plan(t, sdg.book(), ["KL_cancel"])
        q = link.plan(t, sdg.book(), ["KL_cancel", "product_rule"])
        # Packet names are irrelevant. The full serialized sequent and proof are the key.
        renamed = replace(p, steps=tuple(replace(s, name="row" + str(i))
                                         for i, s in enumerate(p.steps)))
        pred = [("Past", renamed)]
        src = link.modules(q, "Future", packed=True, predecessors=pred)[0][1]
        self.assertIn("import Past\n", src)
        self.assertEqual(src.count(":= Past.packet"), len(p.steps))
        self.assertEqual(src.count("tpWitness%"), len(q.steps) - len(p.steps))
        local = link.render(q, "Future", packed=True)
        def fresh(text):
            return [s for s in text.splitlines()
                    if s.startswith(("def stmt", "def bytes", "def proof_", "theorem "))]
        self.assertEqual(fresh(local), fresh(src))
        miss = replace(p, steps=tuple(replace(s, data=s.data + b"x") for s in p.steps))
        self.assertEqual(link.modules(q, "Future", packed=True,
            predecessors=[("Past", miss)])[0][1], local)
        for bad in ([("Past\\naxiom", p)], [("Future", p)], pred * 2, [("FuturePart0", p)]):
            with self.assertRaises(ValueError):
                link.modules(q, "Future", packed=True, predecessors=bad, budget=1)
        with self.assertRaises(ValueError):
            link.modules(q, "Future", predecessors=pred)

    def test_mismatched_predecessor(self):
        plan = link.plan(th.Theory(sdg.sdg()), sdg.book(), ["KL_cancel"])
        last = plan.steps[-1]
        self.assertEqual(last.inputs, ("mul_zero", "slope_unique"))
        for keys in (last.inputs[::-1], ("KL_cancel", "slope_unique"), ("mul_zero",)):
            bad = replace(last, inputs=keys)
            with self.assertRaises(ValueError):
                link.render(replace(plan, steps=(*plan.steps[:-1], bad)))
        with self.assertRaises(ValueError):
            link.render(plan, "Bad.Name")
        with self.assertRaises(ValueError):
            link.plan(th.Theory(sdg.sdg(False)), sdg.book(), ["KL_cancel"])

    def test_bad_unused_row(self):
        book = sdg.book()
        book["theorems"][-1]["proof"] = ["truth"]
        lemma = book["theorems"][-1]["name"]
        with self.assertRaisesRegex(ValueError, f"^{lemma}: "):
            link.plan(th.Theory(sdg.sdg()), book, ["mul_zero"])

    def test_finite_fan(self):
        plan = link.plan(th.Theory(tangent.tangent()), tangent.book(), ["sum_assoc"])
        self.assertEqual(plan.digest(),
                         "8801b52980656601980050887bca775c5076e9de24f7525a6e9d6a2ad9303279")
        self.assertIn("glue3", plan.axioms)
        self.assertNotIn("glue2", plan.axioms)
        self.assertIn("separate2", plan.axioms)
        self.assertIn("theorem valid_sum_assoc", link.render(plan))

    def test_cli(self):
        folder = ROOT / "examples/theories"
        args = [sys.executable, "-I", "-S", ROOT / "link.py", folder / "idempotent.json",
                folder / "image.json", "image_fixed"]
        for options, expected in (([], '"sha256"'), (["--lean"], "proof_image_fixed")):
            self.assertIn(expected, subprocess.check_output([*args, *options], text=True))
        self.assertNotEqual(subprocess.run([*args, "bad"], capture_output=True).returncode, 0)
