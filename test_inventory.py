"""The independent declaration inventory must fail closed."""
from pathlib import Path
import tempfile
import unittest

from release.inventory import Contract, compare, decode, fixed_contracts, read, render


class Inventory(unittest.TestCase):
    def test_contracts(self):
        contracts = fixed_contracts()
        sound = contracts["metatheory.Soundness", "ToposProof.Deriv.sound"]
        self.assertEqual(sound.axioms, ("Quot.sound", "propext"))
        self.assertEqual(sound.kind, "thm")
        self.assertEqual({m.split(".")[0] for m, _ in contracts},
                         {"metatheory", "comparison", "representation", "gravity", "GR"})

    def test_same_count(self):
        old = Contract("thm", "export", "a"*64, ())
        key = ("M", "original")
        spec = {key: old}
        for err, bad in (
            ("missing", {("M", "another"): old}),
            ("statement", {key: Contract("thm", "export", "b"*64, ())}),
            ("axiom set", {key: Contract("thm", "export", "a"*64, ("propext",))}),
            ("kind", {key: Contract("def", "export", "a"*64, ())}),
        ):
            with self.assertRaisesRegex(ValueError, err):
                compare(spec, bad)
        with self.assertRaisesRegex(ValueError, "unexpected"):
            compare(spec, {**spec, ("M", "extra"): old})

    def test_invalid(self):
        with self.assertRaisesRegex(ValueError, "axiom set"):
            Contract("thm", "export", "a"*64, ("sorryAx",))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "types"
            path.write_text('["M","t","thm",true,false,[],[]]\n')
            entries = decode(path)
            out = render(entries)
            path.write_text(out)
            compare(entries, read(path))
            path.write_text(out + out.splitlines(keepends=True)[1])
            with self.assertRaisesRegex(ValueError, "duplicate"):
                read(path)
            path.write_text('["M","t","def",true,true,[],[]]\n')
            with self.assertRaisesRegex(ValueError, "unsafe"):
                decode(path)
