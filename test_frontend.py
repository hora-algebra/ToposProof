"""Exercise source elaboration and independent replay of the resulting certificates."""
from contextlib import contextmanager
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from frontend.compiler import compile_module
from frontend.syntax import SourceError
import theory as th
import toposproof as tp
import wire


ROOT = Path(__file__).resolve().parent
SAMPLES = ROOT / "examples/source"


@contextmanager
def files(src, imports=None):
    with tempfile.TemporaryDirectory() as tmp:
        entry = Path(tmp) / "Main.tp"
        entry.write_text("module Main\n" + src)
        for name, text in (imports or {}).items():
            (entry.parent / (name + ".tp")).write_text(f"module {name}\n" + text)
        yield entry


def example(text, imports=None, target=None):
    with files(text, imports) as path:
        return compile_module(path, target)


class Language(unittest.TestCase):
    def bad(self, text, problem, imports=None):
        with self.assertRaisesRegex(SourceError, r"\.tp:\d+:\d+: .*" + problem):
            example(text, imports)

    def test_inference(self):
        result = example("""
        sort V
        type Map := V -> V
        op g : Map
        lemma compose : forall u v, u = v => g(u) = g(v)
        by intro a b same exact congr(t => g(t), same) end
        theorem double : forall x y, x = y => g(g(x)) = g(g(y))
        by
          intro x y h
          have inner := compose[x, y](h)
          exact compose[g(x), g(y)](inner)
        end""")
        self.assertEqual(result.assumptions, [])
        self.assertEqual(len(result.certificate["theorems"]), 2)
        tp.replay(result.core)

    def test_connectives(self):
        src = """
        theorem logic : ∀ p q, p ∨ q ⇒ q ∨ p
        by
          intro p q h
          cases h with l { exact right(l) } or r { exact left(r) }
        end
        theorem commute : ∀ p q, (p | q) = (q | p)
        by
          intro p q
          exact iff(logic[p,q], logic[q,p])
        end"""
        self.assertEqual(example(src).assumptions, [])
        example("theorem unit_law : ∀ x : One, x = unit by intro x exact unique end")
        example("theorem boom : ∀ p, false => p by intro p h exact absurd(h) end")
        example("theorem yes : ⊤ ∧ true by exact both(truth,truth) end")

    def test_product_and_lambda(self):
        example("""
        sort V
        op e : V -> V
        lemma proj_one : ∀ x : V, fst((x, unit)) = x by intro x exact proj end
        theorem expand : ∀ p : (V * One), (fst(p),snd(p)) = p by intro p exact eta end""")
        example("""
        sort V
        op e : V -> V
        theorem expand : (λ x ⇒ e(x)) = e
        by ext v exact beta end""")

    def test_local_existence(self):
        result = example("""
        sort V
        op e : V -> V
        axiom idem : ∀ x, e(e(x)) = e(x)
        theorem image : ∀ y, (∃ x, e(x) = y) = (e(y) = y)
        by
          intro y
          exact iff(
            { intro some
              obtain x preimage from some
              exact rewrite(t => e(t) = t, preimage, idem[x]) },
            { intro fixed
              exact witness(y, fixed) })
        end""")
        self.assertEqual(result.assumptions, ["Main.idem"])
        tp.replay(result.core)

    def test_term_shifts(self):
        example("""
        sort V
        def keep (x : V) : V -> V := fun y => x
        theorem outer : ∀ y z : V, keep(y,z) = y
        by intro y z exact beta end""")
        example("""
        sort V
        op p : V -> Prop
        theorem outer : ∀ y, p(y) => ∀ z : V, p(y)
        by intro y h z exact h end""")
        self.bad("""
        sort V
        def keep (x : V) : V -> V := fun y => x
        theorem captured : ∀ y z : V, keep(y,z) = z
        by intro y z exact beta end""", "beta")
        self.bad("lemma escape : ∀ p : Prop, (∃ x : Prop, x) ⇒ p "
                 "by intro p h obtain a ha from h exact ha end", "proof gives")

    def test_locations(self):
        with files("sort V\nop g : V -> V\nlemma bad : ∀ x, g(x) = x\nby\n  intro x\n  exact refl\nend") as path:
            with self.assertRaisesRegex(SourceError, r"Main\.tp:7:9: reflexivity"):
                compile_module(path)
        self.bad("theorem no : @ by exact truth end", "unexpected character")
        self.bad("theorem no : true by exact truth", "expected 'end'")
        self.bad("sort X\nsort X\ntheorem no : true by exact truth end", "duplicate declaration")

    def test_ambiguous_or_impossible_type(self):
        self.bad("lemma x : forall a, a = a by intro a exact refl end", "cannot infer")
        self.bad("lemma x : forall a, a(a) = a by intro a exact refl end", "infinite type")
        self.bad("sort V\nop x : V\nlemma p : x = true by exact refl end", "type mismatch")
        self.bad("sort V\nlemma p : V by exact truth end", "expected op or def")
        self.bad("lemma p : true = false = true by exact refl end", "parenthesize")
        self.bad("type A := A\ntheorem p : true by exact truth end", "not been defined")

    def test_shadow_and_escape(self):
        self.bad("lemma a : ∀ x : One, ∀ x : One, true by intro y z exact truth end", "shadow")
        self.bad("lemma a : ∀ x y : One, x = y by intro x x exact unique end", "shadow")
        self.bad("op g : One\nlemma a : ∀ x : One, x = g by intro g exact refl end", "shadow")
        self.bad("lemma a : true ⇒ true ⇒ true by intro h h exact h end", "shadow")
        self.bad("lemma a : ∀ x : One, x = x by intro y exact h end", "undeclared name")
        self.bad("lemma a : ∀ x : One, x = x by intro y exact congr(y => y, h) end",
                 "undeclared name")

    def test_qualified_name_identity(self):
        module = "sort V\nop c : V\nop p : Prop\naxiom law : p"
        imports = {"A": module, "B": module}
        pre = "import A\nimport B\n"
        self.bad(pre + "theorem t : A.p by exact B.law end", "proof gives B.p", imports)
        self.bad(pre + "theorem t : A.c = B.c by exact refl end", "type mismatch", imports)
        self.bad(pre + "open A\nopen B\ntheorem t : p by exact law end", "ambiguous", imports)
        result = example(pre + "theorem t : A.p by exact A.law end", imports)
        self.assertEqual(result.assumptions, ["A.law"])
        self.assertEqual(len(result.spec["sorts"]), 2)
        self.bad("import A\ntheorem t : A.p by exact B.law end", "is not imported", imports)

    def test_dependency_boundaries(self):
        self.bad("import A\ntheorem t : true by exact truth end", "cycle",
                 {"A": "import Main"})
        self.bad("import A\nimport B\ntheorem t : true by exact truth end", "not imported",
                 {"A": "axiom k : true", "B": "lemma bad : true by exact A.k end"})
        self.bad("import A\ntheorem t : true by exact truth end", "regular .tp")
        self.bad("theorem t : true by exact later end\naxiom later : true", "forward")
        self.bad("def loop : Prop := loop\ntheorem t : true by exact truth end", "not available")
        self.bad("lemma bad : false by exact truth end\ntheorem good : true by exact truth end",
                 "proof gives")
        self.bad("axiom x : true", "no theorem")
        with files("theorem t : true by exact truth end") as path:
            path.write_text("module Different\ntheorem t : true by exact truth end")
            with self.assertRaisesRegex(SourceError, "match the file"):
                compile_module(path)

    def test_classical_principle_is_explicit(self):
        goal = "∀ p : Prop, p ∨ (p ⇒ false)"
        proof = f"theorem decide : {goal} by exact em end"
        self.bad(proof, "undeclared name")
        result = example(f"axiom em : {goal}\n" + proof)
        self.assertEqual(result.assumptions, ["Main.em"])
        changed = deepcopy(result.certificate)
        changed["assumptions"] = {}
        with self.assertRaisesRegex(ValueError, "assumption mismatch"):
            th.verify(result.theory, changed)

    def test_independent_proof_and_goal_mutations(self):
        ok = "lemma test : ∀ p : Prop, p ⇒ p by intro p h exact h end"
        tp.replay(example(ok).core)
        self.bad(ok.replace("exact h", "exact truth"), "proof gives")
        self.bad(ok.replace("⇒ p", "⇒ false"), "proof gives")
        cert = example(ok).core
        for field, change in [("proof", ["truth"]), ("goal", ["top"])]:
            with self.assertRaises(ValueError):
                tp.replay({**cert, field: change})

    def test_replay_in_another_process(self):
        with tempfile.TemporaryDirectory() as temp:
            def run(name, *args):
                return subprocess.run([sys.executable, "-I", "-S", "-B", ROOT / name, *args],
                                      stdout=subprocess.PIPE, cwd=temp, check=True).stdout
            src = SAMPLES / "Split.tp"
            cert = Path(temp) / "split.cert"
            cert.write_bytes(run("tp.py", "build", src))
            self.assertTrue(run("toposproof.py", "check", cert).startswith(b"accepted "))
            self.assertEqual(run("tp.py", "build", src, "--emit", "wire"), compile_module(src).binary())
            spec = Path(temp) / "split.spec"
            spec.write_bytes(run("tp.py", "build", src, "--emit", "theory"))
            cert.write_bytes(run("tp.py", "build", src, "--emit", "certificate"))
            check = json.loads(run("theory.py", "check", spec, cert))
            self.assertEqual(check["theorem"], compile_module(src).target)


class Examples(unittest.TestCase):
    def compare(self, name, spec, book, expected, ax, length, digest):
        result = compile_module(SAMPLES / (name + ".tp"))
        self.assertEqual(result.labels[result.target], name + "." + expected)
        self.assertEqual(set(result.assumptions), set(ax.split()))
        # The legacy books have just one namespace. Forget the module prefixes
        # only after checking injectivity on the names used in this comparison.
        def local(key):
            return result.labels[key].split(".")[1]

        ops = tuple(map(local, result.theory.ops))
        self.assertEqual(len(ops), len(set(ops)))
        self.assertEqual(len(set(map(local, result.theory.sorts))), len(result.theory.sorts))

        def unqualify(t):
            if not isinstance(t, list):
                return t
            if t[0] == "atom":
                return ["atom", local(t[1])]
            return [unqualify(x) for x in t]

        original = next(t["goal"] for t in book["theorems"] if t["name"] == expected)
        self.assertEqual(unqualify(result.report["goal"]), tp.elaborate(original, ops))
        for op, ty in zip(ops, result.theory.ctx, strict=True):
            self.assertEqual(unqualify(ty), spec["operations"][op])
        for key, assumption in result.certificate["assumptions"].items():
            self.assertEqual(unqualify(assumption), tp.elaborate(spec["axioms"][local(key)], ops))
        data = result.binary()
        self.assertEqual((len(data), sha256(data).hexdigest()), (length, digest))
        wire.decode(data).validate()
        tp.replay(result.core)

    def test_disk(self):
        from developments import sdg
        self.compare("Disk", sdg.sdg(), sdg.book(), "KL_cancel",
                     "Disk.KL Ring.add_assoc Ring.add_neg Ring.add_zero Ring.dist", 2106,
                     "558dab6b87073638e3d94b4fee522d62132182f90af02dee0b9aba538eb1da7c")
        selected = compile_module(SAMPLES / "Disk.tp", "separate")
        self.assertEqual(selected.assumptions, ["Disk.KL"])
        self.assertNotIn("Ring.mul_zero",
                         [selected.labels[r["name"]] for r in selected.certificate["theorems"]])

    def test_split(self):
        from developments import splitting
        spec, book = splitting.small(), splitting.book()
        self.compare("Split", spec, book, "split",
                     "Split.add_sub Split.sub_add Split.sub_self Split.v_zero", 1053,
                     "f0354e6d6c1b21a20079e94ae70d9a150be459f8984c114e096241046977a3f3")
        theory = th.Theory(spec)
        old, meta = wire.from_theory(theory, th.compile_book(theory, book))
        new = compile_module(SAMPLES / "Split.tp").binary()
        self.assertEqual(wire.decode(wire.encode(old, meta["sorts"])).statement(),
                         wire.decode(new).statement())

    def test_curvature(self):
        from developments import observed
        self.compare("Curvature", observed.signature(), observed.book(), "tensor_forced",
                     "Disk.KL Ring.mul_assoc", 8028,
                     "ddf43f0be03c1762c90d80a15f438863b5398fc9d7b7486e19ec24e6d0493ccd")

    def test_distinct_import_paths(self):
        r = example("import A_B\nimport A\nlemma t : true & true by exact both(A_B.C, A.B_C) end",
                    {"A_B": "axiom C : true", "A": "axiom B_C : true"})
        self.assertEqual(set(r.assumptions), {"A_B.C", "A.B_C"})

    def test_missing_kl_is_detected(self):
        with tempfile.TemporaryDirectory() as d:
            for name in ("Disk.tp", "Ring.tp"):
                source = (SAMPLES / name).read_text()
                if name == "Disk.tp":
                    source = source[:source.index("axiom KL")] + source[source.index("lemma slope_unique"):]
                (Path(d) / name).write_text(source)
            with self.assertRaisesRegex(SourceError, "undeclared name 'KL'"):
                compile_module(Path(d) / "Disk.tp")
