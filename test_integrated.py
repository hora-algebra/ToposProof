"""The integrated replay must never report an absent stage or altered source as a success."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from release.integrated import EXIT, Runner, STAGES, cross_check, deviations, export, files
from release.integrated import layout, overall, unittest_rows
from release.inventory import Contract

PINS = json.loads((Path(__file__).resolve().parent / "release/toolchains.json").read_text())


class Integrated(unittest.TestCase):
    def test_status(self):
        done = dict.fromkeys(STAGES, "PASS")
        self.assertEqual(EXIT[overall(done)], 0)
        for result in ("MISSING rocq", "NOT RUN requires contracts", "INTERRUPTED", "", "pass"):
            self.assertEqual(overall({**done, "rocq": result}), "INCOMPLETE")
        self.assertEqual(overall({**done, "agda": "MISSING agda", "rocq": "FAIL exit 1"}), "FAIL")
        self.assertEqual(overall({}), "INCOMPLETE")
        self.assertTrue(EXIT["FAIL"] and EXIT["INCOMPLETE"])

    def test_missing_tool(self):
        with tempfile.TemporaryDirectory() as tmp:
            runner = Runner(Path(tmp), Path(tmp), ["contracts", "agda", "rocq"], {}, 1)
            runner.execute = lambda name: self.fail("started " + name)
            results = {k: r for k, (r, _) in runner.run().items()}
        self.assertEqual(results["rocq"], "MISSING rocq")
        self.assertEqual(results["contracts"], "MISSING lean")
        self.assertEqual(overall(results), "INCOMPLETE")

    def test_failed_requirement(self):
        with tempfile.TemporaryDirectory() as tmp:
            tools = {"lean": "", "leanchecker": "", "agda": ""}
            runner = Runner(Path(tmp), Path(tmp), ["contracts", "metatheory", "agda"], tools, 2)
            started = []
            runner.execute = lambda name: started.append(name) or "FAIL exit 1"
            results = {k: r for k, (r, _) in runner.run().items()}
        self.assertEqual(started, ["contracts"])
        self.assertEqual(results["agda"], "NOT RUN requires metatheory")
        self.assertEqual(overall(results), "FAIL")

    def test_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report"
            report.mkdir()
            runner = Runner(Path(tmp), Path(tmp), [], {}, 1)
            path = report / "smooth.json"
            for complete, modules, good in ((True, [["M", "0", {}]], True), (True, [], False),
                                            (False, [["M", "0", {}]], False)):
                path.write_text(json.dumps(dict(complete=complete, modules=modules)))
                self.assertIs(runner.evidence("smooth"), good)
            path.write_text(json.dumps(dict(complete=True, modules=[])))
            path.rename(report / "contracts.json")
            self.assertFalse(runner.evidence("contracts"))

    def test_versions(self):
        tools = {"python": "CPython " + PINS["CPython"], "lean": PINS["Lean"].replace("x86_64", "arm64"),
                 "agda": PINS["Agda"], "rocq": PINS["Rocq"] + "\n" + PINS["RocqOCaml"]}
        self.assertEqual(deviations(tools, PINS), [])
        for key, value in (("python", "CPython 3.0.0"), ("agda", "Agda version 2.8.0"),
                           ("lean", PINS["Lean"].replace("commit 0", "commit 1")),
                           ("rocq", PINS["Rocq"] + "\ncompiled with OCaml 5.0.0")):
            [row] = deviations({**tools, key: value}, PINS)
            self.assertTrue(row.startswith(key))

    def test_export(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()

            def git(*args):
                subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@localhost",
                                "-c", "commit.gpgsign=false", "-C", repo, *args],
                               check=True, capture_output=True)

            git("init")
            (repo / "a").mkdir()
            (repo / "a/b.txt").write_bytes(b"committed\n")
            git("add", ".")
            git("commit", "-m", "x")
            # Neither an edit nor an untracked file can enter the export.
            (repo / "a/b.txt").write_bytes(b"edited\n")
            (repo / "c.txt").write_bytes(b"untracked\n")
            commit, _ = export(repo, "HEAD", Path(tmp) / "one")
            self.assertEqual(len(commit), 40)
            self.assertEqual((Path(tmp) / "one/a/b.txt").read_bytes(), b"committed\n")
            self.assertEqual(list(files(Path(tmp) / "one")), ["a/b.txt"])
            # An archive attribute that omits a file is detected.
            (repo / ".gitattributes").write_text("a/b.txt export-ignore\n")
            git("add", ".gitattributes")
            git("commit", "-m", "y")
            with self.assertRaisesRegex(ValueError, "file list"):
                export(repo, "HEAD", Path(tmp) / "two")

    def test_generated_audit(self):
        def entry(*axioms):
            return Contract("thm", "export", "a" * 64, axioms)

        modules = [("M", "0" * 64, {"T.x": "propext,\n Classical.choice"})]
        good = {("M", "T.x"): entry("Classical.choice", "propext"), ("M", "T.y"): entry()}
        cross_check(modules, good)
        for bad, reason in (({("M", "T.y"): entry()}, "no compiled declaration"),
                            ({("M", "T.x"): entry("propext")}, "axioms disagree"),
                            ({**good, ("N", "z"): entry()}, "modules differ")):
            with self.assertRaisesRegex(ValueError, reason):
                cross_check(modules, bad)

    def test_unittest_log(self):
        log = ("test_a (m.C.test_a) ... ok\ntest_b (m.C.test_b)\nA description. ... ok\n\n"
               "-----\nRan 2 tests in 0.1s\n\nOK\n")
        self.assertEqual(unittest_rows(log), (2, ["m.C.test_a ok", "m.C.test_b ok"]))
        self.assertEqual(unittest_rows(log.replace("\nOK\n", "\nFAILED (failures=1)\n")), (0, []))

    def test_layout(self):
        data = {"a": "x", "b": ["one", "two"], "c": {"d": 1}, "e": []}
        self.assertEqual(json.loads(layout(data)), data)
        self.assertIn('\n  "one",\n', layout(data))


if __name__ == "__main__":
    unittest.main()
