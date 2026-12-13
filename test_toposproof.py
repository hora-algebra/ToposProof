import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import toposproof as tp

ROOT = Path(__file__).resolve().parent
A = ["atom", "A"]
T, F = ["top"], ["bot"]
Z, S = ["var", 0], ["var", 1]
H = ["hyp", 0]


class Replay(unittest.TestCase):
    def cli(self, command, path, expected=0):
        result = subprocess.run([sys.executable, "-I", "-S", str(ROOT / "toposproof.py"),
                                 command, str(path)], env={"PATH": ""}, capture_output=True,
                                text=True, cwd=path.parent)
        self.assertEqual(result.returncode, expected, result.stderr)
        if expected:
            self.assertIn("rejected:", result.stderr)
        return result.stdout

    def test_roundtrip(self):
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "cert.json"
            for example in ("capture", "existence", "symmetry", "idempotent"):
                path = ROOT / "examples" / (example + ".json")
                cert.write_text(self.cli("compile", path))
                goal = json.loads(cert.read_text())["goal"]
                self.assertEqual(self.cli("check", cert), "accepted " + json.dumps(goal) + "\n")
                if example == "capture":
                    self.assertEqual(goal[2][2][2][2], ["var", 2])
                    goal[2][2][2][2] = S
                    broken = json.loads(cert.read_text())
                    broken["goal"] = goal
                    cert.write_text(json.dumps(broken))
                    self.cli("check", cert, 1)

    def test_malformed(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bad"
            for bad in ("{", '{"x":1,"x":2}', "[]", "null",
                        '{"format":"v2","goal":["top"],"proof":["truth"]}'):
                path.write_text(bad)
                self.cli("check", path, 1)

    def test_reject(self):
        excluded = ["all", "Prop", ["disj", Z, ["imp", Z, F]]]
        for goal, proof in [
            (F, ["truth"]), (T, H), (["imp", T, F], ["intro", H]),
            (["imp", T, T], ["intro", ["hyp", False]]),
            (["eq", Z, Z], ["refl"]), (["all", A, S], ["gen", H]),
            (["eq", T, ["unit"]], ["refl"]), (T, ["truth", 1]),
            (excluded, ["gen", ["left", H]]), (excluded, ["em"]),
            (["ex", A, T], ["witness", Z, ["truth"]]),
            # Two variables of the same type. A leaked witness would prove any P(y).
            (["all", ["arr", A, "Prop"], ["all", A,
              ["imp", ["ex", A, ["app", ["var", 2], Z]], ["app", S, Z]]]],
             ["gen", ["gen", ["intro", ["unpack",
               ["ex", A, ["app", ["var", 2], Z]], H, H]]]]),
            (["all", "Prop", ["imp", Z, ["all", "Prop", Z]]],
             ["gen", ["intro", ["gen", H]]]),
        ]:
            with self.subTest(goal=goal, proof=proof), self.assertRaises(ValueError):
                tp.check(goal, proof)

    def test_rules(self):
        pair = ["pair", T, F]
        fun = ["lam", "Prop", Z]
        for goal, proof in [
            (["eq", ["fst", pair], T], ["proj"]),
            (["eq", ["pair", ["fst", pair], ["snd", pair]], pair], ["eta"]),
            (["eq", ["unit"], ["unit"]], ["unique"]),
            (["eq", fun, fun], ["ext", ["refl"]]),
            (["eq", T, T], ["iff", ["intro", H], ["intro", H]]),
            (["imp", F, T], ["intro", ["absurd", H]]),
            (T, ["mp", T, ["intro", H], ["truth"]]),
            (T, ["inst", ["all", "Prop", T], F, ["gen", ["truth"]]]),
            (T, ["cases", ["disj", T, T], ["right", ["truth"]], H, H]),
            (["disj", T, F], ["left", ["truth"]]),
            (T, ["first", T, ["both", ["truth"], ["truth"]]]),
            (T, ["second", T, ["both", ["truth"], ["truth"]]]),
        ]:
            tp.check(goal, proof)
