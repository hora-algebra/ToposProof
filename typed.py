"""Produce a typed Lean witness for TPW/1, sharing contexts and syntax trees."""
import argparse
from pathlib import Path
import re
import sys

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
import toposproof as tp
import wire


class Writer:
    def __init__(self):
        self.lines = []
        self.defs = {}
        self.seen = {}

    def name(self, prefix, ty, rhs):
        key = prefix, ty, rhs
        if key not in self.defs:
            name = prefix + str(len(self.defs))
            self.lines.append(f"def {name} : {ty} := {rhs}")
            self.defs[key] = name
        return self.defs[key]

    def ctx(self, g):
        return self.name("c", "Ctx", "[" + ", ".join(wire.lean_ty(a) for a in g) + "]")

    def term(self, t, g):
        c = self.ctx(g)
        key = (c, repr(t))
        if key in self.seen:
            return self.seen[key]
        a = tp.infer(t, g)
        op, *xs = t
        if op in tp.BIND:
            body = self.term(xs[1], [xs[0]] + g)
            rhs = f".bind (.{op} (a := {wire.lean_ty(xs[0])})) {body}"
        elif op == "var" or not xs:
            rhs = wire.lean_term(t)
        else:
            tag = "un" if len(xs) == 1 else "bin"
            rhs = f".{tag} .{op} " + " ".join(self.term(x, g) for x in xs)
        result = self.name("t", "Tm " + c + " " + wire.lean_ty(a), rhs)
        self.seen[key] = result
        return result

    def proof(self, p, goal, g, h):
        c, expected = self.ctx(g), self.term(goal, g)
        op, *xs = p
        rule = op
        args = []

        def at(t):
            return self.term(t, g)

        def prove(d, f, a=None, extra=None):
            new, stack = g, h
            if a is not None:
                new = [a] + g
                stack = self.name("h", "Hyps " + self.ctx(new), f"shift {wire.lean_ty(a)} {h}")
            if extra is not None:
                stack = self.name("h", "Hyps " + self.ctx(new), self.term(extra, new) + " :: " + stack)
            return self.proof(d, f, new, stack)

        if op == "hyp":
            args = [str(xs[0]), "rfl"]
        elif op == "absurd":
            args = [prove(xs[0], ["bot"])]
        elif op == "intro":
            args = [prove(xs[0], goal[2], extra=goal[1])]
        elif op == "mp":
            q, d, e = xs
            args = [prove(d, ["imp", q, goal]), prove(e, q)]
        elif op == "both":
            args = [prove(xs[0], goal[1]), prove(xs[1], goal[2])]
        elif op == "first":
            args = [prove(xs[1], ["conj", goal, xs[0]])]
        elif op == "second":
            args = [prove(xs[1], ["conj", xs[0], goal])]
        elif op in ("left", "right"):
            args = [prove(xs[0], goal[2 if op == "right" else 1])]
        elif op == "cases":
            q, d, l, r = xs
            args = [prove(d, q), prove(l, goal, extra=q[1]), prove(r, goal, extra=q[2])]
        elif op == "gen":
            args = [prove(xs[0], goal[2], goal[1])]
        elif op == "inst":
            q, x, d = xs
            args = [f"(p := {self.term(q[2], [q[1]] + g)})", at(x), prove(d, q)]
        elif op == "witness":
            x, d = xs
            args = [at(x), prove(d, tp.replace(goal[2], x))]
        elif op == "unpack":
            q, d, e = xs
            args = [prove(d, q), prove(e, tp.replace(goal), q[1], q[2])]
        elif op == "rewrite":
            x, y, f, d, e = xs
            args = [f"(x := {at(x)})", f"(y := {at(y)})", self.term(f, [tp.infer(x, g)] + g),
                    prove(d, ["eq", x, y]), prove(e, tp.replace(f, x))]
        elif op == "proj":
            rule = "projL" if goal[1][0] == "fst" else "projR"
        elif op == "ext":
            def fresh(x):
                return ["app", tp.replace(x), ["var", 0]]
            args = [prove(xs[0], ["eq", fresh(goal[1]), fresh(goal[2])], tp.infer(goal[1], g)[1])]
        elif op == "iff":
            x, y = goal[1:]
            args = [prove(xs[0], ["imp", x, y]), prove(xs[1], ["imp", y, x])]
        elif op not in ("truth", "refl", "beta", "eta", "unique"):
            raise ValueError("unsupported rule")
        rhs = " ".join(["Deriv." + rule, f"(H := {h})", *args])
        return self.name("d", f"Deriv {h} {expected}", rhs)

    def render(self, data, namespace):
        tp.require(re.fullmatch("[A-Z][A-Za-z0-9]*", namespace), "invalid namespace")
        pkt = wire.decode(data)
        g = pkt.context
        c = self.ctx(g)
        h = self.name("h", "Hyps " + c, "[" + ", ".join(self.term(p, g) for p in pkt.premises) + "]")
        q = self.term(pkt.goal, g)
        d = self.proof(pkt.proof, pkt.goal, g, h)
        hints = ", ".join(f"({wire.lean_ty(a)}, {wire.lean_ty(b)})"
                          for a, b in wire.matching_descriptions(pkt.premises))
        defs = "\n".join(self.lines)
        return f"""import metatheory.Erasure

noncomputable section
namespace {namespace}
open ToposProof ToposProof.Base ToposProof.Wire
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

{defs}

def statement : Statement := ⟨{c}, {h}, {q}⟩
def bytes : Bytes := {list(data)}
def checkedProof : Witness statement bytes := ⟨{d}, by rfl⟩
def descriptions : List (Ty × Ty) := [{hints}]

theorem valid {{E : Base}} [Topos E] (M : Model E) :
    Included (M.premises statement.premises) (M.denote statement.goal) :=
  checkedProof.valid M

theorem reduced {{E : Base}} [Topos E] {{M : Model E}}
    (F : M.TheoryModel (remaining descriptions statement.premises)) :
    Holds (Model.eval statement.goal F.ops) :=
  checkedProof.reduced descriptions F

#print axioms valid
#print axioms reduced
end {namespace}
end
"""


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("--namespace", default="TypedReplay")
    args = p.parse_args()
    try:
        sys.stdout.write(Writer().render(args.input.read_bytes(), args.namespace))
    except (ValueError, RecursionError, OSError) as e:
        sys.exit(f"rejected: {e}")
