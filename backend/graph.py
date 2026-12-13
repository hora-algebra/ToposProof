"""Explicit Lean constructor arguments for a shared, kernel-checked TPW witness."""
import os
from pathlib import Path
import subprocess

import toposproof as tp

ROOT = Path(__file__).resolve().parents[1]


def build(tmp):
    (tmp / "backend").mkdir(exist_ok=True)
    subprocess.run(["lean", "-j2", "-DwarningAsError=true", "-o",
                    tmp / "backend/Graph.olean", "backend/Graph.lean"],
                   check=True, cwd=ROOT, env=dict(os.environ, LEAN_PATH=str(tmp)))


class Graph:
    def __init__(self):
        self.nodes = {}
        self.terms = {}
        self.types = {}
        self.contexts = {}
        self.ty_type = self.node("Ty")

    def node(self, head, *indices):
        entry = ",".join(map(str, (head, *indices)))
        return self.nodes.setdefault(entry, len(self.nodes))

    def ty(self, a):
        key = repr(a)
        if key not in self.types:
            self.types[key] = self._type(a)
        return self.types[key]

    def _type(self, a):
        if a in ("One", tp.PROP):
            return self.node("Ty." + a.lower())
        if a[0] == "atom":
            return self.node("Ty.atom", self.node(int(a[1][1:])))
        return self.node("Ty." + a[0], self.ty(a[1]), self.ty(a[2]))

    def seq(self, elem, values):
        result = self.node("List.nil", elem)
        for value in reversed(values):
            result = self.node("List.cons", elem, value, result)
        return result

    def ctx(self, g):
        key = repr(g)
        if key not in self.contexts:
            self.contexts[key] = self.seq(self.ty_type, list(map(self.ty, g)))
        return self.contexts[key]

    def var(self, g, i):
        a = self.ty(g[i])
        value = self.node("Var.z", a, self.ctx(g[i+1:]))
        for j in reversed(range(i)):
            value = self.node("Var.s", self.ctx(g[j+1:]), a, self.ty(g[j]), value)
        return value

    def term(self, t, g):
        c = self.ctx(g)
        key = c, repr(t)
        if key in self.terms:
            return self.terms[key]
        ty = self.ty(tp.infer(t, g))
        op, *xs = t
        if op == "var":
            result = self.node("Tm.var", c, ty, self.var(g, xs[0]))
        elif not xs:
            result = self.node("Tm.lit", ty, c, self.node("Null." + op))
        elif op in tp.BIND:
            a, body = xs
            new = [a] + g
            x, y = self.ty(a), self.ty(tp.infer(body, new))
            tag = self.node("Binder." + op, x, *([y] if op == "lam" else []))
            result = self.node("Tm.bind", x, y, ty, c, tag, self.term(body, new))
        elif len(xs) == 1:
            pair = tp.infer(xs[0], g)
            tag = self.node("Unary." + op, self.ty(pair[1]), self.ty(pair[2]))
            result = self.node("Tm.un", self.ty(pair), ty, c, tag, self.term(xs[0], g))
        else:
            x, y = [self.ty(tp.infer(u, g)) for u in xs]
            tag = self.node("Binary." + op, *{
                "app": [y, ty], "eq": [x], "pair": [x, y]}.get(op, []))
            result = self.node("Tm.bin", x, y, ty, c, tag, *(self.term(u, g) for u in xs))
        self.terms[key] = result
        return result

    def proof(self, p, goal, g, h):
        op, *xs = p
        c = self.ctx(g)
        rule, args = op, []

        def at(t):
            return self.term(t, g)

        def ty(t):
            return self.ty(tp.infer(t, g))

        def prove(d, f, a=None, extra=None):
            new, stack = g, h
            if a is not None:
                new = [a] + g
                stack = self.node("shift", self.ty(a), c, h)
            if extra is not None:
                stack = self.node("List.cons", self.node("Form", self.ctx(new)),
                                  self.term(extra, new), stack)
            return self.proof(d, f, new, stack)

        if op == "hyp":
            f = self.node("Form", c)
            same = self.node("Eq.refl", self.node("Option", f),
                             self.node("Option.some", f, at(goal)))
            args = [at(goal), self.node(xs[0]), same]
        elif op == "absurd":
            args = [at(goal), prove(xs[0], ["bot"])]
        elif op == "intro":
            args = [at(goal[1]), at(goal[2]), prove(xs[0], goal[2], extra=goal[1])]
        elif op == "mp":
            q, d, e = xs
            args = [at(q), at(goal), prove(d, ["imp", q, goal]), prove(e, q)]
        elif op == "both":
            args = [at(goal[1]), at(goal[2]), prove(xs[0], goal[1]), prove(xs[1], goal[2])]
        elif op in ("first", "second"):
            a, b = (goal, xs[0]) if op == "first" else (xs[0], goal)
            args = [at(a), at(b), prove(xs[1], ["conj", a, b])]
        elif op in ("left", "right"):
            args = [at(goal[1]), at(goal[2]), prove(xs[0], goal[2 if op == "right" else 1])]
        elif op == "cases":
            q, d, l, r = xs
            args = [at(q[1]), at(q[2]), at(goal), prove(d, q),
                    prove(l, goal, extra=q[1]), prove(r, goal, extra=q[2])]
        elif op in ("gen", "witness"):
            a, q = goal[1:]
            args = [self.ty(a), self.term(q, [a] + g)]
            if op == "gen":
                args += [prove(xs[0], q, a)]
            else:
                args += [at(xs[0]), prove(xs[1], tp.replace(q, xs[0]))]
        elif op in ("inst", "unpack"):
            q = xs[0]
            args = [self.ty(q[1]), self.term(q[2], [q[1]] + g)]
            if op == "inst":
                args += [at(xs[1]), prove(xs[2], q)]
            else:
                args += [at(goal), prove(xs[1], q), prove(xs[2], tp.replace(goal), q[1], q[2])]
        elif op == "refl":
            args = [ty(goal[1]), at(goal[1])]
        elif op == "rewrite":
            x, y, f, d, e = xs
            args = [ty(x), at(x), at(y), self.term(f, [tp.infer(x, g)] + g),
                    prove(d, ["eq", x, y]), prove(e, tp.replace(f, x))]
        elif op == "beta":
            _, fun, arg = goal[1]
            args = [self.ty(fun[1]), ty(goal[1]), self.term(fun[2], [fun[1]] + g), at(arg)]
        elif op == "proj":
            rule = "projL" if goal[1][0] == "fst" else "projR"
            x, y = goal[1][1][1:]
            args = [ty(x), ty(y), at(x), at(y)]
        elif op == "eta":
            pair = tp.infer(goal[2], g)
            args = [self.ty(pair[1]), self.ty(pair[2]), at(goal[2])]
        elif op == "unique":
            args = [at(goal[1]), at(goal[2])]
        elif op == "ext":
            def fresh(x):
                return ["app", tp.replace(x), ["var", 0]]
            _, a, b = tp.infer(goal[1], g)
            args = [self.ty(a), self.ty(b), at(goal[1]), at(goal[2]),
                    prove(xs[0], ["eq", fresh(goal[1]), fresh(goal[2])], a)]
        elif op == "iff":
            x, y = goal[1:]
            args = [at(x), at(y), prove(xs[0], ["imp", x, y]), prove(xs[1], ["imp", y, x])]
        elif op != "truth":
            raise ValueError("unsupported rule")
        derivation = self.node("Deriv." + rule, c, h, *args)
        # Comparing two nested substitutions by reduction can use gigabytes.
        # Check each substitution against the explicit intermediate formula.
        # Deriv.ascribe is the identity, so the serialized proof is unchanged.
        if op in ("rewrite", "inst", "beta", "witness"):
            return self.node("Deriv.ascribe", c, h, at(goal), derivation)
        return derivation

    def witness(self, packet):
        g = packet.context
        stack = self.seq(self.node("Form", self.ctx(g)), [self.term(p, g) for p in packet.premises])
        root = self.proof(packet.proof, packet.goal, g, stack)
        tp.require(root + 1 == len(self.nodes), "trailing graph nodes")
        return 'tpWitness% "' + " ".join(self.nodes) + '"'


def octets(data):
    return 'tpBytes% "' + " ".join(map(str, data)) + '"'
