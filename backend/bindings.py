"""Expose reusable open predicates under named weakenings and permutations.

The names are a presentation of a *decoded* term. A Lean proof must identify
the reassembled closed goal with the actual linked conclusion.
"""
from dataclasses import dataclass

import toposproof as tp
import wire


def indices(t, action, depth=0):
    """Only visit free term variables. Leave bound variables and types alone."""
    if t[0] == "var":
        i = t[1]
        return t if i < depth else ["var", depth + action(i-depth)]
    if t[0] in tp.BIND:
        return [t[0], t[1], indices(t[2], action, depth+1)]
    return [t[0], *(indices(x, action, depth) for x in t[1:])]


def project(context, expr, priority):
    """Drop unused parameters. Keep all ambient operations, in their old order."""
    used = set()

    def note(n):
        if n < len(context):
            used.add(context[-1-n][0])
        return n

    indices(expr, note)
    if len(dict(context)) != len(context) or not used <= set(priority):
        raise ValueError("duplicate or missing parameter")
    small = sorted((x for x in context if x[0] in used), key=lambda x: priority.index(x[0]))

    def shrink(n):
        if n >= len(context):
            return n - len(context) + len(small)
        return len(small) - 1 - small.index(context[-1-n])

    def grow(n):
        if n >= len(small):
            return n - len(small) + len(context)
        return len(context) - 1 - context.index(small[-1-n])

    body = indices(expr, shrink)
    if indices(body, grow) != expr:
        raise ValueError("invalid variable projection")
    return small, body


def renaming(context, small):
    """Generate the embedding and complete cases for equality of environments."""
    def succ(n, v):
        return "(.s " * n + v + ")" * n
    cases = []
    for n, x in enumerate(reversed(small)):
        cases.append(f"  | _, {succ(n, '.z')} => {succ(len(context)-1-context.index(x), '.z')}")
    cases.append(f"  | _, {succ(len(small), 'v')} => {succ(len(context), 'v')}")
    return "\n".join(cases)


@dataclass
class Clause:
    name: str
    context: list
    body: list

    @property
    def args(self):
        return " ".join(x for x, _ in self.context)

    def use(self):
        return self.name + ".valid " + self.args

    def align(self, context, ambient_size):
        """Apply the semantic renaming theorem. No comparison of expanded maps."""
        args = " ".join(x for x, _ in context)
        name = self.name
        prefix = "to" + name
        split = "  "
        env = []
        for _ in range(len(self.context) + ambient_size):
            env.append(split + "cases v with\n" + split + "| z => rfl\n" + split + "| s v =>")
            split += "  "
        env.append(split + "cases v")
        return [f"def {prefix} : Ren {name}.params params", renaming(context, self.context),
                f"theorem align{name} :",
                f"    Holds (eval (ren {prefix} {name}.term) (data {args})) ↔ {self.use()} := by",
                f"  rw [eval_ren, {name}.valid]",
                f"  suffices (data {args}).renamed {prefix} = {name}.data {self.args} by rw [this]",
                "  apply Env.ext", "  intro i v", *env, ""]


class Clauses:
    """Require every use of one label to denote the very same open formula."""
    def __init__(self, priority):
        self.priority = priority
        self.known = {}

    def add(self, context, name, body):
        c = Clause(name, *project(context, body, self.priority))
        if not c.context or c != self.known.setdefault(name, c):
            raise ValueError("inconsistent open formula " + name)
        return c

    def conclusion(self, context, shape, term, result):
        if isinstance(shape, str):
            result.append(self.add(context, shape, term))
            return result[-1].name
        if term[0] != "conj" or len(shape) != 2:
            raise ValueError("expected pair of conclusions")
        a = self.conclusion(context, shape[0], term[1], result)
        b = self.conclusion(context, shape[1], term[2], result)
        return (a, b)

    def expose(self, variables, premise_names, shape, term):
        params = []
        while term[0] == "all":
            params.append(wire.lean_ty(term[1]))
            term = term[2]
        context = list(zip(variables, params, strict=True))
        hyps = []
        for name in premise_names:
            if term[0] != "imp":
                raise ValueError("expected premise " + name)
            hyps.append(self.add(context, name, term[1]))
            term = term[2]
        out = []
        layout = self.conclusion(context, shape, term, out)
        return context, hyps, out, layout
