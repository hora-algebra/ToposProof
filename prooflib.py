"""Optional, untrusted authoring helpers for ordinary ToposProof JSON source."""
from dataclasses import dataclass


def atom(a):
    return ["atom", a]


def arr(a, *bs):
    return ["arr", a, arr(*bs)] if bs else a


def app(f, *xs):
    for x in xs:
        f = ["app", f, x]
    return f


def eq(x, y):
    return ["eq", x, y]


def imp(a, b):
    return ["imp", a, b]


def lam(x, a, body):
    return ["lam", x, a, body]


def forall(vs, body):
    for x, a in reversed(vs):
        body = ["all", x, a, body]
    return body


def exists(x, a, body):
    return ["ex", x, a, body]


def fresh(*terms):
    def strings(t):
        if type(t) is list:
            for v in t:
                yield from strings(v)
        elif isinstance(t, str):
            yield t
    used = {v for t in terms for v in strings(t)}
    x = "_x"
    while x in used:
        x += "_"
    return x


def free(t):
    if type(t) is str:
        return {t}
    if t[0] in ("lam", "all", "ex"):
        return free(t[3]) - {t[1]}
    return set().union(*(free(u) for u in t[1:]))


def subst(t, x, v):
    """Simple named substitution for writing source terms, with alpha-renaming."""
    if type(t) is str:
        return v if t == x else t
    op, *args = t
    if op in ("lam", "all", "ex"):
        y, a, body = args
        if y == x:
            return t
        if y not in free(v):
            return [op, y, a, subst(body, x, v)]
        z = fresh(t, v, x)
        return [op, z, a, subst(subst(body, y, z), x, v)]
    return [op, *(subst(w, x, v) for w in args)]


@dataclass
class Fact:
    goal: list
    proof: list

    def row(self, k):
        return {"name": k, "goal": self.goal, "proof": self.proof}

    def at(self, *xs):
        result = self
        for x in xs:
            u = result.goal
            if u[0] != "all":
                raise ValueError("not universal")
            result = Fact(subst(u[3], u[1], x), ["inst", u, x, result.proof])
        return result

    def apply(self, *args):
        result = self
        for fact in args:
            if result.goal[0] != "imp":
                raise ValueError("not implication")
            result = Fact(result.goal[2], ["mp", result.goal[1], result.proof, fact.proof])
        return result

    def generalize(self, *vs):
        p = self.proof
        for x, _ in reversed(vs):
            p = ["gen", [x, p]]
        return Fact(forall(vs, self.goal), p)

    def intro(self, *hyps):
        f = self
        for h in reversed(hyps):
            f = Fact(imp(h, f.goal), ["intro", f.proof])
        return f

    def transport(self, body, fact):
        if self.goal[0] != "eq":
            raise ValueError("transport needs an equality")
        _, x, y = self.goal
        z = fresh(x, y, fact.goal, body(x), body(y))
        return Fact(body(y), ["rewrite", x, y, [z, body(z)], self.proof, fact.proof])

    def symm(self):
        y = self.goal[1]
        return self.transport(lambda z: eq(z, y), refl(y))

    def under(self, fn):
        x = fn(self.goal[1])
        return self.transport(lambda z: eq(x, fn(z)), refl(x))

    def then(self, *steps):
        f = self
        for step in steps:
            f = step.transport(lambda z: eq(self.goal[1], z), f)
        return f


def refl(x):
    return Fact(eq(x, x), ["refl"])


def beta(f, x):
    if f[0] != "lam":
        raise ValueError("expected a lambda")
    return Fact(eq(app(f, x), subst(f[3], f[1], x)), ["beta"])


def use(name, goal):
    return Fact(goal, ["use", name])


def hyp(i, goal):
    return Fact(goal, ["hyp", i])
