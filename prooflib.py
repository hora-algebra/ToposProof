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


def binder(preferred, *parameters):
    """Choose a binder that does not shadow a parameter of a term constructor."""
    return fresh(*parameters) if any(preferred in free(p) for p in parameters) else preferred


def binders(names, *parameters):
    """Allocate a list of distinct local names disjoint from free parameters."""
    result = []
    for name in names:
        result.append(binder(name, *parameters, *result))
    return tuple(result)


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

    def first(self):
        if self.goal[0] != "conj":
            raise ValueError("not a conjunction")
        return Fact(self.goal[1], ["first", self.goal[2], self.proof])

    def second(self):
        if self.goal[0] != "conj":
            raise ValueError("not a conjunction")
        return Fact(self.goal[2], ["second", self.goal[1], self.proof])

    def both(self, other):
        return Fact(["conj", self.goal, other.goal], ["both", self.proof, other.proof])

    def unpack(self, var, conclusion):
        if self.goal[0] != "ex":
            raise ValueError("not an existential")
        return Fact(conclusion.goal, ["unpack", self.goal, self.proof, [var, conclusion.proof]])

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


def assumptions(laws, depth=0):
    """Reference a sequence of local premises after extra binders in the proof."""
    return [hyp(len(laws)-j-1+depth, h) for j, h in enumerate(laws)]


def witness(goal, x, fact):
    return Fact(goal, ["witness", x, fact.proof])


class Book:
    """Keep derived statements distinct from the explicitly supplied axioms."""
    def __init__(self, axioms):
        self.refs = {k: use(k, goal) for k, goal in axioms.items()}
        self.rows = []

    def add(self, name, fact):
        if name in self.refs:
            raise ValueError("duplicate name")
        self.rows.append(fact.row(name))
        ref = use(name, fact.goal)
        self.refs[name] = ref
        return ref

    def __getitem__(self, key):
        return self.refs[key]

    def include(self, source):
        """Share identical source rows. Import no axioms and trust no acceptance flags."""
        if set(source) != {"theorems"}:
            raise ValueError("expected a theorem book")
        previous = {row["name"]: row for row in self.rows}
        seen = set()
        for row in source["theorems"]:
            if set(row) != {"name", "goal", "proof"} or row["name"] in seen:
                raise ValueError("malformed or duplicate theorem")
            name = row["name"]
            seen.add(name)
            if name in previous:
                if row != previous[name]:
                    raise ValueError("conflicting theorem " + name)
                continue
            self.add(name, Fact(row["goal"], row["proof"]))

    def source(self):
        return {"theorems": self.rows}
