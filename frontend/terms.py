"""Simple types and unification. Output uses the kernel's de Bruijn indices."""
from dataclasses import dataclass, field, replace
import toposproof as tp
from .syntax import Token


@dataclass(eq=False)
class Hole:
    token: Token
    value: object = None


def prune(a):
    if isinstance(a, Hole) and a.value is not None:
        a.value = prune(a.value)
        return a.value
    return a


def occurs(hole, a):
    a = prune(a)
    if isinstance(a, list) and a[0] in ("arr", "prod"):
        return occurs(hole, a[1]) or occurs(hole, a[2])
    return a is hole


def display(a):
    a = prune(a)
    if isinstance(a, Hole):
        return "?" + a.token.text
    if isinstance(a, str):
        return a
    if a[0] == "atom":
        length, rest = a[1].split("_", 1)
        i = int(length[1:])
        return rest[:i] + "." + rest[i+1:]
    op = " -> " if a[0] == "arr" else " * "
    return "(" + display(a[1]) + op + display(a[2]) + ")"


def unify(a, b, token):
    a, b = prune(a), prune(b)
    if a == b:
        return
    if isinstance(b, Hole):
        a, b = b, a
    if isinstance(a, Hole):
        if occurs(a, b):
            token.fail(f"infinite type for '{a.token.text}'")
        a.value = b
        return
    if isinstance(a, list) and isinstance(b, list) and a[0] == b[0] and a[0] != "atom":
        unify(a[1], b[1], token)
        unify(a[2], b[2], token)
        return
    token.fail(f"type mismatch, got {display(a)}, expected {display(b)}")


def finish(a):
    a = prune(a)
    if isinstance(a, Hole):
        a.token.fail(f"cannot infer type of '{a.token.text}', add an annotation")
    if isinstance(a, list):
        return [finish(arg) for arg in a]
    return a


@dataclass(frozen=True)
class Context:
    scope: object
    sorts: dict
    ops: tuple
    types: tuple
    facts: dict
    definitions: dict = field(default_factory=dict)
    variables: tuple = ()
    assumptions: tuple = ()

    def fresh(self, name):
        if (name.text in self.scope.visible or name.text in self.variables or
                any(k == name.text for k, _ in self.assumptions)):
            name.fail(f"'{name.text}' would shadow an active name")

    def bind(self, name, ty):
        self.fresh(name)
        return replace(self, variables=(name.text, *self.variables), types=(ty, *self.types),
                       assumptions=tuple((k, tp.replace(g)) for k, g in self.assumptions))

    def assume(self, name, statement):
        self.fresh(name)
        return replace(self, assumptions=((name.text, statement), *self.assumptions))

    def reference(self, token):
        for i, (k, claim) in enumerate(self.assumptions):
            if k == token.text:
                return claim, ["hyp", i]
        symbol = self.scope.resolve(token, ("theorem", "lemma", "axiom"))
        if symbol.key not in self.facts:
            token.fail(f"forward reference to '{symbol.label}'")
        goal = tp.replace(self.facts[symbol.key], amount=len(self.variables))
        return goal, ["use", symbol.key]

    def ty(self, n):
        if n.kind == "builtin":
            return n.token.text
        if n.kind == "ref":
            symbol = self.scope.resolve(n.token, ("sort", "type"))
            if symbol.key not in self.sorts:
                n.token.fail(f"type '{symbol.label}' has not been defined yet")
            return self.sorts[symbol.key]
        return [n.kind, *(self.ty(arg) for arg in n.args)]

    def term(self, expr, expected=None):
        tree, a = self.infer(expr)
        if expected is not None:
            unify(a, expected, expr.token)
        term, ty = finish(tree), finish(a)
        if tp.infer(term, list(self.types)) != ty:
            expr.token.fail("inferred type disagrees with kernel")
        return term, ty

    def call(self, expr):
        # Expand only the declared parameter list of a transparent definition.
        # Substitution under its binders uses the same index shifts as the kernel.
        args = []
        while expr.kind == "app":
            args.append(expr.args[1])
            expr = expr.args[0]
        token = expr.token
        arity = 0
        if expr.kind != "ref":
            term, ty = self.infer(expr)
        elif token.text in self.variables:
            i = self.variables.index(token.text)
            term, ty = ["var", i], self.types[i]
        else:
            symbol = self.scope.resolve(token, ("op", "def"))
            if symbol.kind == "op":
                i = len(self.variables) + self.ops.index(symbol.key)
                term, ty = ["var", i], self.types[i]
            else:
                if symbol.key not in self.definitions:
                    token.fail(f"definition '{symbol.label}' is not available here")
                body, ty, arity = self.definitions[symbol.key]
                term = tp.replace(body, amount=len(self.variables))
        for i, arg in enumerate(reversed(args)):
            value, a = self.infer(arg)
            result = Hole(arg.token)
            unify(ty, ["arr", a, result], arg.token)
            term = tp.replace(term[2], value) if i < arity else ["app", term, value]
            ty = result
        return term, ty

    def infer(self, expr):
        token, tag, args = expr.token, expr.kind, expr.args
        if tag in ("ref", "app"):
            return self.call(expr)
        if not args:
            return [tag], "One" if tag == "unit" else tp.PROP
        if tag in tp.BIND:
            name, ty, body = args
            a = self.ty(ty) if ty else Hole(name)
            value, b = self.bind(name, a).infer(body)
            if tag != "lam":
                unify(b, tp.PROP, body.token)
            return [tag, a, value], ["arr", a, b] if tag == "lam" else tp.PROP
        x, a = self.infer(args[0])
        if tag in ("fst", "snd"):
            pair = ["prod", Hole(token), Hole(token)]
            unify(a, pair, token)
            return [tag, x], pair[1 if tag == "fst" else 2]
        y, b = self.infer(args[1])
        if tag == "pair":
            c = ["prod", a, b]
        else:
            c = tp.PROP
            if tag == "eq":
                unify(a, b, token)
            else:
                unify(a, tp.PROP, args[0].token)
                unify(b, tp.PROP, args[1].token)
        return [tag, x, y], c
