"""Compile a named source module to the existing theory, core and TPW formats."""
from dataclasses import dataclass

import theory as th
import toposproof as tp
import wire

from .modules import load
from .proofs import prove
from .terms import Context
from .syntax import Node


def named(term, ops, bound=()):
    """Supply the original theory loader with names for bound variables."""
    tag, *args = term
    if tag == "var":
        return (bound + ops)[args[0]]
    if tag in tp.BIND:
        name = "_v" + str(len(bound))
        return [tag, name, args[0], named(args[1], ops, (name, *bound))]
    return [tag, *(named(arg, ops, bound) for arg in args)]


def kernel_check(goal, proof, ctx):
    """Check even unused proofs, with earlier facts as explicit hypotheses."""
    indices = {key: n for n, key in enumerate(ctx.facts)}
    pure = th.walk(proof, lambda term, *_: term,
                   lambda name, local: ["hyp", local + indices[name]])
    tp.check(goal, pure, ctx.types, tuple(ctx.facts.values()))


@dataclass(frozen=True)
class Result:
    spec: dict
    labels: dict
    theory: th.Theory
    certificate: dict
    report: dict
    core: dict

    @property
    def target(self):
        return self.report["theorem"]

    @property
    def assumptions(self):
        return [self.labels[k] for k in self.report["dependencies"][self.target]]

    def packet(self):
        return wire.from_theory(self.theory, self.certificate)

    def binary(self):
        packet, meta = self.packet()
        return wire.encode(packet, meta["sorts"])


def define(ctx, decl):
    name, params, result, body = decl.args
    ty = ctx.ty(result)
    for x, annotation in reversed(params):
        if annotation is None:
            x.fail("definition parameters need a type")
        ty = ["arr", ctx.ty(annotation), ty]
        body = Node(decl.token, "lam", (x, annotation, body))
    value, _ = ctx.term(body, ty)
    ctx.definitions[ctx.scope.local[name.text].key] = (value, ty, len(params))


def prepare(scopes):
    labels, sorts, operations = {}, {}, {}
    spec = {"sorts": [], "operations": operations, "axioms": {}}
    for scope in scopes.values():
        ctx = Context(scope, sorts, (), (), {})
        for decl in scope.module.declarations:
            name = decl.args[0]
            symbol = scope.local[name.text]
            key = symbol.key
            labels[key] = symbol.label
            if decl.kind == "sort":
                spec["sorts"].append(key)
                sorts[key] = ["atom", key]
            elif decl.kind == "type":
                sorts[key] = ctx.ty(decl.args[1])
            elif decl.kind == "op":
                operations[key] = ctx.ty(decl.args[1])

    return labels, sorts, spec, th.Theory(spec)


def compile_module(entry, target=None):
    scopes = load(entry)
    root = next(reversed(scopes.values()))
    labels, sorts, spec, signature = prepare(scopes)
    facts, definitions, rows, targets = {}, {}, [], {}
    for scope in scopes.values():
        ctx = Context(scope, sorts, signature.ops, tuple(signature.ctx), facts, definitions)
        for decl in scope.module.declarations:
            if decl.kind == "def":
                define(ctx, decl)
                continue
            if decl.kind not in ("theorem", "lemma", "axiom"):
                continue
            name, statement, *body = decl.args
            key = scope.local[name.text].key
            claim = ctx.term(statement, tp.PROP)[0]
            if decl.kind == "axiom":
                spec["axioms"][key] = named(claim, signature.ops)
            else:
                proof = prove(body[0], ctx, claim)[1]
                try:
                    kernel_check(claim, proof, ctx)
                except ValueError as error:
                    name.fail(f"kernel rejected '{labels[key]}' ({error})")
                rows.append({"name": key, "goal": claim, "proof": proof})
                if scope is root:
                    targets[name.text] = key
            facts[key] = claim
    if not targets:
        root.module.name.fail("no theorem in the entry module")
    if target is None:
        target = next(reversed(targets))
    if target not in targets:
        root.module.name.fail(f"unknown local theorem '{target}'")
    theory = th.Theory(spec)
    for k, axiom in theory.axioms.items():
        tp.require(axiom == facts[k], "inconsistent axiom elaboration")
    cert = th.seal(theory, rows, targets[target])
    report, core = th.verify(theory, cert)
    return Result(spec, labels, theory, cert, report, core)
