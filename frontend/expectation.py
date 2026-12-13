"""Elaborate a proof-free expectation in its own module graph."""
from pathlib import Path

import theory as th
import toposproof as tp
from wire2 import Expectation
from .compiler import define, named, prepare
from .modules import load
from .terms import Context


def read(entry: Path):
    scopes = load(entry, expectations=True)
    root = next(reversed(scopes.values()))
    labels, sorts, spec, signature = prepare(scopes)
    definitions = {}
    result = None
    for scope in scopes.values():
        ctx = Context(scope, sorts, signature.ops, tuple(signature.ctx), {}, definitions)
        for decl in scope.module.declarations:
            if result is not None:
                decl.token.fail("the expectation must be the final declaration")
            if decl.kind == "def":
                define(ctx, decl)
            elif decl.kind == "axiom":
                name, statement = decl.args
                key = scope.local[name.text].key
                claim = ctx.term(statement, tp.PROP)[0]
                spec["axioms"][key] = named(claim, signature.ops)
            elif decl.kind == "expect":
                if scope is not root:
                    decl.token.fail("only the entry module may state an expectation")
                name, refs, statement = decl.args
                target = scope.local[name.text].key
                used = set()
                for ref in refs:
                    key = scope.resolve(ref, ("axiom",)).key
                    if key in used:
                        ref.fail(f"duplicate axiom '{labels[key]}'")
                    used.add(key)
                goal = ctx.term(statement, tp.PROP)[0]
                result = Expectation(th.Theory(spec), target, tuple(sorted(used)), goal)
    if result is None:
        root.module.name.fail("expected a proof-free 'expect' declaration")
    return result, labels
