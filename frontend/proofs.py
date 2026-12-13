"""Bidirectional proof elaboration. Derived rules expand to ToposProof/1."""
import toposproof as tp
from .terms import display


def render(t, ctx, bound=()):
    op, *args = t
    if op == "var":
        names = bound + ctx.variables
        i = args[0]
        if i < len(names):
            return names[i]
        length, key = ctx.ops[i-len(names)].split("_", 1)
        j = int(length[1:])
        return key[:j] + "." + key[j+1:]
    if op in tp.BIND:
        v = "x" + str(len(bound))
        while v in ctx.variables:
            v += "_"
        tag = {"all": "forall", "ex": "exists", "lam": "fun"}[op]
        return f"({tag} {v} : {display(args[0])}, {render(args[1], ctx, (v, *bound))})"
    xs = [render(a, ctx, bound) for a in args]
    if op == "app":
        return f"{xs[0]}({xs[1]})"
    if op == "pair":
        return f"({xs[0]}, {xs[1]})"
    if op in ("fst", "snd"):
        return f"{op}({xs[0]})"
    if not args:
        return {"top": "true", "bot": "false", "unit": "unit"}[op]
    symbol = {"eq": "=", "conj": "&", "disj": "|", "imp": "=>"}[op]
    return f"({xs[0]} {symbol} {xs[1]})"


def shape(token, goal, tag=None):
    if goal is None:
        token.fail(f"'{token.text}' needs an expected proposition, annotate the claim")
    if tag and goal[0] != tag:
        kinds = {"all": "universal quantifier", "ex": "existential quantifier", "eq": "equality",
                 "imp": "implication", "conj": "conjunction", "disj": "disjunction"}
        article = "an" if tag in ("eq", "ex", "imp") else "a"
        token.fail(f"'{token.text}' expects {article} {kinds[tag]}")


def prove(node, ctx, expected=None):
    """Synthesize a conclusion or check against an explicitly given goal."""
    goal, proof = elaborate(node, ctx, expected)
    if expected is not None and expected != goal:
        node.token.fail(f"proof gives {render(goal, ctx)}, expected {render(expected, ctx)}")
    return goal, proof


def elaborate(node, ctx, goal):
    tok, rule, args = node.token, node.kind, node.args

    def check(arg, expected, env=ctx):
        return prove(arg, env, expected)[1]

    if rule == "ref":
        return ctx.reference(tok)

    if rule in ("intro", "ext"):
        name, tail = args
        shape(tok, goal)
        if rule == "ext":
            shape(tok, goal, "eq")
            ty = tp.infer(goal[1], list(ctx.types))
            if ty[0] != "arr":
                tok.fail("ext needs equality of two functions")
            body = ["eq", *(["app", tp.replace(x), ["var", 0]] for x in goal[1:])]
            return goal, ["ext", check(tail, body, ctx.bind(name, ty[1]))]
        if goal[0] == "all":
            return goal, ["gen", check(tail, goal[2], ctx.bind(name, goal[1]))]
        if goal[0] == "imp":
            return goal, ["intro", check(tail, goal[2], ctx.assume(name, goal[1]))]
        name.fail("intro requires a universal quantifier or an implication")

    if rule == "have":
        name, claim, source, tail = args
        statement = ctx.term(claim, tp.PROP)[0] if claim else None
        fact, pr = prove(source, ctx, statement)
        result, body = prove(tail, ctx.assume(name, fact), goal)
        return result, ["mp", fact, ["intro", body], pr]

    if rule == "obtain":
        shape(tok, goal)
        name, hyp, source, tail = args
        exists, pr = prove(source, ctx)
        shape(tok, exists, "ex")
        inside = ctx.bind(name, exists[1]).assume(hyp, exists[2])
        return goal, ["unpack", exists, pr, check(tail, tp.replace(goal), inside)]

    if rule == "cases":
        shape(tok, goal)
        source, left, l, right, r = args
        disj, pr = prove(source, ctx)
        shape(tok, disj, "disj")
        return goal, ["cases", disj, pr, check(l, goal, ctx.assume(left, disj[1])),
                      check(r, goal, ctx.assume(right, disj[2]))]

    if rule in ("inst", "mp", "apply"):
        major, arg = args
        statement, pr = prove(major, ctx)
        if rule == "inst":
            shape(tok, statement, "all")
            x = ctx.term(arg, statement[1])[0]
            return tp.replace(statement[2], x), ["inst", statement, x, pr]
        shape(tok, statement, "imp")
        return statement[2], ["mp", statement[1], pr, check(arg, statement[1])]

    if rule == "witness":
        shape(tok, goal, "ex")
        x = ctx.term(args[0], goal[1])[0]
        return goal, ["witness", x, check(args[1], tp.replace(goal[2], x))]

    if rule in ("first", "second"):
        pair, pr = prove(args[0], ctx)
        shape(tok, pair, "conj")
        i = 1 if rule == "first" else 2
        return pair[i], [rule, pair[3-i], pr]

    if rule == "both":
        if goal is not None:
            shape(tok, goal, "conj")
        a, p = prove(args[0], ctx, goal[1] if goal else None)
        b, q = prove(args[1], ctx, goal[2] if goal else None)
        return ["conj", a, b], ["both", p, q]

    if rule in ("left", "right"):
        shape(tok, goal, "disj")
        return goal, [rule, check(args[0], goal[1 if rule == "left" else 2])]

    if rule == "absurd":
        shape(tok, goal)
        return goal, ["absurd", check(args[0], ["bot"])]

    if rule == "iff":
        shape(tok, goal, "eq")
        x, y = goal[1:]
        if tp.infer(x, list(ctx.types)) != tp.PROP:
            tok.fail("iff needs equality of two propositions")
        return goal, ["iff", check(args[0], ["imp", x, y]), check(args[1], ["imp", y, x])]

    if rule == "symm":
        eq, pr = prove(args[0], ctx)
        shape(tok, eq, "eq")
        x, y = eq[1:]
        body = ["eq", ["var", 0], tp.replace(x)]
        return ["eq", y, x], ["rewrite", x, y, body, pr, ["refl"]]

    if rule == "trans":
        eq, proof = prove(args[0], ctx)
        shape(tok, eq, "eq")
        x, y = eq[1:]
        pred = ["eq", tp.replace(x), ["var", 0]]
        for arg in args[1:]:
            other, pr = prove(arg, ctx)
            shape(arg.token, other, "eq")
            if other[1] != y:
                arg.token.fail(f"chain ends at {render(y, ctx)}, next step starts at {render(other[1], ctx)}")
            proof = ["rewrite", y, other[2], pred, pr, proof]
            y = other[2]
        return ["eq", x, y], proof

    if rule in ("rewrite", "congr"):
        name, expr, equality, *premises = args
        eq, pr = prove(equality, ctx)
        shape(tok, eq, "eq")
        x, y = eq[1:]
        inside = ctx.bind(name, tp.infer(x, list(ctx.types)))
        body = inside.term(expr, tp.PROP if rule == "rewrite" else None)[0]
        if rule == "congr":
            body = ["eq", tp.replace(tp.replace(body, x)), body]
            premise = ["refl"]
        else:
            premise = check(premises[0], tp.replace(body, x))
        return tp.replace(body, y), ["rewrite", x, y, body, pr, premise]

    if rule == "truth":
        return ["top"], ["truth"]
    if rule in ("refl", "beta", "eta", "proj", "unique"):
        shape(tok, goal, "eq")
        try:
            tp.check(goal, [rule], ctx.types)
        except ValueError as error:
            tok.fail(f"{error} does not prove {render(goal, ctx)}")
        return goal, [rule]
    tok.fail(f"unknown proof rule '{rule}'")
