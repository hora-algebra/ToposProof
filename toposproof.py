"""ToposProof v1. Run with Python 3.11+ and its standard library."""
import argparse
import json
import re
import sys
from pathlib import Path

VERSION = "ToposProof/1"
PROP = "Prop"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate key")
    return result


def load(path):
    return json.loads(Path(path).read_text(encoding="utf8"), object_pairs_hook=unique)


def node(x, arities):
    require(type(x) is list and x and type(x[0]) is str
            and arities.get(x[0]) == len(x) - 1, "invalid node or arity")
    return x[0], x[1:]


def index(i, env):
    require(type(i) is int and 0 <= i < len(env), "out of scope")
    return env[i]


def name(x):
    require(type(x) is str and re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", x), "invalid name")
    return x


def sort(a):
    if a in ("One", PROP):
        return
    _, args = node(a, {"prod": 2, "arr": 2, "atom": 1})
    if a[0] == "atom":
        name(args[0])
    else:
        for t in args:
            sort(t)


BIND = ("lam", "all", "ex")
TERMS = dict(unit=0, top=0, bot=0, var=1, fst=1, snd=1, pair=2, app=2,
             eq=2, conj=2, disj=2, imp=2, lam=2, all=2, ex=2)


def infer(x, ctx):
    op, args = node(x, TERMS)
    if op == "var":
        return index(args[0], ctx)
    if not args:
        return "One" if op == "unit" else PROP
    if op in BIND:
        a, body = args
        sort(a)
        b = infer(body, [a] + ctx)
        if op == "lam":
            return ["arr", a, b]
        require(b == PROP, "quantifier body")
        return PROP
    a = infer(args[0], ctx)
    if op in ("fst", "snd"):
        require(a[0] == "prod", "projection")
        return a[1 if op == "fst" else 2]
    b = infer(args[1], ctx)
    if op == "pair":
        return ["prod", a, b]
    if op == "app":
        require(a[0] == "arr" and a[1] == b, "application")
        return a[2]
    if op == "eq":
        require(a == b, "heterogeneous equality")
    else:
        require(a == b == PROP, "connective")
    return PROP


def replace(x, value=None, depth=0, amount=1):
    """Instantiate index 0, or weaken by amount when no value is supplied."""
    op, *args = x
    if op == "var":
        i = args[0]
        if i < depth:
            return x
        if value is None:
            return ["var", i + amount]
        if i == depth:
            return replace(value, amount=depth)
        return ["var", i - 1]
    if op in BIND:
        return [op, args[0], replace(args[1], value, depth + 1, amount)]
    return [op, *(replace(y, value, depth, amount) for y in args)]


# p = proof, t = term, b = proof under a fresh variable, f = predicate body,
# i = hypothesis index. Source b and f carry explicit binder names.
RULES = dict(hyp="i", truth="", absurd="p", intro="p", mp="tpp",
             both="pp", first="tp", second="tp", left="p", right="p",
             cases="tppp", gen="b", inst="ttp", witness="tp", unpack="tpb",
             refl="", rewrite="ttfpp", beta="", proj="", eta="", unique="",
             ext="b", iff="pp")


def check(goal, proof, ctx=(), hyps=()):
    require(infer(goal, list(ctx)) == PROP, "expected proposition")
    rule, args = node(proof, {k: len(v) for k, v in RULES.items()})
    ctx, hyps = list(ctx), list(hyps)
    tag, *parts = goal

    def need(kind):
        require(tag == kind, "rule does not match goal")

    def prove(g, p, extra=None):
        check(g, p, ctx, hyps if extra is None else [extra] + hyps)

    def fresh(a, g, p, extra=None):
        shifted = [replace(h) for h in hyps]
        check(g, p, [a] + ctx, shifted if extra is None else [extra] + shifted)

    if rule == "hyp":
        require(index(args[0], hyps) == goal, "wrong hypothesis")
    elif rule == "truth":
        need("top")
    elif rule == "absurd":
        prove(["bot"], args[0])
    elif rule == "intro":
        need("imp")
        prove(parts[1], args[0], parts[0])
    elif rule == "mp":
        a, p, q = args
        prove(["imp", a, goal], p)
        prove(a, q)
    elif rule == "both":
        need("conj")
        for g, p in zip(parts, args):
            prove(g, p)
    elif rule in ("first", "second"):
        pair = [goal, args[0]] if rule == "first" else [args[0], goal]
        prove(["conj", *pair], args[1])
    elif rule in ("left", "right"):
        need("disj")
        prove(parts[rule == "right"], args[0])
    elif rule == "cases":
        disj, p, l, r = args
        prove(disj, p)
        require(disj[0] == "disj", "expected disjunction")
        prove(goal, l, disj[1])
        prove(goal, r, disj[2])
    elif rule == "gen":
        need("all")
        fresh(*parts, args[0])
    elif rule == "inst":
        universal, x, p = args
        prove(universal, p)
        require(universal[0] == "all" and infer(x, ctx) == universal[1]
                and replace(universal[2], x) == goal, "bad instance")
    elif rule == "witness":
        need("ex")
        require(infer(args[0], ctx) == parts[0], "bad witness")
        prove(replace(parts[1], args[0]), args[1])
    elif rule == "unpack":
        ex, p, q = args
        prove(ex, p)
        require(ex[0] == "ex", "expected existential")
        fresh(ex[1], replace(goal), q, ex[2])
    elif rule == "rewrite":
        x, y, body, p, q = args
        prove(["eq", x, y], p)
        require(infer(body, [infer(x, ctx)] + ctx) == PROP
                and replace(body, y) == goal, "bad rewrite")
        prove(replace(body, x), q)
    else:
        need("eq")
        x, y = parts
        a = infer(x, ctx)
        if rule == "refl":
            require(x == y, "reflexivity")
        elif rule == "beta":
            require(x[0] == "app" and x[1][0] == "lam"
                    and replace(x[1][2], x[2]) == y, "beta")
        elif rule == "proj":
            require(x[0] in ("fst", "snd") and x[1][0] == "pair"
                    and x[1][1 if x[0] == "fst" else 2] == y, "projection")
        elif rule == "eta":
            require(a[0] == "prod" and x == ["pair", ["fst", y], ["snd", y]], "eta")
        elif rule == "unique":
            require(a == "One", "terminal object")
        elif rule == "ext":
            require(a[0] == "arr", "function extensionality")
            def at_z(f):
                return ["app", replace(f), ["var", 0]]
            fresh(a[1], ["eq", at_z(x), at_z(y)], args[0])
        elif rule == "iff":
            require(a == PROP, "propositional extensionality")
            prove(["imp", x, y], args[0])
            prove(["imp", y, x], args[1])
        else:
            raise ValueError("unknown rule")


def elaborate(x, env=(), mode="t"):
    if mode == "i":
        return x
    if mode in ("b", "f"):
        require(type(x) is list and len(x) == 2, "expected binder")
        return elaborate(x[1], (name(x[0]),) + env, "p" if mode == "b" else "t")
    if mode == "p":
        op, args = node(x, {k: len(v) for k, v in RULES.items()})
        return [op, *(elaborate(y, env, m) for y, m in zip(args, RULES[op]))]
    if type(x) is str:
        return ["var", env.index(name(x))]
    op, args = node(x, {**TERMS, **dict.fromkeys(BIND, 3)})
    if op in BIND:
        v, a, body = args
        result = elaborate(body, (name(v),) + env)
        return [op, a, result]
    require(op != "var", "use names in source")
    return [op, *(elaborate(y, env) for y in args)]


def compile_source(src):
    require(type(src) is dict and src.keys() == {"goal", "proof"}, "source fields")
    cert = {"format": VERSION, "goal": elaborate(src["goal"]),
            "proof": elaborate(src["proof"], mode="p")}
    replay(cert)
    return cert


def replay(cert):
    require(type(cert) is dict and cert.keys() == {"format", "goal", "proof"}
            and cert["format"] == VERSION, "certificate format")
    check(cert["goal"], cert["proof"])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=["compile", "check"])
    parser.add_argument("file")
    args = parser.parse_args()
    data = load(args.file)
    if args.command == "compile":
        print(json.dumps(compile_source(data)))
    else:
        replay(data)
        print("accepted", json.dumps(data["goal"]))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RecursionError) as err:
        sys.exit(f"rejected: {err}")
