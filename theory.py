"""Named theories and interpretations, elaborated to pure ToposProof/1."""
import argparse
import json
import sys
from pathlib import Path

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
import toposproof as tp

FORMAT = "ToposProof/Theory-1"
RULES = {**tp.RULES, "use": "r"}
# Number of freshly bound hypotheses for each proof argument.
ASSUME = {("intro", 0), ("cases", 2), ("cases", 3), ("unpack", 2)}
require = tp.require


def fields(obj, keys, label):
    require(type(obj) is dict and obj.keys() == set(keys), f"invalid {label} fields")


def names(obj):
    require(type(obj) is dict, "expected name map")
    return [tp.name(k) for k in sorted(obj)]


def declared(expr, sorts):
    """Inspect type occurrences, including those in proof annotations."""
    if type(expr) is list and expr:
        if expr[0] == "atom":
            require(len(expr) == 2 and tp.name(expr[1]) in sorts, "undeclared sort")
        else:
            for y in expr[1:]:
                declared(y, sorts)


class Theory:
    def __init__(self, spec):
        fields(spec, ("sorts", "operations", "axioms"), "theory")
        sorts = spec["sorts"]
        require(type(sorts) is list, "sort list")
        self.sorts = sorted(tp.name(k) for k in sorts)
        require(len(set(self.sorts)) == len(sorts), "duplicate sort")
        ops = spec["operations"]
        self.ops = tuple(names(ops))
        self.ctx = [ops[k] for k in self.ops]
        for a in self.ctx:
            tp.sort(a)
            declared(a, self.sorts)
        self.signature = {"sorts": self.sorts, "operations": ops}
        self.axioms = {}
        for k in names(spec["axioms"]):
            term = tp.elaborate(spec["axioms"][k], self.ops)
            self.proposition(term)
            self.axioms[k] = term

    def proposition(self, term):
        declared(term, self.sorts)
        require(tp.infer(term, self.ctx) == tp.PROP, "expected proposition")


def walk(proof, term, ref, env=(), depth=0, local=0, source=False):
    """Map proof annotations and references, tracking term and proof binders."""
    op, args = tp.node(proof, {k: len(v) for k, v in RULES.items()})
    if op == "use":
        return ref(tp.name(args[0]), local)
    if op == "hyp":
        i = args[0]
        require(type(i) is int and 0 <= i < local, "hyp may only address local assumptions")
        return proof
    result = [op]
    for i, (arg, mode) in enumerate(zip(args, RULES[op])):
        bind = mode in ("b", "f")
        inner = env
        if bind and source:
            require(type(arg) is list and len(arg) == 2, "expected binder")
            inner = (tp.name(arg[0]),) + env
            arg = arg[1]
        if mode in ("p", "b"):
            result.append(walk(arg, term, ref, inner, depth + bind,
                               local + ((op, i) in ASSUME), source))
        else:
            result.append(term(arg, inner, depth + bind))
    return result


def named_proof(proof, ops):
    return walk(proof, lambda t, env, _: tp.elaborate(t, env),
                lambda k, _: ["use", k], ops, source=True)


def compiled_row(theory, src):
    fields(src, ("name", "goal", "proof"), "theorem")
    return {"name": tp.name(src["name"]), "goal": tp.elaborate(src["goal"], theory.ops),
            "proof": named_proof(src["proof"], theory.ops)}


def examine(theory, rows):
    """Recompute the dependency graph. An undeclared reference is always fatal."""
    require(type(rows) is list and rows, "empty theorem list")
    deps, edges = {}, {}
    for row in rows:
        fields(row, ("name", "goal", "proof"), "theorem")
        k = tp.name(row["name"])
        require(k not in deps and k not in theory.axioms, "duplicate statement")
        theory.proposition(row["goal"])
        direct = set()

        def record(key, _):
            require(key in deps or key in theory.axioms, f"unknown or forward reference {key}")
            direct.add(key)

        walk(row["proof"], lambda t, *_: declared(t, theory.sorts), record)
        edges[k] = sorted(direct)
        deps[k] = sorted({a for key in direct for a in deps.get(key, [key])})
    return deps, edges


def closure(rows, target, edges):
    wanted = {target}
    kept = []
    for row in reversed(rows):
        k = row["name"]
        if k in wanted:
            kept.append(row)
            wanted.update(edges[k])
    require(kept, "unknown theorem")
    return kept[::-1]


def seal(theory, rows, target):
    deps, edges = examine(theory, rows)
    selected = closure(rows, target, edges)
    cert = {"format": FORMAT, "signature": theory.signature,
            "assumptions": {k: theory.axioms[k] for k in deps[target]},
            "theorems": selected}
    verify(theory, cert)
    return cert


def compile_book(theory, book, target=None):
    fields(book, ("theorems",), "book")
    require(type(book["theorems"]) is list and book["theorems"], "empty book")
    rows = [compiled_row(theory, src) for src in book["theorems"]]
    # Check even the unused declarations when compiling a book.
    deps, _ = examine(theory, rows)
    lower(theory, rows, sorted({k for keys in deps.values() for k in keys}))
    return seal(theory, rows, rows[-1]["name"] if target is None else target)


def lower(theory, rows, axioms):
    """Discharge every imported fact explicitly. Only the pure kernel accepts proofs."""
    ctx = list(axioms)
    proofs = []
    for row in rows:
        positions = {k: i for i, k in enumerate(reversed(ctx))}
        proof = walk(row["proof"], lambda t, *_: t,
                     lambda k, n: ["hyp", n + positions[k]])
        proofs.append(proof)
        ctx.append(row["name"])
    goal = rows[-1]["goal"]
    proof = proofs[-1]
    # Cut a lemma L by (L ⇒ G) and L. Each proof occurs just once.
    for row, p in reversed(list(zip(rows[:-1], proofs[:-1]))):
        proof = ["mp", row["goal"], ["intro", proof], p]
    for k in reversed(axioms):
        goal = ["imp", theory.axioms[k], goal]
        proof = ["intro", proof]
    # ops[0] has index zero and is therefore the innermost binder.
    for a in theory.ctx:
        goal = ["all", a, goal]
        proof = ["gen", proof]
    core = {"format": tp.VERSION, "goal": goal, "proof": proof}
    tp.replay(core)
    return core


def verify(theory, cert):
    fields(cert, ("format", "signature", "assumptions", "theorems"), "certificate")
    require(cert["format"] == FORMAT and cert["signature"] == theory.signature,
            "format or signature mismatch")
    rows = cert["theorems"]
    deps, edges = examine(theory, rows)
    target = rows[-1]["name"]
    require(len(rows) == len(closure(rows, target, edges)), "unused theorem")
    axioms = deps[target]
    expected = {k: theory.axioms[k] for k in axioms}
    # Compare serialized JSON to avoid Python identifying False, 0 and 0.0.
    require(json.dumps(cert["assumptions"], sort_keys=True) == json.dumps(expected, sort_keys=True),
            "assumption mismatch")
    core = lower(theory, rows, axioms)
    return {"theorem": target, "goal": rows[-1]["goal"], "operations": list(theory.ops),
            "dependencies": deps, "direct": edges}, core


def map_type(a, sorts):
    if type(a) is str:
        return a
    if a[0] == "atom":
        return sorts[a[1]]
    return [a[0], map_type(a[1], sorts), map_type(a[2], sorts)]


class Interpretation:
    """A signature map and checked proofs of all translated source axioms."""
    def __init__(self, src, dst, assignment):
        fields(assignment, ("sorts", "operations", "proofs"), "interpretation")
        self.src, self.dst = src, dst
        self.sorts = assignment["sorts"]
        fields(self.sorts, src.sorts, "sort map")
        for a in self.sorts.values():
            tp.sort(a)
            declared(a, dst.sorts)
        fields(assignment["operations"], src.ops, "operation map")
        self.images = []
        for op, a in zip(src.ops, src.ctx):
            image = tp.elaborate(assignment["operations"][op], dst.ops)
            declared(image, dst.sorts)
            require(tp.infer(image, dst.ctx) == map_type(a, self.sorts),
                    f"wrong type for image of {op}")
            self.images.append(image)
        fields(assignment["proofs"], src.axioms, "axiom proofs")
        prefix = "image_"
        while any(k.startswith(prefix) for k in dst.axioms):
            prefix = "_" + prefix
        self.prefix = prefix
        self.rows = []
        for k, goal in src.axioms.items():
            proof = named_proof(assignment["proofs"][k], dst.ops)
            self.rows.append({"name": prefix + k, "goal": self.term(goal), "proof": proof})
        self.dependencies = {}
        if self.rows:
            self.dependencies, _ = examine(dst, self.rows)
            lower(dst, self.rows, sorted({k for ks in self.dependencies.values() for k in ks}))

    def term(self, t, depth=0):
        op, *args = t
        if op == "var":
            i = args[0]
            return t if i < depth else tp.replace(self.images[i - depth], amount=depth)
        if op in tp.BIND:
            return [op, map_type(args[0], self.sorts), self.term(args[1], depth + 1)]
        return [op, *(self.term(x, depth) for x in args)]

    def translate(self, cert):
        verify(self.src, cert)
        rows = self.rows.copy()
        for row in cert["theorems"]:
            proof = walk(row["proof"], lambda x, _, n: self.term(x, n),
                         lambda k, _: ["use", self.prefix + k])
            rows.append({"name": self.prefix + row["name"],
                         "goal": self.term(row["goal"]), "proof": proof})
        return seal(self.dst, rows, rows[-1]["name"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="cmd", required=True)
    for cmd in ("compile", "check", "core", "interpret"):
        p = subs.add_parser(cmd)
        p.add_argument("theory")
        if cmd == "compile":
            p.add_argument("book")
            p.add_argument("--target")
        elif cmd == "interpret":
            p.add_argument("destination")
            p.add_argument("assignment")
            p.add_argument("--certificate")
        else:
            p.add_argument("certificate")
    args = parser.parse_args()
    t = Theory(tp.load(args.theory))
    if args.cmd == "compile":
        out = compile_book(t, tp.load(args.book), args.target)
    elif args.cmd == "interpret":
        f = Interpretation(t, Theory(tp.load(args.destination)), tp.load(args.assignment))
        out = f.translate(tp.load(args.certificate)) if args.certificate else f.dependencies
    else:
        report, core = verify(t, tp.load(args.certificate))
        out = report if args.cmd == "check" else core
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as err:
        sys.exit(f"rejected: {err}")
