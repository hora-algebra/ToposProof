"""TPW/1 binary exchange for open ToposProof sequents. See docs/wire.md."""
import argparse
from dataclasses import dataclass
import json
import re
from pathlib import Path
import sys

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
import theory as th
import toposproof as tp

MAGIC = bytes([84, 80, 1])
TERMS = ("var", "unit", "top", "bot", "fst", "snd", "pair", "app", "eq", "conj",
         "disj", "imp", "lam", "all", "ex")
RULES = ("hyp", "truth", "absurd", "intro", "mp", "both", "first", "second",
         "left", "right", "cases", "gen", "inst", "witness", "unpack", "refl",
         "rewrite", "beta", "proj", "eta", "unique", "ext", "iff")


@dataclass
class Packet:
    context: list
    premises: list
    goal: list
    proof: list

    def validate(self):
        for a in self.context:
            tp.sort(a)
        for h in self.premises:
            tp.require(tp.infer(h, self.context) == tp.PROP, "premise must be a formula")
        tp.check(self.goal, self.proof, self.context, self.premises)

    def statement(self):
        return dict(context=self.context, premises=self.premises, goal=self.goal)


def from_theory(theory, cert):
    """Undo the outer universal closures and axiom implications only."""
    report, core = th.verify(theory, cert)
    p, d = core["goal"], core["proof"]
    for a in reversed(theory.ctx):
        tp.require(p[:2] == ["all", a] and d[0] == "gen", "operation closure")
        p, d = p[2], d[1]
    ax = report["dependencies"][report["theorem"]]
    for k in ax:
        tp.require(p[:2] == ["imp", theory.axioms[k]] and d[0] == "intro", "axiom closure")
        p, d = p[2], d[1]
    packet = Packet(theory.ctx, [theory.axioms[k] for k in reversed(ax)], p, d)
    return packet, dict(sorts=theory.sorts, operations=list(theory.ops), premises=ax[::-1])


def from_core(core):
    tp.replay(core)
    sorts = set()

    def visit(t):
        if type(t) is list:
            if t[0] == "atom":
                sorts.add(t[1])
            else:
                for c in t[1:]:
                    visit(c)
    visit(core["goal"])
    visit(core["proof"])
    return Packet([], [], core["goal"], core["proof"]), dict(sorts=sorted(sorts))


def encode(packet, sorts):
    return MAGIC + bytes(body_tokens(packet, sorts))


def body_tokens(packet, sorts):
    """Common typed body. Each wire version frames the numbers separately."""
    packet.validate()
    out = []

    def ty(a):
        if a == "One":
            out.append(1)
        elif a == tp.PROP:
            out.append(2)
        elif a[0] == "atom":
            out.extend([0, sorts.index(a[1])])
        else:
            out.append(3 if a[0] == "prod" else 4)
            ty(a[1])
            ty(a[2])

    def term(t):
        op, *xs = t
        out.append(TERMS.index(op))
        if op == "var":
            out.append(xs[0])
        elif op in tp.BIND:
            ty(xs[0])
            term(xs[1])
        else:
            for x in xs:
                term(x)

    def proof(p):
        rule, *xs = p
        out.append(RULES.index(rule))
        for kind, x in zip(tp.RULES[rule], xs):
            if kind == "i":
                out.append(x)
            elif kind in ("p", "b"):
                proof(x)
            else:
                term(x)

    out.append(len(packet.context))
    for a in packet.context:
        ty(a)
    out.append(len(packet.premises))
    for p in packet.premises:
        term(p)
    term(packet.goal)
    proof(packet.proof)
    return out


def decode(data):
    tp.require(type(data) is bytes and data.startswith(MAGIC), "TPW/1 header")
    return read_body(data[len(MAGIC):])


def read_body(tokens, sorts=None):
    it = iter(tokens)

    def byte():
        b = next(it, None)
        tp.require(b is not None, "truncated packet")
        tp.require(type(b) is int and b >= 0, "invalid token")
        return b

    def ty():
        tag = byte()
        tp.require(tag < 5, "type opcode")
        if tag == 0:
            i = byte()
            return ["atom", "s" + str(i) if sorts is None else tp.index(i, sorts)]
        if tag < 3:
            return "One" if tag == 1 else tp.PROP
        return ["prod" if tag == 3 else "arr", ty(), ty()]

    def term():
        op = tp.index(byte(), TERMS)
        if op == "var":
            return [op, byte()]
        if op in tp.BIND:
            return [op, ty(), term()]
        return [op, *(term() for _ in range(tp.TERMS[op]))]

    def proof():
        rule = tp.index(byte(), RULES)
        args = {"i": byte, "t": term, "p": proof, "b": proof, "f": term}
        return [rule, *(args[k]() for k in tp.RULES[rule])]

    pkt = Packet([ty() for _ in range(byte())], [term() for _ in range(byte())], term(), proof())
    tp.require(next(it, None) is None, "trailing bytes")
    pkt.validate()
    return pkt


def lean_ty(a):
    if a == "One":
        return ".one"
    if a == tp.PROP:
        return ".prop"
    if a[0] == "atom":
        return f"(.atom {int(a[1][1:])})"
    return f"(.{a[0]} {lean_ty(a[1])} {lean_ty(a[2])})"


def lean_term(t):
    op, *xs = t
    if op == "var":
        return "(.var " + "(.s " * xs[0] + ".z" + ")" * xs[0] + ")"
    if op in tp.BIND:
        return f"(.bind (.{op} (a := {lean_ty(xs[0])})) {lean_term(xs[1])})"
    tag = ("lit", "un", "bin")[len(xs)]
    return "(." + tag + " ." + op + "".join(" " + lean_term(x) for x in xs) + ")"


def matching_descriptions(premises):
    """Collect hints only. Lean recomputes exact equality to the proven schema."""
    from developments.description import description
    hints = []
    for p in premises:
        if p[0] != "all" or p[1][0] != "arr" or p[1][2][0] != "arr":
            continue
        a, b = p[1][1], p[1][2][1]
        if p == tp.elaborate(description(a, b), ()) and (a, b) not in hints:
            hints.append((a, b))
    return hints


def lean(data, namespace="Replay", discharge_descriptions=False):
    """Emit an explicit statement. Lean checks the octets by kernel reduction."""
    tp.require(re.fullmatch("[A-Z][A-Za-z0-9]*", namespace), "invalid namespace")
    pkt = decode(data)
    ctx = "[" + ", ".join(map(lean_ty, pkt.context)) + "]"
    hyps = "[" + ", ".join(map(lean_term, pkt.premises)) + "]"
    extra = ""
    dep = "Certificate"
    if discharge_descriptions:
        candidates = matching_descriptions(pkt.premises)
        hints = ", ".join(f"({lean_ty(a)}, {lean_ty(b)})" for a, b in candidates)
        dep = "Description"
        extra = f"""
def descriptions : List (Ty × Ty) := [{hints}]

theorem reduced {{E : Base}} [Topos E] {{M : Model E}}
    (F : M.TheoryModel (remaining descriptions statement.premises)) :
    Holds (Model.eval statement.goal F.ops) :=
  withDescriptions accepted descriptions F

#print axioms reduced
"""
    return f"""import metatheory.{dep}

namespace {namespace}
open ToposProof ToposProof.Wire ToposProof.Base
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def bytes : Bytes := {list(data)}
def statement : Statement := ⟨{ctx}, {hyps}, {lean_term(pkt.goal)}⟩

theorem accepted : accepts statement bytes = true := by rfl

theorem valid {{E : Base}} [Topos E] (M : Model E) :
    Included (M.premises statement.premises) (M.denote statement.goal) :=
  sound accepted M

theorem interpreted {{E : Base}} [Topos E] {{M : Model E}}
    (F : M.TheoryModel statement.premises) :
    Holds (Model.eval statement.goal F.ops) := interpret accepted F

#print axioms interpreted
{extra}end {namespace}"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="cmd", required=True)
    pack = cmd.add_parser("pack")
    pack.add_argument("certificate")
    pack.add_argument("output", type=Path)
    pack.add_argument("--theory")
    for k in ("check", "lean"):
        parser_k = cmd.add_parser(k)
        parser_k.add_argument("input", type=Path)
        if k == "lean":
            parser_k.add_argument("--namespace", default="Replay")
            parser_k.add_argument("--discharge-descriptions", action="store_true")
    args = parser.parse_args()
    if args.cmd == "pack":
        cert = tp.load(args.certificate)
        if args.theory:
            pkt, meta = from_theory(th.Theory(tp.load(args.theory)), cert)
        else:
            pkt, meta = from_core(cert)
        data = encode(pkt, meta["sorts"])
        decode(data)
        args.output.write_bytes(data)
        print(json.dumps(meta))
    elif args.cmd == "lean":
        print(lean(args.input.read_bytes(), args.namespace, args.discharge_descriptions))
    else:
        print(json.dumps(decode(args.input.read_bytes()).statement()))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as err:
        sys.exit(f"rejected: {err}")
