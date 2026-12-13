"""TPW/2. Variable-width natural numbers and a separate named expectation."""
from dataclasses import dataclass
import json

import theory as th
import toposproof as tp
import wire

MAGIC = b"TP\x02"


def pack(words):
    """Canonical unsigned LEB128 for every token, including the counts."""
    out = bytearray()
    for n in words:
        tp.require(type(n) is int and n >= 0, "expected a natural number")
        while n >= 128:
            out.append(128 + n % 128)
            n //= 128
        out.append(n)
    return bytes(out)


def unpack(data):
    tp.require(type(data) is bytes, "expected a byte string")
    result = []
    value = shift = 0
    for b in data:
        value |= (b & 127) << shift
        if b >= 128:
            shift += 7
        else:
            tp.require(not shift or b != 0, "noncanonical integer")
            result.append(value)
            value = shift = 0
    tp.require(shift == 0, "truncated integer")
    return result


@dataclass(frozen=True)
class Expectation:
    """The complete signature, available axioms, exact stack and named goal."""
    theory: th.Theory
    target: str
    used: tuple
    goal: list

    def __post_init__(self):
        tp.name(self.target)
        tp.require(self.target not in self.theory.axioms, "target is an axiom")
        tp.require(self.used == tuple(sorted(set(self.used))), "noncanonical axiom list")
        tp.require(all(k in self.theory.axioms for k in self.used), "unknown axiom")
        self.theory.proposition(self.goal)

    @classmethod
    def from_result(cls, result):
        deps = result.report["dependencies"][result.target]
        return cls(result.theory, result.target, tuple(deps), result.report["goal"])

    def key(self):
        # Include unused axioms and the order of the chosen hypotheses.
        # Exact comparison avoids a collision-resistance assumption.
        obj = dict(signature=self.theory.signature, axioms=self.theory.axioms,
                   premises=self.used[::-1], target=self.target)
        return json.dumps(obj, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode("ascii")

    def statement(self):
        return dict(context=self.theory.ctx, goal=self.goal,
                    premises=[self.theory.axioms[k] for k in reversed(self.used)])

    def check(self, packet):
        tp.require(packet.statement() == self.statement(), "wrong sequent for expected theorem")


def encode(packet, sorts, key=b""):
    tp.require(type(key) is bytes, "expected identity bytes")
    return pack([*MAGIC, len(key), *key, *wire.body_tokens(packet, sorts)])


def build(result):
    expected = Expectation.from_result(result)
    packet, meta = result.packet()
    expected.check(packet)
    return encode(packet, meta["sorts"], expected.key())


def decode(data, sorts, key=b""):
    tp.require(type(data) is bytes and data.startswith(MAGIC), "TPW/2 header")
    tp.require(type(key) is bytes, "expected identity bytes")
    tokens = unpack(data[len(MAGIC):])
    tp.require(tokens and tokens[0] == len(key) and tokens[1:1+len(key)] == list(key),
               "theory, axiom list or target mismatch")
    packet = wire.read_body(tokens[1+len(key):], sorts)
    tp.require(encode(packet, sorts, key) == data, "noncanonical certificate")
    return packet


def verify(data, expected):
    packet = decode(data, expected.theory.sorts, expected.key())
    expected.check(packet)
    return packet


def indexed(data, expected):
    """Use the reader's statement and number its atoms for a host proof checker."""
    packet = verify(data, expected)
    positions = {a: "s" + str(i) for i, a in enumerate(expected.theory.sorts)}

    def numeric(t):
        if type(t) is not list:
            return t
        if t and t[0] == "atom":
            return ["atom", positions[t[1]]]
        return [numeric(x) for x in t]

    # Take the header from the verifier's input. Only the proof comes from
    # the producer. The kernel compares its exact encoding with every byte.
    s = expected.statement()
    return wire.Packet(numeric(s["context"]), numeric(s["premises"]),
                       numeric(s["goal"]), numeric(packet.proof))


def lean(data, expected, namespace="ExpectedProof"):
    """Type the independent expectation and prove exact byte acceptance in Lean."""
    import re
    from typed import Writer
    tp.require(re.fullmatch("[A-Z][A-Za-z0-9]*", namespace), "invalid namespace")
    packet = indexed(data, expected)
    w = Writer()
    g = packet.context
    ctx = w.ctx(g)
    hyps = [w.term(x, g) for x in packet.premises]
    stack = w.name("h", "Hyps " + ctx, "[" + ", ".join(hyps) + "]")
    goal = packet.goal
    p = w.term(goal, g)
    d = w.proof(packet.proof, goal, g, stack)
    declarations = "\n".join(w.lines)
    return f"""import metatheory.Wide

namespace {namespace}
open ToposProof ToposProof.Base ToposProof.Wire
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

{declarations}

def statement : Statement := ⟨{ctx}, {stack}, {p}⟩
def key : Wide.Identity := {list(expected.key())}
def bytes : Bytes := {list(data)}

theorem accepted : Wide.accepts key statement bytes = true := by
  apply (Wide.validEncoding _ _ _).mpr
  refine ⟨{d}, ?_⟩
  exact (Varint.unpack_iff _ _).mp (by rfl)

theorem valid {{E : Base}} [Topos E] (M : Model E) :
    Included (M.premises statement.premises) (M.denote statement.goal) :=
  Wide.sound accepted M

theorem interpreted {{E : Base}} [Topos E] {{M : Model E}}
    (F : M.TheoryModel statement.premises) :
    Holds (Model.eval statement.goal F.ops) := Wide.interpret accepted F

#print axioms accepted
#print axioms interpreted
end {namespace}
"""
