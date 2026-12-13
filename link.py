"""Check a theory book one TPW/1 packet at a time and link typed proofs in Lean."""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import theory as th
import toposproof as tp
import typed
import wire


@dataclass(frozen=True)
class Step:
    name: str
    inputs: tuple
    data: bytes


@dataclass(frozen=True)
class Plan:
    sorts: tuple
    operations: tuple
    axioms: tuple
    steps: tuple
    targets: tuple

    def report(self):
        return dict(sorts=self.sorts, operations=self.operations, axioms=self.axioms,
                    targets=self.targets, steps=[dict(name=s.name, inputs=s.inputs,
                    bytes=len(s.data), sha256=sha256(s.data).hexdigest()) for s in self.steps])

    def digest(self):
        # Include the correspondence with source names as well as the wire hashes.
        text = json.dumps(self.report(), sort_keys=True, separators=(",", ":"))
        return sha256(text.encode("ascii")).hexdigest()


def plan(theory, book, targets=()):
    """Check every source declaration, retaining only the requested proof closure."""
    th.fields(book, ("theorems",), "book")
    tp.require(type(book["theorems"]) is list and book["theorems"], "empty theorem list")
    rows = [th.compiled_row(theory, src) for src in book["theorems"]]
    deps, edges = th.examine(theory, rows)
    targets = tuple(targets or [rows[-1]["name"]])
    tp.require(len(targets) == len(set(targets)) and set(targets) <= deps.keys(),
               "invalid targets")
    needed = set(targets)
    for row in reversed(rows):
        if row["name"] in needed:
            needed.update(edges[row["name"]])
    formulas = theory.axioms.copy()
    steps = []
    for row in rows:
        name = row["name"]
        refs = edges[name]
        positions = {k: i for i, k in enumerate(refs)}
        proof = th.walk(row["proof"], lambda t, *_: t,
                        lambda k, n: ["hyp", n + positions[k]])
        packet = wire.Packet(theory.ctx, [formulas[k] for k in refs], row["goal"], proof)
        # encode validates the whole sequent, including the proof against these inputs.
        try:
            data = wire.encode(packet, theory.sorts)
        except ValueError as error:
            raise ValueError(f"{name}: {error}") from error
        if name in needed:
            steps.append(Step(name, tuple(refs), data))
        formulas[name] = row["goal"]
    return Plan(tuple(theory.sorts), theory.ops, tuple(sorted(needed & theory.axioms.keys())),
                tuple(steps), targets)


def render(bundle, namespace="LinkedBook", *, packed=False):
    """Emit explicit sequents, byte strings, typed witnesses and a proof of each cut."""
    return modules(bundle, namespace, packed=packed, budget=None)[0][1]


def packet_sources(predecessors, namespace):
    """Untrusted hints for naming previously compiled witnesses with the same bytes."""
    names = {namespace}
    index = {}
    for name, previous in predecessors:
        tp.require(type(name) is str and re.fullmatch("[A-Z][A-Za-z0-9]*", name)
                   and name not in names, "invalid or repeated predecessor")
        names.add(name)
        for i, step in enumerate(previous.steps):
            index.setdefault(step.data, (name, i))
    return index


def modules(bundle, namespace="LinkedBook", *, packed=False, budget=48000, predecessors=()):
    """Group whole packets by wire size. Only the last module exports the target theorems."""
    tp.require(re.fullmatch("[A-Z][A-Za-z0-9]*", namespace), "invalid namespace")
    tp.require(budget is None or type(budget) is int and budget > 0, "invalid module budget")
    tp.require(bundle.steps, "empty book")
    tp.require(not predecessors or packed, "previous packets require packed generation")
    sources = packet_sources(predecessors, namespace)
    imports = set()
    writer = typed.Writer()
    packets = [wire.decode(s.data) for s in bundle.steps]
    context = packets[0].context
    ctx = writer.ctx(context)
    premises = {}
    goals = {}
    for step, p in zip(bundle.steps, packets):
        tp.require(p.context == context and len(step.inputs) == len(p.premises),
                   "step context or arity mismatch")
        tp.require(step.name not in goals and step.name not in bundle.axioms, "duplicate step")
        for k, f in zip(step.inputs, p.premises):
            if k in bundle.axioms:
                tp.require(premises.setdefault(k, f) == f, "changed axiom")
            else:
                tp.require(goals.get(k) == f, "missing or mismatched input")
        goals[step.name] = p.goal
    tp.require(premises.keys() == set(bundle.axioms), "unused axiom")
    tp.require(set(bundle.targets) <= goals.keys(), "missing target")
    laws = ", ".join(writer.term(premises[k], context) for k in bundle.axioms)
    writer.lines.append(f"def laws : Hyps {ctx} := [{laws}]")
    derivations = {}
    for i, k in enumerate(bundle.axioms):
        prop = writer.term(premises[k], context)
        writer.lines.append(f"def input_{k} : Deriv laws {prop} := .hyp {i} rfl")
        derivations[k] = "input_" + k
    parts = []
    used = 0
    for i, (step, packet) in enumerate(zip(bundle.steps, packets)):
        if budget and used and used + len(step.data) > budget:
            writer.lines.append(f"#print axioms proof_{bundle.steps[i-1].name}")
            parts.append((f"{namespace}Part{len(parts)}", writer.lines))
            # Retain the name table. Each file imports all earlier definitions.
            writer.lines = []
            used = 0
        used += len(step.data)
        hyps = ", ".join(writer.term(p, context) for p in packet.premises)
        h = writer.name("h", f"Hyps {ctx}", f"[{hyps}]")
        goal = writer.term(packet.goal, context)
        if packed:
            from backend.graph import Graph, octets
            data = octets(step.data)
            if step.data in sources:
                previous, number = sources[step.data]
                imports.add(previous)
                # Generate the expected Statement and the literal bytes afresh.
                # No assumptions or input links from the old book are copied.
                witness = f"{previous}.packet{number}"
            else:
                witness = Graph().witness(packet)
        else:
            data = str(list(step.data))
            proof = writer.proof(packet.proof, packet.goal, context, h)
            witness = f"⟨{proof}, by rfl⟩"
        args = ".nil"
        for k in reversed(step.inputs):
            args = f"(.cons {derivations[k]} {args})"
        lemma = "proof_" + step.name
        qualifier = "noncomputable " if packed else ""
        writer.lines.extend([
            f"def stmt{i} : Statement := ⟨{ctx}, {h}, {goal}⟩",
            f"def bytes{i} : Bytes := {data}",
            f"{qualifier}def packet{i} : Witness stmt{i} bytes{i} := {witness}",
            f"def {lemma} : Deriv laws {goal} := packet{i}.link {args}",
        ])
        derivations[step.name] = lemma
    for target in bundle.targets:
        goal = writer.term(goals[target], context)
        writer.lines.append(f"""
def goal_{target} : Form {ctx} := {goal}
theorem valid_{target} {{E : Base}} [Topos E] (M : Model E) :
    Included (M.premises laws) (M.denote goal_{target}) :=
  proof_{target}.inclusion M

theorem interpreted_{target} {{E : Base}} [Topos E] {{M : Model E}} (F : M.TheoryModel laws) :
    Holds (Model.eval goal_{target} F.ops) :=
  proof_{target}.in_model F

#print axioms valid_{target}
#print axioms interpreted_{target}""")
    parts.append((namespace, writer.lines))
    module = "backend.Graph" if packed else "metatheory.Link"
    if imports:
        tp.require(imports.isdisjoint(name for name, _ in parts), "predecessor shadows module")
        module += "".join("\nimport " + name for name in sorted(imports))
    files = []
    for name, lines in parts:
        defs = "\n".join(lines)
        files.append((name, f"""import {module}

noncomputable section
namespace {namespace}
open ToposProof ToposProof.Base ToposProof.Wire
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

{defs}
end {namespace}
end
"""))
        module = name
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("signature", type=Path)
    parser.add_argument("book", type=Path)
    parser.add_argument("targets", nargs="*")
    parser.add_argument("--lean", action="store_true", help="emit a Lean proof instead of a report")
    parser.add_argument("--packed", action="store_true", help="use the Lean graph elaborator")
    parser.add_argument("--namespace", default="LinkedBook")
    args = parser.parse_args()
    try:
        result = plan(th.Theory(tp.load(args.signature)), tp.load(args.book), args.targets)
        if args.lean or args.packed:
            sys.stdout.write(render(result, args.namespace, packed=args.packed))
        else:
            print(json.dumps(dict(sha256=result.digest(), **result.report()), indent=2))
    except (ValueError, RecursionError, OSError) as e:
        sys.exit(f"rejected: {e}")


if __name__ == "__main__":
    main()
