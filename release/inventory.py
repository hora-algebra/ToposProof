"""Contracts for Lean declarations, checked from the imported kernel environment."""
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOW = {"propext", "Quot.sound", "Classical.choice"}
COLUMNS = "module\tdeclaration\tkind\tvisibility\ttype_sha256\ttransitive_axioms\n"


@dataclass(frozen=True)
class Contract:
    kind: str
    visibility: str
    digest: str
    axioms: tuple

    def __post_init__(self):
        if self.kind not in {"def", "thm", "inductive", "ctor", "rec", "opaque"}:
            raise ValueError("unexpected declaration kind " + self.kind)
        if self.visibility not in {"export", "internal", "compiler"}:
            raise ValueError("unexpected visibility " + self.visibility)
        if not re.fullmatch("[a-f0-9]{64}", self.digest):
            raise ValueError("invalid statement hash")
        if not set(self.axioms) <= ALLOW or tuple(sorted(set(self.axioms))) != self.axioms:
            raise ValueError(f"invalid axiom set {self.axioms}")


def add(table, module, name, entry):
    if not module or not name or any(c in module + name for c in "\t\r\n"):
        raise ValueError("invalid declaration name")
    if (module, name) in table:
        raise ValueError(f"duplicate declaration {module} {name}")
    table[module, name] = entry


def decode(path):
    table = {}
    with path.open(encoding="utf-8") as lines:
        for row in lines:
            module, name, kind, public, unsafe, axioms, ast = json.loads(row)
            if unsafe and not (kind == "def" and name.endswith(".ctorIdx._impl")):
                raise ValueError(f"unsafe declaration {name}")
            # The full TrackAudit also verifies the bodies of compiler tag readers.
            flag = "compiler" if unsafe else "export" if public else "internal"
            data = json.dumps(ast, separators=(",", ":"), ensure_ascii=True).encode("ascii")
            add(table, module, name, Contract(kind, flag, sha256(data).hexdigest(),
                                               tuple(sorted(axioms))))
    if not table:
        raise ValueError("empty declaration inventory")
    return table


def render(table):
    rows = [COLUMNS]
    for (module, name), c in sorted(table.items()):
        row = [module, name, c.kind, c.visibility, c.digest, ",".join(c.axioms) or "-"]
        rows.append("\t".join(row) + "\n")
    return "".join(rows)


def read(path):
    rows = path.read_text(encoding="utf-8").splitlines(keepends=True)
    if len(rows) < 2 or rows[0] != COLUMNS:
        raise ValueError("invalid declaration inventory")
    table = {}
    for line in rows[1:]:
        module, name, kind, flag, digest, raw = line.rstrip("\n").split("\t")
        axioms = () if raw == "-" else tuple(raw.split(","))
        add(table, module, name, Contract(kind, flag, digest, axioms))
    return table


def compare(expected, actual):
    if not expected:
        raise ValueError("empty specification")
    for key, contract in expected.items():
        label = " ".join(key)
        if key not in actual:
            raise ValueError("missing declaration " + label)
        found = actual[key]
        if contract.kind != found.kind or contract.visibility != found.visibility:
            raise ValueError("changed declaration kind or visibility " + label)
        if contract.digest != found.digest:
            raise ValueError("changed statement " + label)
        if contract.axioms != found.axioms:
            raise ValueError("changed axiom set " + label)
    extra = sorted(actual.keys() - expected.keys())
    if extra:
        raise ValueError("unexpected declaration " + " ".join(extra[0]))


def invoke(work, paths, *args):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(x) for x in (work, *paths)))
    subprocess.run(["lean", "-j2", "-s65536", "-DwarningAsError=true", *args], cwd=work,
                   env=env, check=True)


def build(work):
    src = Path("release/Inventory.lean")
    (work / src.parent).mkdir(exist_ok=True)
    (work / src).write_bytes((ROOT / src).read_bytes())
    invoke(work, (), "-o", src.with_suffix(".olean"), src)


def inspect(work, paths, modules, roots=None):
    modules = sorted(modules)
    roots = modules if roots is None else sorted(roots)
    if not modules or any(not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_.]*", s) for s in modules + roots):
        raise ValueError("bad module list")
    imports = "".join(f"import {name}\n" for name in roots)
    names = ", ".join(chr(96) + name for name in modules)
    with tempfile.TemporaryDirectory(dir=work) as folder:
        file = Path(folder) / "types.jsonl"
        target = json.dumps(file.relative_to(work).as_posix())
        source = imports + f"""import release.Inventory
set_option maxRecDepth 500000
set_option maxHeartbeats 0
run_cmd do
  Lean.Elab.Command.liftCoreM <| ToposProof.Inventory.write {target} #[{names}]
"""
        (work / "ReadTypes.lean").write_text(source)
        invoke(work, paths, "ReadTypes.lean")
        return decode(file)


def fixed_contracts():
    table = {}
    for track in ("metatheory", "gravity", "comparison", "representation", "GR"):
        part = read(ROOT / "release" / "first" / (track + ".tsv"))
        if any(module.split(".")[0] != track for module, name in part):
            raise ValueError(f"wrong track for {track}")
        table.update(part)
    return table


def probes():
    """Compile every variant successfully before comparing the declarations."""
    with tempfile.TemporaryDirectory(prefix="toposproof-contracts-") as scratch:
        directory = Path(scratch)
        build(directory)

        def test(source):
            (directory / "Fixture.lean").write_text(source + "\n")
            invoke(directory, (), "-o", "Fixture.olean", "Fixture.lean")
            return inspect(directory, (), ["Fixture"])

        ty = "∀ p q : Prop, (p → q) → p → q"
        simple = "fun _ _ f x => f x"
        pre = f"theorem keep : {ty} := "
        base = test(pre + simple)
        compare(base, test("theorem keep : ∀ a b : Prop, (a → b) → a → b := fun _ _ h y => h y"))
        # Each fixture exports the same number of theorems.
        for name, source, reason in (
            ("delete", "theorem unrelated : True := trivial", "missing declaration"),
            ("weaken", "theorem keep : True := trivial", "changed statement"),
            ("premise", f"theorem keep (h : False) : {ty} := False.elim h", "changed statement"),
            ("axioms", pre + "fun _ _ f x => Eq.mp (propext Iff.rfl) (f x)", "changed axiom set"),
        ):
            changed = test(source)
            if len(base) != len(changed):
                raise ValueError("fixture must preserve count")
            try:
                compare(base, changed)
            except ValueError as err:
                if not str(err).startswith(reason + " Fixture keep"):
                    raise
                print("REJECT", name, str(err), flush=True)
            else:
                raise ValueError(f"missed change {name}")


def checked_source(work, jobs, report):
    from check import dependency_paths
    from verify_lean import TRACKS, sources, verify
    paths = dependency_paths(ROOT / ".lake/packages")
    roots, graph = sources(TRACKS)
    expected = fixed_contracts()
    modules = {key[0] for key in expected}
    missing = modules - graph.keys()
    if missing:
        raise ValueError("missing module " + min(missing))
    verify(TRACKS, work, jobs)
    build(work)
    found = inspect(work, paths, graph, roots)
    exports = {key: row for key, row in found.items()
               if key[0] in modules and row.visibility == "export"}
    compare(expected, exports)
    (report / "declarations.tsv").write_text(render(found), encoding="utf-8")
    print("PASS", len(exports), "exported declaration contracts in", len(modules),
          "modules,", len(found), "records including compiler and internal names", flush=True)
    return paths


if __name__ == "__main__":
    import argparse
    import sys
    sys.path.insert(0, str(ROOT))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="a new directory for the result")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    args.report.mkdir()
    probes()
    with tempfile.TemporaryDirectory(prefix="toposproof-types-") as tmp:
        checked_source(Path(tmp), args.jobs, args.report)
