"""Compile all tracks once and check the results of the second programme on that build.

The modules added after the first programme are compared with stored statement
digests and axioms. With --replay the certificates are interpreted and applied,
and the altered statements of each track must be rejected.
"""
import argparse
from pathlib import Path
import sys
import tempfile

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check import dependency_paths
from release import inventory
from release.inventory import ROOT
from verify_lean import TRACKS, sources, verify

TABLES = ROOT / "release" / "second"


def stored():
    table = {}
    for path in sorted(TABLES.glob("*.tsv")):
        part = inventory.read(path)
        if any(module.split(".")[0] != path.stem for module, _ in part):
            raise ValueError(f"wrong track for {path.stem}")
        table.update(part)
    return table


def contracts(work, paths, record):
    first = inventory.fixed_contracts()
    old = {module for module, _ in first}
    roots, graph = sources(TRACKS)
    inventory.build(work)
    found = inventory.inspect(work, paths, graph, roots)
    exports = {key: row for key, row in found.items() if row.visibility == "export"}
    inventory.compare(first, {key: row for key, row in exports.items() if key[0] in old})
    new = {key: row for key, row in exports.items() if key[0] not in old}
    if record:
        TABLES.mkdir(exist_ok=True)
        for track in sorted({module.split(".")[0] for module, _ in new}):
            part = {key: row for key, row in new.items() if key[0].split(".")[0] == track}
            (TABLES / (track + ".tsv")).write_text(inventory.render(part), encoding="utf-8")
        print("RECORDED", len(new), "contracts", flush=True)
        return
    inventory.compare(stored(), new)
    print("PASS", len(first), "first and", len(new), "second programme contracts in",
          len({module for module, _ in exports}), "modules", flush=True)


def replay(work, paths, jobs):
    from comparison import family_replay, variation_replay
    from representation import check, mutations
    mutations.check(work, paths, jobs)
    check.bridge(work, paths)
    family_replay.link(work, paths)
    variation_replay.apply_checked(work, paths)
    print("PASS replay of the second programme", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--replay", action="store_true",
                        help="also apply the certificates and test the altered statements")
    parser.add_argument("--record", action="store_true",
                        help="write the tables from the compiled modules instead of comparing")
    args = parser.parse_args()
    paths = dependency_paths(ROOT / ".lake/packages")
    with tempfile.TemporaryDirectory(prefix="toposproof-second-") as folder:
        work = Path(folder)
        verify(TRACKS, work, args.jobs)
        contracts(work, paths, args.record)
        if args.replay:
            replay(work, paths, args.jobs)


if __name__ == "__main__":
    main()
