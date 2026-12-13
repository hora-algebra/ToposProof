"""Read ToposProof modules and emit independently checkable certificates."""
import argparse
import json
from pathlib import Path
import sys

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from frontend.compiler import compile_module
from frontend.proofs import render
from frontend.terms import Context


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for name in ("check", "build"):
        cmd = actions.add_parser(name)
        cmd.add_argument("file", type=Path, help="entry module, e.g. examples/source/Split.tp")
        cmd.add_argument("--target", help="local theorem name, default last")
        if name == "check":
            cmd.add_argument("--show", action="store_true", help="print the elaborated statement")
        else:
            cmd.add_argument("--emit", choices=("core", "theory", "certificate", "wire", "wire2", "lean"),
                             default="core")
            cmd.add_argument("--namespace", help="Lean output namespace, e.g. SourceDisk")
    replay = actions.add_parser("verify", help="check TPW/2 against a proof-free declaration")
    replay.add_argument("input", type=Path, help="TPW/2 binary certificate")
    replay.add_argument("--expect", required=True, type=Path, help="independent .tp statement")
    replay.add_argument("--lean", action="store_true", help="emit an exact Lean replay")
    replay.add_argument("--namespace", help="Lean namespace for --lean")
    args = parser.parse_args()
    if args.action == "verify":
        import wire2
        from frontend.expectation import read
        if not args.lean and args.namespace is not None:
            parser.error("--namespace requires --lean")
        expected, labels = read(args.expect)
        data = args.input.read_bytes()
        if args.lean:
            name = args.namespace if args.namespace is not None else "ExpectedProof"
            print(wire2.lean(data, expected, name), end="")
        else:
            wire2.verify(data, expected)
            print("accepted", labels[expected.target])
            print("axioms", ", ".join(labels[k] for k in expected.used) or "none")
        return
    if args.action == "build" and args.namespace is not None and args.emit != "lean":
        parser.error("--namespace requires --emit lean")
    result = compile_module(args.file, args.target)
    if args.action == "check":
        print("accepted", result.labels[result.target])
        print("axioms", ", ".join(result.assumptions) or "none")
        if args.show:
            ctx = Context(None, {}, result.theory.ops, tuple(result.theory.ctx), {})
            print(render(result.report["goal"], ctx))
    elif args.emit == "wire2":
        import wire2
        sys.stdout.buffer.write(wire2.build(result))
    elif args.emit == "wire":
        sys.stdout.buffer.write(result.binary())
    elif args.emit == "lean":
        import typed
        print(typed.Writer().render(result.binary(), args.namespace if args.namespace is not None else "SourceProof"), end="")
    else:
        data = {"core": result.core, "theory": result.spec, "certificate": result.certificate}
        print(json.dumps(data[args.emit], sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as err:
        sys.exit(f"rejected: {err}")
