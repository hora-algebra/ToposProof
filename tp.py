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
            cmd.add_argument("--emit", choices=("core", "theory", "certificate", "wire", "lean"),
                             default="core")
            cmd.add_argument("--namespace", help="Lean output namespace, e.g. SourceDisk")
    args = parser.parse_args()
    if args.action == "build" and args.namespace is not None and args.emit != "lean":
        parser.error("--namespace requires --emit lean")
    result = compile_module(args.file, args.target)
    if args.action == "check":
        print("accepted", result.labels[result.target])
        print("axioms", ", ".join(result.assumptions) or "none")
        if args.show:
            ctx = Context(None, {}, result.theory.ops, tuple(result.theory.ctx), {})
            print(render(result.report["goal"], ctx))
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
