"""Replay the first programme from the committed source of one revision.

See docs/integrated-replay.md. The source is exported with git archive into a new
directory. Every stage runs the checkers contained in that export."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import threading
import time

HERE = Path(__file__).resolve()
FORMAT = "ToposProof/IntegratedReplay-1"
EXIT = {"PASS": 0, "FAIL": 1, "INCOMPLETE": 2}
# Books whose statements belong to the second programme.
SECOND = ("FlatFamily", "Overlap", "Families")
BUDGET = 32000


# Stages. Each function runs in its own process with the export first on sys.path.

class Recorder:
    """Keep the source hash, the printed audit and the olean of every generated module."""

    def __init__(self, path):
        self.path, self.modules = path, []

    def install(self):
        from metatheory import replay
        if any(m in sys.modules for m in ("gravity.replay", "metatheory.check_links")):
            raise RuntimeError("recorder installed too late")
        original = replay.run

        def run(tmp, name, proof, extra_paths=(), *, save=False):
            if name in (row[0] for row in self.modules):
                raise ValueError("repeated generated module " + name)
            audit = original(tmp, name, proof, extra_paths, save=True)
            self.modules.append((name, sha256(proof.encode()).hexdigest(), audit))
            self.write(False)
            return audit

        replay.run = run

    def write(self, complete, **extra):
        data = dict(complete=complete, modules=self.modules, **extra)
        self.path.write_text(json.dumps(data), encoding="utf-8")

    def table(self, work, paths, separately):
        """Read the generated declarations back from the compiled modules."""
        from release import inventory
        names = [row[0] for row in self.modules]
        # An application repeats the bridge of its book, so it needs its own environment.
        alone = [n for n in names if separately or n.endswith("Applied")]
        joint = [n for n in names if n not in alone]
        found = {}
        for group in [[n] for n in alone] + ([joint] if joint else []):
            found.update(inventory.inspect(work, paths, group))
        cross_check(self.modules, found)
        return inventory.render(found)


def cross_check(modules, table):
    """Compare Lean's printed axiom lists with the inventory of the same modules."""
    if {m for m, _ in table} != {row[0] for row in modules}:
        raise ValueError("generated modules differ from the inventory")
    for module, _, audit in modules:
        for name, printed in audit.items():
            if (module, name) not in table:
                raise ValueError(f"no compiled declaration {module} {name}")
            if tuple(sorted(re.split(r",\s*", printed))) != table[module, name].axioms:
                raise ValueError(f"axioms disagree for {module} {name}")


def contracts(tree, work, report, jobs, paths):
    from release import inventory
    inventory.probes()
    inventory.checked_source(work, jobs, report)


def metatheory(tree, work, report, jobs, paths):
    from metatheory import check, replay
    from metatheory import check_links
    from backend import check as graph
    from hosts import common
    import typed
    compiled(work, "metatheory", check.MODULES)
    for name in ("Corpus", *replay.BOOKS):
        proof = replay.corpus() if name == "Corpus" else typed.Writer().render(replay.packet(name), name)
        replay.run(work, name, proof)
        print("PASS", name, flush=True)
    check_links.check(work)
    graph.build(work)
    graph.check(work)
    common.lean(work)


def bridge(tree, work, report, jobs, paths):
    from representation import check, signature
    compiled(work, "representation", check.MODULES)
    for name, text in (("Signature", signature.generate()), ("Criterion", signature.application())):
        if (tree / "representation" / (name + ".lean")).read_text(encoding="utf-8") != text:
            raise ValueError("regeneration mismatch for " + name)
        print("PASS generated source", name, flush=True)
    check.bridge(work, paths)


def smooth(tree, work, report, jobs, paths):
    from comparison import replay
    from gravity import geometry
    geometry.replay(work, paths, ["Patch"], packed=True, budget=BUDGET)
    replay.apply_checked(work, paths)


def calculus(tree, work, report, jobs, paths):
    from gravity import replay
    replay.replay(work, paths, replay.TARGETS)


def geometry(tree, work, report, jobs, paths):
    from gravity import geometry as books
    # Patch belongs to the smooth comparison stage. Smaller books come first.
    names = [n for n in reversed(books.BOOKS) if n != "Patch" and n not in SECOND]
    books.replay(work, paths, names, packed=True, budget=BUDGET, share=True)


def families(tree, work, report, jobs, paths):
    from comparison import relative_replay
    from gravity import family_replay, flat_replay, geometry as books, overlap_replay
    consumers = {"FlatFamily": flat_replay.apply_checked, "Overlap": overlap_replay.apply_checked,
                 "Families": family_replay.apply_checked}
    books.replay(work, paths, list(consumers), packed=True, budget=BUDGET, share=True,
                 consumers=consumers)
    relative_replay.apply_checked(work, paths)


def compiled(work, track, modules):
    """The declaration stage already compiled this list from the same source."""
    missing = [m for m in modules if not (work / track / (m + ".olean")).is_file()]
    if missing:
        raise ValueError(f"{track} modules absent from the build: {missing}")
    print("PASS", len(modules), track, "modules present in the shared build", flush=True)


def host(name, source, binary):
    def replay(tree, work, report, jobs, paths):
        from hosts import check, common
        getattr(check, name)(work)
        common.compare(work.parent / "metatheory", work)
        print("PASS same TPW/2 bytes as Lean", flush=True)
        done = {p.with_suffix(source) for p in work.rglob("*" + binary)}
        wanted = {work / p.relative_to(tree / "hosts" / name)
                  for p in (tree / "hosts" / name).rglob("*" + source)}
        if not wanted or wanted - done:
            raise ValueError(f"unchecked {name} modules {sorted(p.name for p in wanted - done)}")
        return [(p.relative_to(work).as_posix(), digest(p), {}) for p in sorted(done)]
    return replay


# name: function, required tools, stages that must pass first
STAGES = {
    "python": (None, (), ()),
    "contracts": (contracts, ("lean",), ()),
    "metatheory": (metatheory, ("lean", "leanchecker"), ("contracts",)),
    "bridge": (bridge, ("lean",), ("contracts",)),
    "smooth": (smooth, ("lean",), ("contracts",)),
    "calculus": (calculus, ("lean",), ("contracts",)),
    "geometry": (geometry, ("lean",), ("contracts",)),
    "families": (families, ("lean",), ("contracts",)),
    "agda": (host("agda", ".agda", ".agdai"), ("agda",), ("metatheory",)),
    "rocq": (host("rocq", ".v", ".vo"), ("rocq",), ("metatheory",)),
}
GENERATED = ("metatheory", "bridge", "smooth", "calculus", "geometry", "families")


def child(name, tree, out, jobs):
    """Run one stage inside the export."""
    sys.path.insert(0, str(tree))
    report = out / "report"
    base, work = out / "build", out / "stage" / name
    record = Recorder(report / f"{name}.json")
    paths = []
    if name == "contracts":
        work = base
    work.mkdir(parents=True)
    if name in GENERATED:
        # The shared modules are read through links. New files stay in the stage directory.
        for p in base.iterdir():
            if p.is_dir():
                (work / p.name).symlink_to(p, target_is_directory=True)
        shutil.copyfile(base / "lean-toolchain", work / "lean-toolchain")
        if name != "metatheory":
            from check import dependency_paths
            paths = dependency_paths(tree / ".lake/packages")
        record.install()
    record.write(False)
    rows = STAGES[name][0](tree, work, report, jobs, paths)
    if name in GENERATED:
        table = record.table(work, paths, separately=name == "metatheory")
        (report / f"generated-{name}.tsv").write_text(table, encoding="utf-8")
    elif rows is not None:
        record.modules = rows
    record.write(True)


# Export and record. Nothing below imports project code.

def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", str(repo), *args])


def export(repo, revision, tree):
    """Export a commit to a new directory. Compare every file with its Git blob."""
    commit = git(repo, "rev-parse", "--verify", revision + "^{commit}").decode().strip()
    root = git(repo, "rev-parse", "--verify", commit + "^{tree}").decode().strip()
    tree.mkdir()
    with tarfile.open(fileobj=io.BytesIO(git(repo, "archive", "--format=tar", commit))) as tar:
        tar.extractall(tree, filter="data")
    blobs = {}
    for row in git(repo, "ls-tree", "-r", "-z", commit).decode().split("\0")[:-1]:
        meta, path = row.split("\t", 1)
        mode, kind, oid = meta.split()
        if kind != "blob" or mode not in ("100644", "100755"):
            raise ValueError(f"unsupported entry {path}")
        blobs[path] = oid
    if blobs.keys() != files(tree).keys():
        raise ValueError("export differs from the committed file list")
    for path, oid in blobs.items():
        data = (tree / path).read_bytes()
        if sha1(b"blob %d\0" % len(data) + data).hexdigest() != oid:
            raise ValueError(f"export differs from the committed blob {path}")
    return commit, root


def files(tree):
    """SHA-256 of each file of the export, without the linked dependencies."""
    return {p.relative_to(tree).as_posix(): digest(p) for p in sorted(tree.rglob("*"))
            if p.is_file() and p.relative_to(tree).parts[0] != ".lake"}


def dependencies(tree, packages):
    """Link the packages, requiring the pinned revisions and unmodified tracked sources."""
    (tree / ".lake").mkdir()
    (tree / ".lake/packages").symlink_to(packages.resolve(), target_is_directory=True)
    rows = []
    for p in json.loads((tree / "lake-manifest.json").read_text())["packages"]:
        path = tree / ".lake/packages" / p["name"]
        found = git(path, "rev-parse", "HEAD").decode().strip()
        if found != p["rev"]:
            raise ValueError(f"dependency {p['name']} at {found}, expected {p['rev']}")
        if git(path, "status", "--porcelain", "--untracked-files=no").strip():
            raise ValueError(f"modified dependency {p['name']}")
        rows.append(f"{p['name']} {found}")
    return rows


def deviations(tools, pins):
    """Name every tool that differs from the published toolchain. Hosts may be absent."""
    lean = re.compile(r"version ([^,]+),.*commit ([0-9a-f]+)")
    rows = []
    if tools["python"] != "CPython " + pins["CPython"]:
        rows.append(f"python {tools['python']} (pinned CPython {pins['CPython']})")
    for key, wanted in (("lean", pins["Lean"]), ("agda", pins["Agda"]), ("rocq", pins["Rocq"])):
        found = tools.get(key)
        if found is None:
            continue
        lines = found.splitlines()
        if key == "lean":
            # The pinned string also names the platform of the original run.
            a, b = lean.search(lines[0]), lean.search(wanted)
            same = bool(a and b) and a.groups() == b.groups()
        else:
            same = lines[0] == wanted
        if key == "rocq" and same:
            same, wanted = pins["RocqOCaml"] in lines, pins["RocqOCaml"]
        if not same:
            rows.append(f"{key} {lines[0]} (pinned {wanted})")
    return rows


def overall(results):
    """PASS requires every stage. An absent tool can never be counted as a success."""
    if any(r.startswith("FAIL") for r in results.values()):
        return "FAIL"
    if results and all(r == "PASS" for r in results.values()):
        return "PASS"
    return "INCOMPLETE"


class Runner:
    def __init__(self, out, tree, stages, tools, jobs):
        self.out, self.tree, self.stages, self.tools, self.jobs = out, tree, stages, tools, jobs
        # The longest replay keeps one lane. The shorter Lean stages share the others.
        self.short = threading.Semaphore(max(1, jobs - 1))
        self.long = self.short if jobs == 1 else threading.Semaphore(1)
        self.lock, self.running, self.stopped = threading.Lock(), set(), False
        self.env = {k: os.environ[k] for k in ("PATH", "HOME") if k in os.environ}
        self.env.update(LANG=os.environ.get("LANG", "C.UTF-8"), TMPDIR=str(out / "tmp"),
                        PYTHONDONTWRITEBYTECODE="1")

    def stop(self):
        with self.lock:
            self.stopped = True
            for proc in self.running:
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass

    def command(self, name):
        if name == "python":
            return [sys.executable, "-B", "-m", "unittest", "-v"]
        return [sys.executable, "-I", "-S", "-B", "-X", "utf8", str(self.out / HERE.name),
                "--child", name,
                "--output", str(self.out), "--jobs", str(self.jobs)]

    def execute(self, name):
        cwd = self.tree
        if name == "python":
            # Some tests start interpreters that write bytecode next to the source.
            cwd = self.out / "stage/python"
            shutil.copytree(self.tree, cwd, symlinks=True)
        with (self.out / "report" / f"{name}.log").open("wb") as log:
            with self.lock:
                if self.stopped:
                    return "INTERRUPTED"
                proc = subprocess.Popen(self.command(name), cwd=cwd, env=self.env, stdout=log,
                                        stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT,
                                        start_new_session=True)
                self.running.add(proc)
            code = proc.wait()
            with self.lock:
                self.running.discard(proc)
                if self.stopped and code:
                    return "INTERRUPTED"
        if code:
            return f"FAIL exit {code}"
        return "PASS" if self.evidence(name) else "FAIL missing evidence"

    def evidence(self, name):
        """A zero exit status is accepted only together with the stage's own final record."""
        report = self.out / "report"
        if name == "python":
            count, tests = unittest_rows((report / "python.log").read_text(encoding="utf-8"))
            return count > 0 and count == len(tests)
        data = json.loads((report / f"{name}.json").read_text(encoding="utf-8"))
        if name == "contracts":
            return data["complete"] and (report / "declarations.tsv").is_file()
        return data["complete"] and bool(data["modules"])

    def stage(self, name, done):
        _, tools, needs = STAGES[name]
        absent = [t for t in tools if t not in self.tools]
        if absent:
            return self.say(name, "MISSING " + " ".join(absent), 0)
        for need in needs:
            if need not in done or done[need].result()[0] != "PASS":
                return self.say(name, "NOT RUN requires " + need, 0)
        if "lean" not in tools or name == "contracts":  # contracts runs alone among Lean stages
            return self.timed(name)
        with self.long if name == "geometry" else self.short:
            return self.timed(name)

    def timed(self, name):
        start = time.monotonic()
        print(name + ": started", flush=True)
        return self.say(name, self.execute(name), round(time.monotonic() - start))

    @staticmethod
    def say(name, result, seconds):
        print(f"{name}: {result} ({seconds} s)", flush=True)
        return result, seconds

    def run(self):
        done = {}
        with ThreadPoolExecutor(max_workers=len(self.stages)) as pool:
            for name in self.stages:  # requirements precede their users
                done[name] = pool.submit(self.stage, name, done)
            while not all(f.done() for f in done.values()):
                try:
                    time.sleep(0.5)
                except KeyboardInterrupt:
                    print("INTERRUPTED", flush=True)
                    self.stop()
        return {name: done[name].result() for name in self.stages}


def unittest_rows(text):
    """The number reported by unittest and the individual results."""
    tail = re.search(r"^Ran (\d+) tests? in .*\n\n(OK.*)$", text, re.M)
    if not tail:
        return 0, []
    rows = re.findall(r"^(\w+) \(([\w.]+)\)(?:\n[^\n]*?)? \.\.\. (ok|skipped.*)$", text, re.M)
    return int(tail[1]), [f"{name} {result}" for _, name, result in rows]


def versions(out):
    tools = {"python": f"{platform.python_implementation()} {platform.python_version()}",
             "git": subprocess.check_output(["git", "--version"], text=True).strip()}
    for name in ("lean", "agda", "rocq"):
        if shutil.which(name):
            p = subprocess.run([name, "--version"], cwd=out, text=True, check=True,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            tools[name] = p.stdout.strip()
    if shutil.which("leanchecker"):
        tools["leanchecker"] = "part of the Lean distribution"
    return tools


def collect(out, tree, stages, results):
    """Stage summaries, host modules and the public theorems of the generated Lean modules."""
    report = out / "report"
    summary, modules, theorems = {}, [], []
    for name in stages:
        result, seconds = results[name]
        row = summary[name] = {"result": result, "seconds": seconds}
        log = report / f"{name}.log"
        if not log.is_file():
            continue
        text = log.read_text(encoding="utf-8", errors="replace")
        for word in ("PASS", "REJECT"):
            row[word] = len(re.findall(rf"^{word} ", text, re.M))
        if name == "python":
            row["tests"], _ = unittest_rows(text)
        if result != "PASS":
            for path, label in ((tree, "<source>"), (out, "<output>"), (Path.home(), "~")):
                text = text.replace(str(path), label)
            row["tail"] = text[-1500:].splitlines()
        data = report / f"{name}.json"
        if data.is_file():
            found = json.loads(data.read_text(encoding="utf-8"))["modules"]
            row["modules"] = len(found)
            modules.extend(f"{name} {module} {code}" for module, code, _ in found)
        table = report / ("declarations.tsv" if name == "contracts" else f"generated-{name}.tsv")
        if table.is_file():
            lines = table.read_text(encoding="utf-8").splitlines()[1:]
            row.update(records=len(lines), records_sha256=digest(table))
            if name == "contracts":
                audit = re.search(r"^TOPOSPROOF AUDIT PASS (.*)$", text, re.M)
                match = re.search(r"^PASS (\d+) exported declaration contracts in (\d+)", text, re.M)
                row.update(audit=audit[1], contracts=int(match[1]), modules=int(match[2]))
                continue
            for line in lines:
                module, decl, kind, visibility, code, axioms = line.split("\t")
                if (kind, visibility) == ("thm", "export"):
                    theorems.append(" ".join((name, module, decl, code, axioms)))
            row["public_theorems"] = sum(t.startswith(name + " ") for t in theorems)
    return summary, modules, theorems


def layout(record):
    """JSON with one table row per line."""
    return "{\n" + ",\n".join(
        json.dumps(key) + ": " + (
            "[\n" + ",\n".join("  " + json.dumps(x, ensure_ascii=False) for x in value) + "\n]"
            if isinstance(value, list) and value else
            json.dumps(value, ensure_ascii=False, indent=1))
        for key, value in record.items()) + "\n}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", nargs="?", help="commit whose source is replayed")
    parser.add_argument("--output", type=Path, required=True, help="a new directory")
    parser.add_argument("--repository", type=Path, default=HERE.parents[1])
    parser.add_argument("--packages", type=Path, help="built Lake packages, default REPOSITORY/.lake/packages")
    parser.add_argument("--jobs", type=int, default=2, help="simultaneous Lean stages")
    parser.add_argument("--with-families", action="store_true",
                        help="also replay the solution families of the second programme")
    parser.add_argument("--only", nargs="+", choices=STAGES, help="partial run, never a PASS")
    parser.add_argument("--child", choices=STAGES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    out = args.output.resolve()
    if args.child:
        return child(args.child, out / "source", out, args.jobs)
    if not args.revision or args.jobs < 1:
        parser.error("a revision and a positive number of jobs are required")
    out.mkdir()
    for name in ("tmp", "report", "stage"):
        (out / name).mkdir()
    shutil.copyfile(HERE, out / HERE.name)  # later edits cannot reach a running replay
    code = digest(out / HERE.name)
    tree = out / "source"
    commit, root = export(args.repository, args.revision, tree)
    inputs = files(tree)
    print("REVISION", commit, "TREE", root, len(inputs), "files", flush=True)
    packages = dependencies(tree, args.packages or args.repository / ".lake/packages")
    # Keep the pinned compiler selected in every temporary directory.
    shutil.copyfile(tree / "lean-toolchain", out / "lean-toolchain")
    tools = versions(out)
    pins = json.loads((tree / "release/toolchains.json").read_text())
    differ = deviations(tools, pins)
    for row in differ:
        print("DEVIATION", row, flush=True)
    stages = [s for s in STAGES if s != "families" or args.with_families or s in (args.only or ())]
    runner = Runner(out, tree, stages, tools, args.jobs)
    if args.only:
        run, runner.stages = stages, [s for s in stages if s in args.only]
    signal.signal(signal.SIGTERM, signal.default_int_handler)
    begun = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    results = runner.run()
    if args.only:
        results = {s: results.get(s, ("NOT RUN not selected", 0)) for s in run}
    unchanged = files(tree) == inputs
    status = overall({k: r for k, (r, _) in results.items()}) if unchanged else "FAIL"
    summary, modules, theorems = collect(out, tree, stages, results)
    record = {
        "format": FORMAT, "status": status, "revision": commit, "tree": root,
        "started": begun, "finished": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "platform": f"{platform.system()} {platform.machine()}",
        "runner_sha256": code, "runner_in_revision": inputs.get("release/integrated.py") == code,
        "source_unchanged": unchanged, "tools": tools, "deviations": differ, "packages": packages,
        "stages": summary,
        "generated_theorems": theorems, "checked_modules": modules,
        "python_tests": unittest_rows((out / "report/python.log").read_text(encoding="utf-8"))[1]
        if (out / "report/python.log").is_file() else [],
        "inputs": [f"{value} {path}" for path, value in inputs.items()],
    }
    (out / "report/record.json").write_text(layout(record), encoding="utf-8")
    print("STATUS", status, f"with {len(differ)} version deviations" if differ else "", flush=True)
    return EXIT[status]


if __name__ == "__main__":
    sys.exit(main())
