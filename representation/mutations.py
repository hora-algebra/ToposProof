"""Compile altered statements against the checked modules. Each must fail in its own proof."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ISO = "Holds (eval isomorphic (isoEnv A B)) ↔ "
PENCIL = "(isoEnv (pencil a).object (pencil b).object)) ↔ "

# File, original text, replacement, theorem whose proof must break.
CASES = (
    ("FiniteCheck", "theorem indecomposable_eq : indecomposable =",
     "theorem indecomposable_eq : primitive =", "indecomposable_eq"),
    ("IsoFormula", ISO + "A.LocallyIso B := by", ISO + "Nonempty (A ≅ B) := by", "iso_formula"),
    ("PrimitiveFormula", "Holds (eval indecomposable A.symbols.ops) ↔ n = 1 := by",
     "Holds (eval indecomposable A.symbols.ops) ↔ n ≤ 1 := by", "free_indecomposable"),
    ("LocalFreeCollapse", "(rigidCodes K C).AtMost 2 := by", "(rigidCodes K C).AtMost 1 := by",
     "rigidCodes_atMost"),
    ("ArrowNotFree", "((L K).object.at_ target) ↔ n = 0) ∧", "((L K).object.at_ source) ↔ n = 0) ∧",
     "left_not_free"),
    ("SignLocal", "    (2 : K) = 0 := by", "    (1 : K) = 0 := by", "sign_global"),
    ("PencilLocal", PENCIL + "(a = 0 ↔ b = 0) :=", PENCIL + "a = b :=", "pencil_formula"),
    ("CandidateSummary", "∃ b ∈ o, b ≠ c) ∧", "∃ b ∈ o, b = c) ∧", "candidate_cycle"),
    ("CandidateSummary", "(Vertex Bool)) ∧ ¬ Finite (Classes K (Vertex Bool))",
     "(Vertex Bool)) ∧ Finite (Classes K (Vertex Bool))", "candidate_parallel"),
    ("LocalGlobal", "(o : List Bool) : LocalToGlobal K (Line o)",
     "(o : List Bool) : LocalToGlobal K (Cycle true o)", "line_localToGlobal"),
    ("TreeLimit", "LocalToGlobal K (Star o) ∧ ¬ Finite", "LocalToGlobal K (Star o) ∧ Finite",
     "star_limit"),
    ("FiniteRigid", "(hV : VertexFinite V) (ind : Indecomposable V) : Rigid V",
     "(hV : VertexFinite V) (ind : ¬ IsZero V) : Rigid V", "finite_implies_rigid"),
    ("TitsFinite", "Tits.tits (edges Q) (Tits.cast (dimVec V)) ≤ 0",
     "Tits.tits (edges Q) (Tits.cast (dimVec V)) < 0", "brick_nonpos"),
    ("SplittingCriterion", "Internal.Exact ι p → Internal.SplitsLocally p) ∧",
     "Internal.Exact ι p → Internal.SplitsGlobally p) ∧", "star_splits_locally"),
    ("Dynkin", "(∃ n, 1 ≤ n ∧ Nonempty (GraphIso (A n) Q))", "(∃ n, 2 ≤ n ∧ Nonempty (GraphIso (A n) Q))",
     "dynkin_of_positive"),
    ("LocalLanguage", "Holds (eval p (fieldEnv K (pathSite (Line [true, false])))) ↔",
     "Holds (eval p (fieldEnv K (pathSite (Line [false, true])))) ↔", "same_formulas"),
)


def attempt(tmp, paths, case):
    module, old, new, theorem = case
    source = (ROOT / "representation" / (module + ".lean")).read_text()
    if source.count(old) != 1:
        raise ValueError(f"mutation target moved in {module}")
    source = source.replace(old, new)
    start = re.search(r"^(?:private )?theorem " + re.escape(theorem) + r"(?![\w.])", source, re.M)
    if start is None:
        raise ValueError("missing theorem " + theorem)
    end = re.search(r"\n\n(?=\S)", source[start.start():])
    stop = start.start() + end.start() if end else len(source)
    lo = source.count("\n", 0, start.start()) + 1
    hi = source.count("\n", 0, stop) + 1
    file = tmp / f"Changed{module}{theorem.replace('.', '')}.lean"
    file.write_text(source)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(str(p) for p in (tmp, *paths))}
    run = subprocess.run(["lean", "-j2", "-s65536", "-DwarningAsError=true", file.name], cwd=tmp,
                         env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    errors = re.findall(r"^\S+:(\d+):\d+: error(?:\([^)]*\))?: (.*)$", run.stdout, re.M)
    if run.returncode != 1 or not errors or not lo <= int(errors[0][0]) <= hi:
        raise ValueError(f"unexpected result of changing {module}.{theorem}\n{run.stdout[:1500]}")
    return f"REJECT {module}.{theorem} {errors[0][1][:80]}"


def check(tmp, paths, jobs=2):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for line in pool.map(lambda case: attempt(tmp, paths, case), CASES):
            print(line, flush=True)
    print("PASS", len(CASES), "altered statements rejected", flush=True)
