"""Discharge both prerequisites of the smooth relative solution theorem."""
import os
from pathlib import Path
import subprocess

from metatheory.replay import run

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ("equivalence", "natural", "unique", "glue", "vacuum_on_product")


def application():
    return """import FlatApplied
import FamiliesApplied
import comparison.RelativeSolutions

namespace ToposProof.Gravity.Relative.Applied
open Base Model Four Coordinates Koszul
noncomputable section

theorem checked : Checked := by
  have h := FamiliesReplay.determined_auxiliary I
  rw [ChartProblem.Applied.same] at h
  exact ⟨Dilation.Applied.chart_law, h⟩

variable {X Y : Sheaf} (d : Given X) (s : Hom Y X)

def equivalence : Arrows d ≃ Solutions (dataOn d) := Relative.equivalence checked d

theorem natural (z : Arrows d) :
    (equivalence (E.comp s d) (Family.change _ s z)).val =
      along s (equivalence d z).val :=
  natural_equivalence checked d s z

theorem unique (m : Fields X) (ok : Solves (dataOn d) m) :
    ∃ a : Extra X, Realizes (dataOn d) m a ∧
      ∀ {W : Sheaf} (k : Hom W X) (b : Extra W),
        Realizes (along k (dataOn d)) (along k m) b → b = along k a :=
  (unique_fields checked d m).mp ((solves_iff checked d m).mp ok)

theorem glue (e : E.Epi s) (f : Fields Y)
    (agree : ∀ {W : Sheaf} (a b : Hom W Y), E.comp a s = E.comp b s → along a f = along b f)
    (ok : Solves (along s (dataOn d)) f) :
    ∃ k : Fields X, Solves (dataOn d) k ∧ along s k = f ∧
      ∀ g : Fields X, along s g = f → g = k :=
  matching checked d s e f agree ok

theorem vacuum_on_product (t : Hom X delta) :
    Solves (dataOn (Dilation.vacuum X)) (fieldsOn (Dilation.config t)) := by
  obtain ⟨z,⟨a,b⟩,_⟩ := Dilation.Applied.family t
  have h := read_solves checked (Dilation.vacuum X) ⟨z,a⟩
  change Solves _ (fieldsOn (E.comp z Dilation.fieldsOf)) at h
  rw [b] at h
  exact h

""" + "\n".join(f"#print axioms {n}" for n in RESULTS) + """
end
end ToposProof.Gravity.Relative.Applied
"""


MUTATIONS = (
    ("SpacetimeShift", "F.comp (step p u h) := by", "F.comp p := by", "displaced_step"),
    ("RelativeEquation", "oneHalf T * z.app", "1 * z.app", "equation_iff"),
    ("RelativeSolutions", "Order.Strict (apply₂ (pairing a) (velocity m) (velocity m))",
     "Order.Strict (apply₂ (pairing a) (axis (World X) 0) (axis (World X) 0))", "realizes_iff"),
)


def reject(tmp, paths, name, old, new, theorem):
    """The edited statement is well typed. Require a failure inside its original proof."""
    src = (ROOT / "comparison" / (name + ".lean")).read_text()
    if src.count(old) != 1:
        raise ValueError("mutation target moved in " + name)
    src = src.replace(old, new)
    pos = src.index("theorem " + theorem)
    end = src.index("\n\n", pos)
    lo, hi = src.count("\n", 0, pos) + 1, src.count("\n", 0, end) + 1
    file = tmp / ("Changed" + name + ".lean")
    file.write_text(src)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *paths])))
    cmd = ["lean", "-j2", "-s65536", "-DwarningAsError=true", file.name]
    check = subprocess.run(cmd, cwd=tmp, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    errors = [line for line in check.stdout.splitlines() if ": error:" in line]
    expected = (": error: Type mismatch", ": error: unsolved goals",
                ": error: Tactic `rfl` failed", ": error: Application type mismatch")
    if (check.returncode != 1 or not errors or not errors[0].startswith(file.name + ":")
            or not lo <= int(errors[0].split(":")[1]) <= hi
            or not any(k in errors[0] for k in expected)):
        raise ValueError(f"unexpected result of changing {theorem}\n{check.stdout[:1000]}")
    print("REJECT", theorem, errors[0], flush=True)


def apply_checked(tmp, paths):
    audit = run(tmp, "RelativeApplied", application(), paths)
    for name in RESULTS:
        if "ToposProof.Gravity.Relative.Applied." + name not in audit:
            raise ValueError("missing result " + name)
        print("PASS", name, flush=True)
    for mutation in MUTATIONS:
        reject(tmp, paths, *mutation)
