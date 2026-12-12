import GR.Diagonal
import GR.OpenScalars

/-!
# Minkowski spacetime on all of real four-space

Both time orientation and the vacuum equation belong to the path-space
definition. Even the uncontracted two-route experiment is zero here.
-/
noncomputable section
namespace GR.Synthetic.Minkowski
open GR.Smooth Fan PerfectPairing Cubical GR.Synthetic.Patch

def space : Domain Four := ⟨Set.univ,isOpen_univ⟩

def signs (i : Four) : Functions space := if i = 0 then -1 else 1
def eta := diag signs

theorem inverse : Metric eta eta := by
  apply diag_metric
  intro i
  unfold signs
  split <;> simp

theorem signature : LorentzChart eta := by
  apply diagonal_lorentz
  intro x
  norm_num [signs]

theorem inertial (x : Point space) :
    sample x (gram eta (axis 0) (axis 0)) = -1 := by
  rw [components]
  simp [eta,diag,signs]

theorem chart_value (x : Point space) (v w : Four → ℝ) :
    gram (fun i j => sample x (eta i j)) v w = minkowski v w := by
  norm_num [gram, Fin.sum_univ_four, eta,diag,signs,minkowski]

theorem constant (i j k : Four) : Synthetic.diff i (eta j k) = 0 := by
  unfold eta diag signs
  split_ifs <;> simp [diff_partial.neg,diff_partial.zero,diff_partial.one]

theorem flat_connection : gamma eta eta = 0 := by
  funext a i j
  simp [gamma,christoffel,constant]

theorem flat : curvature diff (gamma eta eta) = 0 := by
  funext a b i j
  simp [flat_connection,curvature,diff_partial.zero]

theorem ricci_zero : Ric eta eta = 0 := by
  funext i j
  simp [Ric,ricci,flat]

def spacetime (κ : Functions space) :
    EinsteinSpacetimes (X:=openSpace space) 0 κ (pair 0) :=
  ⟨⟨metric inverse,vector (axis 0)⟩,lorentz_iff.mpr signature,
    observer_iff.mpr (fun x => (inertial x).trans_lt (by norm_num)),vacuum inverse ricci_zero κ⟩

theorem no_rotation {A : Stage} {x : Pt space A}
    (a b r : TangentAt (openSpace space) x) :
    (data inverse).connection.Measures (data inverse).lifts (pair eta) a b r
      ((coords x).symm 0) := by
  have e := Grid.measures (gamma eta eta) (pair eta) (compatible inverse).2 a b r
  rw [Grid.applyR_chart] at e
  have k : Grid.applyR (gamma eta eta) x (coords x a) (coords x b) (coords x r) = 0 := by
    funext i
    simp [Grid.applyR,Grid.readR,loopR_eq,flat]
  rw [k] at e
  exact e

end GR.Synthetic.Minkowski
