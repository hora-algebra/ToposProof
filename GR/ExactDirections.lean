import GR.MaxwellGauge
import GR.MaxwellPotential

/-!
# Every coefficient variation is the exterior derivative of a path form

The covectors used as test functions in the Maxwell variation are
exactly the smooth one-forms on the chart. Their coefficient curl is
the exterior derivative already defined on infinitesimal paths.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth
variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

def oneForm (B : I → Functions U) : Form (openSpace U) 1 :=
  ⟨Tensor.assemble (fun r => B (r 0)),by intro A z i j _ ne; exact (ne (Subsingleton.elim i j)).elim⟩

def coefficients (a : Form (openSpace U) 1) (i : I) : Functions U :=
  Tensor.read a.val (fun _ => i)

theorem oneForm_read (B : I → Functions U) : coefficients (oneForm B) = B := by
  funext i
  exact congrFun (Tensor.read_assemble (fun r : Fin 1 → I => B (r 0))) (fun _ => i)

theorem read_oneForm (a : Form (openSpace U) 1) : oneForm (coefficients a) = a := by
  apply Subtype.ext
  have e : (fun r : Fin 1 → I => coefficients a (r 0)) = Tensor.read a.val := by
    funext r
    exact congrArg (Tensor.read a.val) (funext fun j => congrArg r (Subsingleton.elim 0 j))
  exact (congrArg Tensor.assemble e).trans (Tensor.assemble_read _)

def oneFormEquiv (U : Domain I) : (I → Functions U) ≃ Form (openSpace U) 1 :=
  ⟨oneForm,coefficients,oneForm_read,read_oneForm⟩

theorem curl_exterior (B : I → Functions U) :
    entries (exterior (oneForm B)) = Variation.curl Synthetic.diff B := by
  funext i j
  rw [entries,read_exterior,Fin.sum_univ_two]
  simp only [oneForm,Tensor.read_assemble]
  change (-1 : Functions U)^0 * Synthetic.diff i (B j) +
    (-1)^1 * Synthetic.diff j (B i) = Synthetic.diff i (B j) - Synthetic.diff j (B i)
  ring

theorem derivative_entries (a : Form (openSpace U) 1) :
    entries (exterior a) = Variation.curl Synthetic.diff (coefficients a) := by
  rw [← curl_exterior,read_oneForm]

end GR.Synthetic.Form
