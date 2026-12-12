import GR.LinearEvolution

/-!
# Reversible linear transport

Evaluation at any time identifies the solution space of a smooth
linear system with its fibre. Transport respects addition, scalar
multiplication, composition of intervals and reversal.
-/
noncomputable section
namespace GR.Evolution
open Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {J : Set ℝ} {A : ℝ → E →L[ℝ] E}
  (o : IsOpen J) (s : ContDiffOn ℝ ∞ A J) (c : IsPreconnected J) {a b d : ℝ}
  (ha : a ∈ J) (hb : b ∈ J) (hd : d ∈ J)

def evolve (x : E) := (linear_global o s c ha x).choose

theorem evolve_start (x : E) : evolve o s c ha x a = x :=
  (linear_global o s c ha x).choose_spec.1

theorem evolve_law (x : E) (t : ℝ) (ht : t ∈ J) :
    HasDerivAt (evolve o s c ha x) (A t (evolve o s c ha x t)) t :=
  (linear_global o s c ha x).choose_spec.2.1 t ht

theorem evolve_smooth (x : E) : ContDiffOn ℝ ∞ (evolve o s c ha x) J :=
  (linear_global o s c ha x).choose_spec.2.2

include hb in
theorem evolve_value {u : ℝ → E} (x : E) (e : u a = x)
    (h : ∀ t ∈ J, HasDerivAt u (A t (u t)) t) : evolve o s c ha x b = u b :=
  linear_unique o s c ha ((evolve_start o s c ha x).trans e.symm) (evolve_law o s c ha x) h hb

include hd in
theorem evolve_trans (x : E) :
    evolve o s c hb (evolve o s c ha x b) d = evolve o s c ha x d :=
  evolve_value o s c hb hd _ rfl (evolve_law o s c ha x)

def transition : E ≃ₗ[ℝ] E where
  toFun x := evolve o s c ha x b
  invFun y := evolve o s c hb y a
  left_inv x := (evolve_trans o s c ha hb ha x).trans (evolve_start o s c ha x)
  right_inv y := (evolve_trans o s c hb ha hb y).trans (evolve_start o s c hb y)
  map_add' x y := by
    refine evolve_value o s c ha hb (u:=evolve o s c ha x + evolve o s c ha y) _ ?_ ?_
    · simp only [Pi.add_apply,evolve_start]
    intro t ht
    rw [Pi.add_apply,map_add]
    exact (evolve_law o s c ha x t ht).add (evolve_law o s c ha y t ht)
  map_smul' r x := by
    change _ = r • evolve o s c ha x b
    refine evolve_value o s c ha hb (u:=r • evolve o s c ha x) _ ?_ ?_
    · simp only [Pi.smul_apply,evolve_start]
    intro t ht
    rw [Pi.smul_apply,map_smul]
    exact (evolve_law o s c ha x t ht).const_smul r

theorem transition_refl : transition o s c ha ha = LinearEquiv.refl ℝ E :=
  LinearEquiv.ext (evolve_start o s c ha)

theorem transition_trans :
    (transition o s c ha hb).trans (transition o s c hb hd) = transition o s c ha hd :=
  LinearEquiv.ext (evolve_trans o s c ha hb hd)

theorem transition_symm : (transition o s c ha hb).symm = transition o s c hb ha := rfl

end GR.Evolution
