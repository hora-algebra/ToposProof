import GR.TimeDependent

/-!
# Linear evolution on arbitrary open intervals

A local fundamental operator is invertible on a smaller interval.
Thus every initial value at every time in that smaller interval
extends across it. The continuation theorem then gives existence on
the full interval, without an assumed uniform bound on the coefficients.
-/
noncomputable section
namespace GR.Evolution
open Set Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : Set ℝ} {A : ℝ → E →L[ℝ] E} {u v : ℝ → E}

def linear (A : ℝ → E →L[ℝ] E) (t : ℝ) (x : E) := A t x
def operator (A : ℝ → E →L[ℝ] E) (t : ℝ) (B : E →L[ℝ] E) := (A t).comp B

theorem linear_smooth (s : ContDiffOn ℝ ∞ A J) :
    ContDiffOn ℝ ∞ (Function.uncurry (linear A)) (cylinder J) :=
  (s.comp contDiffOn_fst (fun _ h => h)).clm_apply contDiffOn_snd

theorem operator_smooth (s : ContDiffOn ℝ ∞ A J) :
    ContDiffOn ℝ ∞ (Function.uncurry (operator A)) (cylinder J) :=
  (s.comp contDiffOn_fst (fun _ h => h)).clm_comp contDiffOn_snd

variable (o : IsOpen J) (s : ContDiffOn ℝ ∞ A J)

theorem regular [CompleteSpace E] : (evolution o (linear_smooth s)).Regular := by
  intro t ht
  obtain ⟨I,m,B,e,h⟩ := evolution_local o (operator_smooth s) ht (1 : E →L[ℝ] E)
  have r : ∀ᶠ b in 𝓝 t, IsUnit (B b) := by
    have u : IsUnit (B t) := e.symm ▸ isUnit_one
    exact (HasDerivAt.continuousAt (h t m)) (Units.isOpen.mem_nhds u)
  obtain ⟨l,d,k,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((eventually_mem_set.mpr
    (I.opened.mem_nhds m)).and r)
  let V : Interval J := ⟨Ioo l d,isOpen_Ioo,isPreconnected_Ioo,fun _ a => I.sub (sub a).1⟩
  refine ⟨V,k,?_⟩
  intro b hb y
  have ub := (sub hb).2
  obtain ⟨C,hC⟩ := ub.exists_right_inv
  let v := fun t => B t (C y)
  have hv (z : ℝ) (hz : z ∈ V.carrier) : Evolves (linear A) v z := by
    have dz : HasDerivAt B ((A z).comp (B z)) z := h z (sub hz).1
    have e' := dz.clm_apply (hasDerivAt_const z (C y))
    rw [map_zero,add_zero] at e'
    exact e'
  refine ⟨⟨v,hv⟩,?_⟩
  exact (mul_apply_eq_comp (B b) C y).symm.trans
    ((congrArg (fun f : E →L[ℝ] E => f y) hC).trans (one_apply_eq_self _))

include o s in
theorem linear_global [CompleteSpace E] (c : IsPreconnected J) {a : ℝ} (ha : a ∈ J) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ (∀ t ∈ J, HasDerivAt u (A t (u t)) t) ∧ ContDiffOn ℝ ∞ u J := by
  obtain ⟨u,h,k⟩ := Law.global_exists (regular o s) c ha x
  exact ⟨u,h,k,evolution_smooth o (linear_smooth s) k⟩

include o s in
theorem linear_unique (c : IsPreconnected J) {a : ℝ} (ha : a ∈ J) (e : u a = v a)
    (h : ∀ t ∈ J, HasDerivAt u (A t (u t)) t) (k : ∀ t ∈ J, HasDerivAt v (A t (v t)) t) :
    EqOn u v J :=
  fun t ht => (evolution o (linear_smooth s)).unique ⟨J,o,c,Subset.rfl⟩
    (v:=u) (w:=v) h k ha e t ht

end GR.Evolution
