import GR.VolumeFlux

/-!
# Chart integrals with a geometric boundary term

Integrate natural scalars relative to the coordinate volume. The
divergence theorem here is a direct corollary of Stokes on forms.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth Set MeasureTheory
variable {n : ℕ} {U : Domain (Fin n)}

structure Window (U : Domain (Fin n)) where
  lo : Coord n
  hi : Coord n
  ordered : lo ≤ hi
  inside : Icc lo hi ⊆ U.carrier

namespace Window
variable (w : Window U)

def box : Box n := ⟨U,w.lo,w.hi,w.ordered,w.inside⟩

theorem integrable (f : Functions U) : IntegrableOn (readout f) (Icc w.lo w.hi) :=
  ((readout_smooth f).continuousOn.mono w.inside).integrableOn_Icc

def integrate : Functions U →+ ℝ where
  toFun f := ∫ x in Icc w.lo w.hi, readout f x
  map_zero' := by
    suffices e : EqOn (readout (0 : Functions U)) (fun _ => 0) (Icc w.lo w.hi) by
      rw [setIntegral_congr_fun measurableSet_Icc e,integral_zero]
    intro x hx
    exact (readout_at _ ⟨x,w.inside hx⟩).trans (map_zero _)
  map_add' f g := by
    rw [← integral_add (w.integrable f) (w.integrable g)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact (readout_at _ ⟨x,w.inside hx⟩).trans ((map_add _ f g).trans
      (congrArg₂ (· + ·) (readout_at f ⟨x,w.inside hx⟩).symm
        (readout_at g ⟨x,w.inside hx⟩).symm))

theorem integral_form (f : Functions U) :
    w.integrate f = w.box.integral (volumeForm f) := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  exact (readout_at _ ⟨x,w.inside hx⟩).trans (volume_value f ⟨x,w.inside hx⟩).symm

theorem integrate_one : w.integrate 1 = ∏ i, (w.hi i - w.lo i) := by
  have e : EqOn (readout (1 : Functions U)) (fun _ => 1) (Icc w.lo w.hi) :=
    fun x hx => (readout_at _ ⟨x,w.inside hx⟩).trans (map_one _)
  change (∫ x in Icc w.lo w.hi, readout (1 : Functions U) x) = _
  rw [setIntegral_congr_fun measurableSet_Icc e,setIntegral_const,Measure.real,
    Real.volume_Icc_pi_toReal w.ordered,smul_eq_mul,mul_one]

variable {V : Domain (Fin (n+1))} (v : Window V)

def surface (P : Fin (n+1) → Functions V) : ℝ :=
  ∑ i, Box.sign i * ((v.box.face i true).integral (v.box.onFace (current P) i true) -
    (v.box.face i false).integral (v.box.onFace (current P) i false))

theorem integrate_divergence (P : Fin (n+1) → Functions V) :
    v.integrate (divergence P) = v.surface P := by
  exact (v.integral_form _).trans ((congrArg v.box.integral
    (current_divergence P).symm).trans (v.box.stokes _))

def OnBoundary (x : Point V) : Prop :=
  x.val ∈ Icc v.lo v.hi ∧ ∃ i, x.val i = v.lo i ∨ x.val i = v.hi i

theorem no_flux (P : Fin (n+1) → Functions V)
    (h : ∀ x : Point V, v.OnBoundary x → ∀ i, sample x (P i) = 0) :
    v.surface P = 0 := by
  have vanishes (i : Fin (n+1)) (u : Bool) :
      (v.box.face i u).integral (v.box.onFace (current P) i u) = 0 := by
    rw [Box.integral]
    suffices e : EqOn ((v.box.face i u).density (v.box.onFace (current P) i u))
        (fun _ => 0) (Icc (v.box.face i u).lo (v.box.face i u).hi) by
      rw [setIntegral_congr_fun measurableSet_Icc e,integral_zero]
    intro x hx
    have m := insert_inside i (v.box.endpoint_mem i u) hx
    let y : Point V := ⟨_,v.inside m⟩
    have l : v.OnBoundary y := by
      refine ⟨m,i,?_⟩
      cases u <;> simp [y,insert,Box.endpoint,box]
    rw [Box.face_density _ _ _ _ _ hx]
    exact (current_at P i y).trans (by rw [h y l,mul_zero])
  simp [surface,vanishes]

end Window
end GR.Synthetic.Cubical
