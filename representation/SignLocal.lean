import representation.IsoFormula
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Basic.Complex.Basic

/-! Two group representations are internally isomorphic exactly when their
underlying vector spaces are. The slice over the only object of the site is
the regular cover of the group, and the action becomes trivial there. The
trivial and the sign representation of the group with two elements separate
the internal formula from global isomorphism. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model FiniteSyntax
noncomputable section

section Group
variable {K G V W : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (ρ : Representation K G V) (σ : Representation K G W)

/-- A linear map read through the two actions at an element of the regular cover. -/
def transport (f : V →ₗ[K] W) :
    (groupObject ρ).over (i := ()) ⟶ (groupObject σ).over (i := ()) where
  app z := (σ z.2).comp (f.comp (ρ (z.2⁻¹ : G)))
  natural {z w} u x := by
    obtain ⟨⟨⟩, g⟩ := z
    obtain ⟨⟨⟩, h⟩ := w
    obtain ⟨u, e⟩ := u
    change G at g h u
    change V at x
    change u * h = g at e
    change σ g (f (ρ g⁻¹ (ρ u x))) = σ u (σ h (f (ρ h⁻¹ x)))
    have hρ : ρ g⁻¹ (ρ u x) = ρ h⁻¹ x := by
      rw [← mul_apply_eq_comp, ← map_mul, ← e, mul_inv_rev, inv_mul_cancel_right]
    rw [hρ, ← e, map_mul, mul_apply_eq_comp]

/-- Over the regular cover only the underlying vector space remains. -/
def coverIso (e : V ≃ₗ[K] W) :
    (groupObject ρ).over (i := ()) ≅ (groupObject σ).over (i := ()) where
  hom := transport ρ σ e
  inv := transport σ ρ e.symm
  hom_inv_id := Linear.Hom.ext fun z x => by
    obtain ⟨⟨⟩, g⟩ := z
    change G at g
    change V at x
    change ρ g (e.symm (σ g⁻¹ (σ g (e (ρ g⁻¹ x))))) = x
    simp
  inv_hom_id := Linear.Hom.ext fun z x => by
    obtain ⟨⟨⟩, g⟩ := z
    change G at g
    change W at x
    change σ g (e (ρ g⁻¹ (ρ g (e.symm (σ g⁻¹ x))))) = x
    simp

theorem group_iso_formula :
    Holds (eval isomorphic (isoEnv (groupObject ρ) (groupObject σ))) ↔ Nonempty (V ≃ₗ[K] W) := by
  rw [iso_formula]
  constructor
  · intro h
    exact (h ()).map fun d => Linear.isoAt d (⟨(), (1 : G)⟩ : (slice (groupSite G) ()).Obj)
  · rintro ⟨e⟩ ⟨⟩
    exact ⟨coverIso ρ σ e⟩

end Group

/-! ## The sign representation -/

/-- The group with two elements, as the units of the integers. -/
abbrev C₂ := ℤˣ

theorem two_elements : Fintype.card C₂ = 2 := rfl

variable (K : Type) [Field K]

def trivialLine : Representation K C₂ K := 1

/-- The generator acts by multiplication by minus one. -/
def signLine : Representation K C₂ K where
  toFun g := ((g : ℤ) : K) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

theorem sign_generator (x : K) : signLine K (-1) x = -x := by simp [signLine]

/-- A global isomorphism exists exactly in characteristic two. -/
theorem sign_global : Nonempty (groupObject (trivialLine K) ≅ groupObject (signLine K)) ↔
    (2 : K) = 0 := by
  constructor
  · rintro ⟨d⟩
    let f : K ≃ₗ[K] K := Linear.isoAt d ()
    have n : f 1 = signLine K (-1) (f 1) :=
      d.hom.natural (i := ()) (j := ()) (-1 : C₂) (1 : K)
    rw [sign_generator] at n
    have nz : f 1 ≠ 0 := f.map_ne_zero_iff.mpr one_ne_zero
    have two : (2 : K) * f 1 = 0 := by rw [two_mul]; nth_rw 1 [n]; exact neg_add_cancel _
    exact (mul_eq_zero.mp two).resolve_right nz
  · intro two
    have same (g : C₂) (x : K) : signLine K g x = x := by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [map_one]; rfl
      · rw [sign_generator, neg_eq_iff_add_eq_zero, ← two_mul, two, zero_mul]
    exact ⟨{
      hom := ⟨fun _ => LinearMap.id, fun g x => (same g x).symm⟩
      inv := ⟨fun _ => LinearMap.id, fun g x => same g x⟩
      hom_inv_id := Linear.Hom.ext fun _ _ => rfl
      inv_hom_id := Linear.Hom.ext fun _ _ => rfl }⟩

/-- The two lines are internally isomorphic over every field. -/
theorem sign_internal :
    Holds (eval isomorphic (isoEnv (groupObject (trivialLine K)) (groupObject (signLine K)))) :=
  (group_iso_formula _ _).mpr ⟨.refl K K⟩

/-- Over the complex numbers the formula is valid, there is no global isomorphism, and the
matrix of the formula has no global witness. -/
theorem sign_internal_not_global :
    Holds (eval isomorphic (isoEnv (groupObject (trivialLine ℂ)) (groupObject (signLine ℂ)))) ∧
    ¬ Nonempty (groupObject (trivialLine ℂ) ≅ groupObject (signLine ℂ)) ∧
    ¬ ∃ f h, Holds (eval inversePair
      (pairEnv (A := groupObject (trivialLine ℂ)) (B := groupObject (signLine ℂ)) f h)) := by
  have none : ¬ Nonempty (groupObject (trivialLine ℂ) ≅ groupObject (signLine ℂ)) :=
    fun h => two_ne_zero ((sign_global ℂ).mp h)
  exact ⟨sign_internal ℂ, none, fun h => none ((global_witness _ _).mp h)⟩

#print axioms group_iso_formula
#print axioms sign_global
#print axioms sign_internal_not_global
end
end ToposProof.Representations
