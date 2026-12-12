import GR.Profile
import Mathlib.Algebra.Polynomial.Laurent

/-! The unit locus is schematically dense, also over nonreduced bases. -/
namespace GR.Wave
open SDG Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

/-- A pointed isometry scalar natural under all changes of coefficients
cannot distinguish any polynomial profile from the zero profile. -/
theorem ProfileScalar.at_flat (F : ProfileScalar R) (i : R →+* S)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) : F.value i P x = F.value i 0 x := by
  let C' : S →+* S[X] := Polynomial.C
  let π := evalRingHom (0 : S)
  let Q := baseChange (Fin 3) C' P
  let y := C' ∘ x
  let j := C'.comp i
  have unitX : IsUnit (toLaurent (X : S[X])) := by
    rw [toLaurent_X]
    exact LaurentPolynomial.isUnit_T 1
  obtain ⟨u, hu⟩ := unitX
  have h : F.value j (deform Q y X) y = F.value j Q y := by
    apply toLaurent_injective
    rw [F.natural, F.natural, deform_base, ← hu]
    exact F.boost_invariant _ _ _ u
  have spec := congrArg π h
  have pc : π.comp C' = RingHom.id S := by
    ext a
    simp [π,C']
  have pj : π.comp j = i := by
    change (π.comp C').comp i = i
    rw [pc]
    rfl
  have py : π ∘ y = x := by
    change (π.comp C') ∘ x = x
    rw [pc]
    rfl
  have pq : baseChange (Fin 3) π Q = P := by
    change baseChange (Fin 3) (π.comp C') P = P
    rw [pc, baseChange_id]
  rw [F.natural, F.natural, deform_base, pj, py, pq,
    show π X = 0 by simp [π], deform_zero] at spec
  exact spec.symm

theorem ProfileScalar.constant (F : ProfileScalar R) (i : R →+* S)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) :
    F.value i P x = i (F.value (RingHom.id R) 0 0) := by
  have rev : ∀ j, substMap (shift (-x)) (shift x j) = coord S j := by
    simpa only [neg_neg] using shift_inverse (-x)
  have iso : pull (substMap (shift x)) (jacobian (shift x)) (g (liftH 0)) = g (liftH 0) := by
    simpa [liftH, family] using shift_flat x
  have trans := F.isometry i 0 0 0 _ _ (shift_inverse x) rev iso
  have p : (fun j => evalAt 0 (shift x j)) = x := by
    funext j
    change (0 : S) + x j = x j
    exact zero_add _
  rw [p] at trans
  rw [F.at_flat, ← trans, F.natural, map_zero]
  have eq : i ∘ (0 : Fin 4 → R) = 0 := funext fun _ => map_zero i
  rw [eq]
  rfl

def ProfileScalar.ofBase (r : R) : ProfileScalar R where
  value i _ _ := i r
  natural _ _ _ _ := rfl
  isometry _ _ _ _ _ _ _ _ _ := rfl

theorem ProfileScalar.unique_base (F : ProfileScalar R) :
    ∃! r : R, ∀ (T : Type) [CommRing T] (i : R →+* T) (P : Obs T (Fin 3)) (x : Fin 4 → T),
      F.value i P x = i r := by
  refine ⟨F.value (RingHom.id R) 0 0, fun _ _ i P x => F.constant i P x, ?_⟩
  intro r hr
  exact (hr R (RingHom.id R) 0 0).symm

end GR.Wave
