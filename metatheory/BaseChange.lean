import metatheory.Families

/-! Pulling the prescribed fields back first gives a pullback square in
the base category. This is stronger than covariance on global solutions. -/
namespace ToposProof.Family
open Base
universe u v
variable {E : Base.{u,v}} {D F I U : E.Obj}
variable (p : E.Pred (E.prod D F)) (i : E.Hom I D)

def along : E.Pred (E.prod I F) := lift i F ≫ₜ p

theorem along_iff (j : E.Hom U I) (f : E.Hom U F) :
    Valid (along p i) j f ↔ Valid p (j ≫ₜ i) f := by
  rw [Valid, along, ← assoc, pair_lift]
  rfl

def IsPullback (k : E.Hom (object (along p i)) (object p)) :=
  k ≫ₜ data p = data (along p i) ≫ₜ i ∧
  ∀ {T} (j : E.Hom T I) (z : E.Hom T (object p)), j ≫ₜ i = z ≫ₜ data p →
    ∃ w : E.Hom T (object (along p i)), w ≫ₜ data (along p i) = j ∧ w ≫ₜ k = z ∧
      ∀ t : E.Hom T (object (along p i)), t ≫ₜ data (along p i) = j → t ≫ₜ k = z → t = w

theorem pullback :
    ∃ k : E.Hom (object (along p i)) (object p),
      k ≫ₜ fields p = fields (along p i) ∧ IsPullback p i k := by
  obtain ⟨k,hk,hf⟩ := (valid_iff p _ _).mp
    ((along_iff p i _ _).mp (generic (along p i)))
  refine ⟨k,hf,hk,?_⟩
  intro T j z h
  have v : Valid (along p i) j (z ≫ₜ fields p) := by
    rw [along_iff, h, valid_iff]
    exact ⟨z,rfl,rfl⟩
  obtain ⟨w,a,b,uniq⟩ := (universal _ _ _).mp v
  refine ⟨w,a,ext p ?_ ?_,fun t d e => uniq t d ?_⟩
  · rw [assoc, hk, ← assoc, a, h]
  · rw [assoc,hf,b]
  · rw [← hf, ← assoc, e]

#print axioms along_iff
#print axioms pullback
end ToposProof.Family
