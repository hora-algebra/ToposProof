import gravity.Forcing

/-! The impredicative encodings of bottom, join and existential
quantification yield precisely the local clauses on the smooth site. -/
namespace ToposProof.Gravity
open GR.Synthetic GR.Synthetic.Formal Base
noncomputable section
variable {X Y : Sheaf} {A : Stage}

theorem identify (p : E.Pred X) (q : Predicate X.space) (hq : Local q)
    (h : ∀ r : E.Pred X, Holds (imply p r) ↔ q.entails (meaning r)) :
    meaning p = q := by
  have incl : (meaning p).entails q := by
    have f := (entails_iff p (encode (X := X) q hq)).trans (h _)
    rw [meaning_encode] at f
    intro B x a
    exact f.mpr (fun _ b => b) x a
  have rev : q.entails (meaning p) := fun x a => (h p).mp ((entails_iff p p).mp (fun _ b => b)) x a
  exact Predicate.ext fun _ x => ⟨incl x, rev x⟩

theorem meaning_bottom (X : Sheaf) :
    meaning (E.bottom X) = Formal.bottom X.space := by
  apply identify _ _ (closure_local _)
  intro r
  constructor
  · exact fun _ => (Local.universal (closed r)).mpr (fun _ h => False.elim h)
  · intro _
    apply (hold_imply _ _).mpr
    intro U s h
    rw [bottom_pull] at h
    exact bottom_elim h _

theorem meaning_join (p q : E.Pred X) :
    meaning (Base.join p q) = disj (meaning p) (meaning q) := by
  apply identify _ (disj (meaning p) (meaning q)) (closure_local _)
  intro r
  rw [disjunction (closed r), entails_iff, entails_iff, hold_imply, hold_imply, hold_imply]
  constructor
  · intro h
    constructor
    · intro U s hp
      apply h s
      rw [join_pull]
      exact join_left hp _
    · intro U s hq
      apply h s
      rw [join_pull]
      exact join_right _ hq
  · rintro ⟨h, k⟩ U s a
    rw [join_pull] at a
    apply join_elim a
    · rw [← imply_pull]
      exact pull ((hold_imply p r).mpr h) s
    · rw [← imply_pull]
      exact pull ((hold_imply q r).mpr k) s

theorem meaning_exists (p : E.Pred (pairSheaf X Y)) :
    meaning (existsP (X := X) (A := Y) p) =
    existsAlong (E.fst X Y) (meaning p) := by
  apply identify _ (existsAlong (E.fst X Y) (meaning p)) (closure_local _)
  intro r
  rw [exists_adj, Formal.existential _ _ (closed r), ← entails_iff]
  rfl

def localWitness (p : E.Pred (pairSheaf X Y)) (x : X.space.obj A) : Truth A where
  holds {B} u := ∃ y : Y.space.obj B, Forces p (X.space.map u x, y)
  stable := by
    rintro B C u v ⟨y,h⟩
    refine ⟨Y.space.map v y, ?_⟩
    rw [X.space.composition]
    exact (meaning p).stable v _ h

theorem forces_exists (p : E.Pred (pairSheaf X Y)) (x : X.space.obj A) :
    Forces (existsP (X := X) (A := Y) p) x ↔ Covers (localWitness p x) := by
  unfold Forces
  rw [meaning_exists]
  change Covers (sieve (Predicate.someAlong (E.fst X Y) (meaning p)) x) ↔ _
  apply iff_of_eq
  apply congrArg Covers
  apply Truth.ext
  intro B u
  constructor
  · rintro ⟨⟨x', y⟩, e, h⟩
    change x' = X.space.map u x at e
    subst x'
    exact ⟨y,h⟩
  · rintro ⟨y, h⟩
    exact ⟨(X.space.map u x,y),rfl,h⟩

#print axioms meaning_join
#print axioms forces_exists
end
end ToposProof.Gravity
