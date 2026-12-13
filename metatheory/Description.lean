import metatheory.Readback

/-! Unique choice for total single-valued relations, valid in every
elementary topos even with arbitrary parameters. -/
namespace ToposProof
universe u v
open Base Model
variable {E : Base.{u,v}} [Topos E] {X Y A B : E.Obj}

namespace Base

theorem mono_epi_section (m : E.Hom X Y) (mono : Mono m) (epi : Epi m) :
    ∃ s : E.Hom Y X, s ≫ₜ m = E.ident Y := by
  let p := Topos.classify m mono
  have hp : Holds (m ≫ₜ p) := (Topos.spec m mono _).mpr ⟨E.ident _, E.id_comp _⟩
  apply (Topos.spec m mono _).mp
  rw [id_comp]
  apply epi
  rw [comp_true]
  exact hp

/-- An internally total predicate which has at most one value after
every change of base has a section on the original base. -/
theorem describe (p : E.Pred (E.prod X B)) (total : Holds (existsP p))
    (unique : ∀ {U} (s : E.Hom U X) (y z : E.Hom U B),
      Holds (E.pair s y ≫ₜ p) → Holds (E.pair s z ≫ₜ p) → y = z) :
    ∃ f : E.Hom X B, Holds (E.pair (E.ident X) f ≫ₜ p) := by
  let m := subobject p
  let proj := m ≫ₜ E.fst X B
  have mono : Mono proj := by
    intro U u v huv
    have same : (u ≫ₜ m) ≫ₜ E.fst X B = (v ≫ₜ m) ≫ₜ E.fst X B := by
      rw [assoc, assoc]
      exact huv
    apply sub_mono p
    apply prod_ext same
    apply unique ((u ≫ₜ m) ≫ₜ E.fst X B)
    · rw [pair_eta]
      exact (sub_spec p _).mpr ⟨u, rfl⟩
    · rw [same, pair_eta]
      exact (sub_spec p _).mpr ⟨v, rfl⟩
  obtain ⟨s, hs⟩ := mono_epi_section proj mono (exists_epi total)
  refine ⟨(s ≫ₜ m) ≫ₜ E.snd X B, (sub_spec p _).mpr ⟨s, ?_⟩⟩
  rw [← hs]
  unfold proj
  rw [← assoc, pair_eta]
end Base

variable {M : Model E} {g : Ctx} {a b : Ty} {ρ : M.Env g X} {p : Form (a :: g)}
  {q r : Form g}

theorem all_here (h : Holds (eval (.bind .all p) ρ)) (x : E.Hom X (M.obj a)) :
    Holds (eval p (ρ.cons x)) := by
  simpa only [Env.pull_id] using all_at.mp h (E.ident X) x

theorem exists_here (x : E.Hom X (M.obj a)) (h : Holds (eval p (ρ.cons x))) :
    Holds (eval (.bind .ex p) ρ) := by
  apply exists_intro x
  rwa [eval_pair, Env.pull_id]

theorem imp_at :
    Holds (eval (.bin .imp q r) ρ) ↔ ∀ {U} (s : E.Hom U X),
      Holds (eval q (ρ.pull s)) → Holds (eval r (ρ.pull s)) := by
  simp only [eval, interpBinary, hold_imply, reindex]

/-- ∀ R. ((∀ x. ∃ y. R x y) ∧ (∀ x y z. R x y → R x z → y = z))
          → ∃ f. ∀ x. R x (f x). -/
def description (a b : Ty) : Form g :=
  .bind (.all (a := .arr a (.arr b .prop))) (.bin .imp
    (.bin .conj
      (.bind (.all (a := a)) (.bind (.ex (a := b))
        (.bin .app (.bin .app (.var (.s (.s .z))) (.var (.s .z))) (.var .z))))
      (.bind (.all (a := a)) (.bind (.all (a := b)) (.bind (.all (a := b))
        (.bin .imp
          (.bin .app (.bin .app (.var (.s (.s (.s .z)))) (.var (.s (.s .z)))) (.var (.s .z)))
          (.bin .imp
            (.bin .app (.bin .app (.var (.s (.s (.s .z)))) (.var (.s (.s .z)))) (.var .z))
            (.bin .eq (.var (.s .z)) (.var .z))))))))
    (.bind (.ex (a := .arr a b)) (.bind (.all (a := a))
      (.bin .app (.bin .app (.var (.s (.s .z))) (.var .z))
        (.bin .app (.var (.s .z)) (.var .z))))))

theorem description_valid (a b : Ty) (ρ : M.Env g X) :
    Holds (eval (description a b) ρ) := by
  apply all_at.mpr
  intro Y s R
  apply imp_at.mpr
  intro U t h
  obtain ⟨ht, hu⟩ := (hold_meet _ _).mp h
  let A := M.obj a
  let B := M.obj b
  let V := E.prod U A
  let rel : E.Hom V (E.exp B E.Ω) := ap (E.fst U A ≫ₜ t ≫ₜ R) (E.snd U A)
  let p : E.Pred (E.prod V B) := ap (E.fst V B ≫ₜ rel) (E.snd V B)
  have total : Holds (existsP p) := by
    have h' := (hold_every _).mp ht
    simpa only [eval, interpBind, interpBinary, Env.up, Env.cons, Env.pull,
      p, rel, ap_pull, A, B, V] using h'
  have unique : ∀ {W} (u : E.Hom W V) (y z : E.Hom W B),
      Holds (E.pair u y ≫ₜ p) → Holds (E.pair u z ≫ₜ p) → y = z := by
    intro W u y z hy hz
    have h' := all_at.mp hu (u ≫ₜ E.fst U A) (u ≫ₜ E.snd U A)
    have h'' := all_here (all_here h' y) z
    simp only [eval, interpBinary, Env.cons, Env.pull, p, rel, ap_pull, ← assoc,
      pair_fst, pair_snd] at h'' hy hz
    exact (hold_equal _ _).mp (imply_mp (imply_mp h'' hy) hz)
  obtain ⟨f, hf⟩ := describe p total unique
  apply exists_here (E.curry f)
  apply (hold_every _).mpr
  simp only [p, ap_pull, ← assoc, pair_fst, pair_snd, id_comp] at hf
  simpa only [eval, interpBinary, Env.up, Env.cons, Env.pull, curry_apply, pair_proj,
    id_comp, rel, A, V] using hf

namespace Wire

/-- The candidate instances are untrusted hints. Only a syntactically identical
premise can be discharged by the description theorem. -/
def remaining (instances : List (Ty × Ty)) (H : Hyps g) : Hyps g :=
  H.filter fun t => !(instances.any fun ab => decide (t = description ab.1 ab.2))

theorem restore (instances : List (Ty × Ty)) (H : Hyps g)
    (h : Satisfies ρ (remaining instances H)) : Satisfies ρ H := by
  intro t ht
  by_cases valid : (instances.any fun ab => decide (t = description ab.1 ab.2)) = true
  · obtain ⟨⟨a, b⟩, _, he⟩ := List.any_eq_true.mp valid
    rw [of_decide_eq_true he]
    exact description_valid a b ρ
  · exact h t (List.mem_filter.mpr ⟨ht, by simp [valid]⟩)

theorem withDescriptions {s : Statement} {bs : Bytes} (ok : accepts s bs = true)
    (instances : List (Ty × Ty)) (F : M.TheoryModel (remaining instances s.premises)) :
    Holds (eval s.goal F.ops) :=
  interpret ok (M := M) ⟨F.ops, restore instances _ F.laws⟩

end Wire

#print axioms Wire.restore
#print axioms Base.describe
#print axioms description_valid
end ToposProof
