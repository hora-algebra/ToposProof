import metatheory.Semantics
import metatheory.Deduction

namespace ToposProof
open Base
universe u v
variable {E : Base.{u,v}} [Topos E] {M : Model E} {g : Ctx} {a : Ty}
  {H : Hyps g} {p q : Form g} {X Y : E.Obj}

namespace Model

def Satisfies (ρ : M.Env g X) (H : Hyps g) : Prop :=
  ∀ p ∈ H, Holds (eval p ρ)

theorem Satisfies.cons {ρ : M.Env g X} (h : Satisfies ρ H) (hp : Holds (eval p ρ)) :
    Satisfies ρ (p :: H) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hp
  · exact h r hr

theorem Satisfies.pull {ρ : M.Env g X} (h : Satisfies ρ H) (s : E.Hom Y X) :
    Satisfies (ρ.pull s) H := by
  intro r hr
  rw [← reindex]
  exact Base.pull (h r hr) s

theorem Satisfies.up {ρ : M.Env g X} (h : Satisfies ρ H) (a : Ty) :
    Satisfies (ρ.up a) (shift a H) := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  rw [eval_wk]
  exact Base.pull (h p hp) _

theorem Satisfies.extend {ρ : M.Env g X} (h : Satisfies ρ H) (x : E.Hom X (M.obj a)) :
    Satisfies (ρ.cons x) (shift a H) := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  rw [eval_wk_cons]
  exact h p hp

def Entails (M : Model E) (H : Hyps g) (p : Form g) : Prop :=
  ∀ {U} (ρ : M.Env g U), Satisfies ρ H → Holds (eval p ρ)

theorem deduction (h : M.Entails (p :: H) q) {ρ : M.Env g X} (hρ : Satisfies ρ H) :
    Holds (imply (eval p ρ) (eval q ρ)) := by
  apply (hold_imply _ _).mpr
  intro Y s hp
  rw [reindex] at hp ⊢
  exact h _ ((hρ.pull s).cons hp)

theorem extensional {ρ : M.Env g X} (hρ : Satisfies ρ H)
    {b} {f k : Tm g (.arr a b)}
    (h : M.Entails (shift a H) (.bin .eq (atVar f) (atVar k))) :
    eval f ρ = eval k ρ := by
  apply exp_ext
  intro Y s x
  have e := h _ ((hρ.pull s).extend x)
  simp only [eval, interpBinary, atVar, hold_equal, eval_wk_cons] at e
  rw [reindex, reindex]
  exact e

end Model
open Model

private theorem lookup_mem {α : Type} {l : List α} {x : α} {n : Nat}
    (h : lookup l n = some x) : x ∈ l := by
  induction l generalizing n with
  | nil => cases n <;> cases h
  | cons y ys ih =>
    cases n with
    | zero =>
      have he : some y = some x := h
      cases he
      exact .head _
    | succ k => exact .tail _ (ih (n := k) h)

theorem Deriv.sound (D : Deriv H p) (M : Model E) : M.Entails H p := by
  induction D with
  | hyp n hn =>
    intro X ρ h
    exact h _ (lookup_mem hn)
  | truth =>
    intro X ρ _
    rfl
  | absurd _ ih =>
    intro X ρ h
    exact bottom_elim (ih ρ h) _
  | intro _ ih =>
    intro X ρ h
    exact deduction ih h
  | mp _ _ ih ip =>
    intro X ρ h
    exact imply_mp (ih ρ h) (ip ρ h)
  | both _ _ ip iq =>
    intro X ρ h
    exact (hold_meet _ _).mpr ⟨ip ρ h, iq ρ h⟩
  | first _ ih =>
    intro X ρ h
    exact ((hold_meet _ _).mp (ih ρ h)).1
  | second _ ih =>
    intro X ρ h
    exact ((hold_meet _ _).mp (ih ρ h)).2
  | left _ ih =>
    intro X ρ h
    exact join_left (ih ρ h) _
  | right _ ih =>
    intro X ρ h
    exact join_right _ (ih ρ h)
  | cases _ _ _ ih ip iq =>
    intro X ρ h
    exact join_elim (ih ρ h) (deduction ip h) (deduction iq h)
  | gen _ ih =>
    intro X ρ h
    exact (hold_every _).mpr (ih _ (h.up _))
  | inst x _ ih =>
    intro X ρ h
    rw [← eval_instance]
    exact every_elim (ih ρ h) _
  | witness x _ ih =>
    intro X ρ h
    apply exists_intro (eval x ρ)
    rw [eval_instance]
    exact ih ρ h
  | unpack _ _ ih step =>
    intro X ρ h
    apply exists_elim (ih ρ h)
    rw [← eval_wk]
    exact deduction step (h.up _)
  | refl =>
    intro X ρ _
    exact (hold_equal _ _).mpr rfl
  | rewrite body _ _ ie ip =>
    intro X ρ h
    have e := (hold_equal _ _).mp (ie ρ h)
    rw [eval_single, ← e, ← eval_single]
    exact ip ρ h
  | @beta g H a b f x =>
    intro X ρ _
    apply (hold_equal _ _).mpr
    change ap (E.curry (eval f (ρ.up a))) (eval x ρ) = _
    have e := curry_apply (eval f (ρ.up a)) (E.ident X) (eval x ρ)
    rwa [id_comp, eval_instance] at e
  | projL =>
    intro X ρ _
    exact (hold_equal _ _).mpr (E.pair_fst _ _)
  | projR =>
    intro X ρ _
    exact (hold_equal _ _).mpr (E.pair_snd _ _)
  | eta =>
    intro X ρ _
    exact (hold_equal _ _).mpr (E.pair_eta _)
  | unique =>
    intro X ρ _
    exact (hold_equal _ _).mpr ((E.terminal _).trans (E.terminal _).symm)
  | ext _ ih =>
    intro X ρ h
    exact (hold_equal _ _).mpr (extensional h ih)
  | iff _ _ ip iq =>
    intro X ρ h
    apply (hold_equal _ _).mpr
    apply pred_ext
    intro Y s
    exact ⟨(hold_imply _ _).mp (ip ρ h) s, (hold_imply _ _).mp (iq ρ h) s⟩

#print axioms Deriv.sound
end ToposProof
