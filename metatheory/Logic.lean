import metatheory.Category

/-! Connectives derived from equality, products and exponentials. -/

namespace ToposProof.Base
universe u v
variable {E : Base.{u,v}} [Topos E] {X Y Z A : E.Obj}

def meet (p q : E.Pred X) : E.Pred X :=
  equal (E.pair p q) (E.pair (E.trueAt X) (E.trueAt X))

theorem hold_meet (p q : E.Pred X) : Holds (meet p q) ↔ Holds p ∧ Holds q := by
  rw [meet, hold_equal]
  constructor
  · intro h
    have a := congrArg (fun k => k ≫ₜ E.fst E.Ω E.Ω) h
    have b := congrArg (fun k => k ≫ₜ E.snd E.Ω E.Ω) h
    simp only [pair_fst, pair_snd] at a b
    exact ⟨a, b⟩
  · rintro ⟨hp, hq⟩
    unfold Holds at hp hq
    rw [hp, hq]

theorem meet_pull (p q : E.Pred X) (s : E.Hom Y X) :
    s ≫ₜ meet p q = meet (s ≫ₜ p) (s ≫ₜ q) := by
  simp only [meet, equal_pull, comp_pair, comp_true]

def imply (p q : E.Pred X) : E.Pred X := equal (meet p q) p

theorem imply_pull (p q : E.Pred X) (s : E.Hom Y X) :
    s ≫ₜ imply p q = imply (s ≫ₜ p) (s ≫ₜ q) := by
  simp only [imply, equal_pull, meet_pull]

theorem hold_imply (p q : E.Pred X) :
    Holds (imply p q) ↔ ∀ {Y} (s : E.Hom Y X), Holds (s ≫ₜ p) → Holds (s ≫ₜ q) := by
  rw [imply, hold_equal]
  constructor
  · intro h Y s hp
    have hh : Holds (s ≫ₜ meet p q) := h.symm ▸ hp
    rw [meet_pull, hold_meet] at hh
    exact hh.2
  · intro h
    apply pred_ext
    intro Y s
    rw [meet_pull, hold_meet]
    exact ⟨And.left, fun a => ⟨a, h s a⟩⟩

theorem imply_mp {p q : E.Pred X} (h : Holds (imply p q)) (hp : Holds p) : Holds q := by
  have e := (hold_imply _ _).mp h (E.ident X)
  simp only [id_comp] at e
  exact e hp

def every (p : E.Pred (E.prod X A)) : E.Pred X :=
  equal (E.curry p) (E.curry (E.trueAt (E.prod X A)))

theorem every_pull (p : E.Pred (E.prod X A)) (s : E.Hom Y X) :
    s ≫ₜ every p = every (lift s A ≫ₜ p) := by
  simp only [every, equal_pull, curry_pull, comp_true]

theorem hold_every (p : E.Pred (E.prod X A)) : Holds (every p) ↔ Holds p := by
  rw [every, hold_equal]
  constructor
  · intro h
    have hh := congrArg (fun f => ap (E.fst X A ≫ₜ f) (E.snd X A)) h
    simpa only [curry_apply, pair_proj, id_comp, Holds] using hh
  · intro h
    exact congrArg (fun t => E.curry t) h

theorem every_at (p : E.Pred (E.prod X A)) (s : E.Hom Y X) :
    Holds (s ≫ₜ every p) ↔
      ∀ {Z} (u : E.Hom Z Y) (a : E.Hom Z A), Holds (E.pair (u ≫ₜ s) a ≫ₜ p) := by
  rw [every_pull, hold_every]
  constructor
  · intro h Z u a
    have e := pull h (E.pair u a)
    rwa [← assoc, pair_lift] at e
  · intro h
    exact h (E.fst Y A) (E.snd Y A)

theorem every_elim {p : E.Pred (E.prod X A)} (h : Holds (every p)) (a : E.Hom X A) :
    Holds (E.pair (E.ident X) a ≫ₜ p) := pull ((hold_every p).mp h) _

/-- False is the infimum of all truth values. -/
def bottom (E : Base) [Topos E] (X : E.Obj) : E.Pred X :=
  every (E.snd X E.Ω)

theorem bottom_pull (E : Base) [Topos E] {X Y : E.Obj} (s : E.Hom Y X) :
    s ≫ₜ E.bottom X = E.bottom Y := by
  simp only [bottom, every_pull, lift, pair_snd]

theorem bottom_elim (h : Holds (E.bottom X)) (p : E.Pred X) : Holds p := by
  have e := every_elim h p
  rwa [pair_snd] at e

/-- The join is the least common upper bound, quantified internally over Ω. -/
def join (p q : E.Pred X) : E.Pred X :=
  let r := E.snd X E.Ω
  let x := E.fst X E.Ω
  every (imply (imply (x ≫ₜ p) r) (imply (imply (x ≫ₜ q) r) r))

theorem join_pull (p q : E.Pred X) (s : E.Hom Y X) :
    s ≫ₜ join p q = join (s ≫ₜ p) (s ≫ₜ q) := by
  simp only [join, every_pull, imply_pull, lift, ← assoc, pair_fst, pair_snd]

theorem join_left {p : E.Pred X} (hp : Holds p) (q : E.Pred X) : Holds (join p q) := by
  apply (hold_every _).mpr
  apply (hold_imply _ _).mpr
  intro Y s h
  rw [imply_pull] at h ⊢
  have e := imply_mp h (pull (pull hp _) s)
  exact (hold_imply _ _).mpr fun t _ => pull e t

theorem join_right (p : E.Pred X) {q : E.Pred X} (hq : Holds q) : Holds (join p q) := by
  apply (hold_every _).mpr
  apply (hold_imply _ _).mpr
  intro Y s _
  rw [imply_pull]
  apply (hold_imply _ _).mpr
  intro Z t h
  rw [imply_pull, imply_pull] at h
  exact imply_mp h (pull (pull (pull hq _) _) _)

theorem join_elim {p q r : E.Pred X} (h : Holds (join p q))
    (hp : Holds (imply p r)) (hq : Holds (imply q r)) : Holds r := by
  unfold join at h
  have e := every_elim h r
  simp only [imply_pull, ← assoc, pair_fst, pair_snd, id_comp] at e
  exact imply_mp (imply_mp e hp) hq

end ToposProof.Base
