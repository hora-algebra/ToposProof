import metatheory.Presheaf

/-! Classification of all subobjects in a presheaf category by sieves. -/
namespace ToposProof.Presheaf
open Base
universe u
variable {C : Small.{u}} {i j : C.Obj} {A B : Presheaf C}

theorem maximal_iff (p : Sieve i) : p = maximal i ↔ p.mem (C.id i) := by
  constructor
  · rintro rfl
    exact True.intro
  · intro h
    apply Sieve.ext
    intro j f
    exact ⟨fun _ => True.intro, fun _ => by simpa using p.down _ f h⟩

theorem at_id (p : Map A (truthValues C)) (f : C.Hom i j) (x : A.obj j) :
    (p.app (A.res f x)).mem (C.id i) ↔ (p.app x).mem f := by
  rw [p.natural]
  change (p.app x).mem (C.comp (C.id i) f) ↔ _
  rw [C.id_comp]

theorem holds_iff (p : Map A (truthValues C)) :
    Holds (E := category C) (X := A) p ↔ ∀ i (x : A.obj i), (p.app x).mem (C.id i) := by
  constructor
  · intro h i x
    apply (maximal_iff _).mp
    exact congrArg (fun t : Map A (truthValues C) => t.app (i := i) x) h
  · intro h
    exact Map.ext fun i x => (maximal_iff _).mpr (h i x)

theorem element_holds (p : Map A (truthValues C)) (x : A.obj i) :
    Holds (E := category C) (X := rep i) (comp (element x) p) ↔ (p.app x).mem (C.id i) := by
  rw [holds_iff]
  constructor
  · intro h
    exact (at_id p (C.id i) x).mp (h _ (C.id i))
  · intro h j f
    apply (at_id p f x).mpr
    rw [(maximal_iff _).mpr h]
    exact True.intro

def image (m : Map A B) : Map B (truthValues C) where
  app y := {
    mem f := ∃ x, m.app x = B.res f y
    down := by
      rintro j k f g ⟨x, hx⟩
      exact ⟨A.res g x, by rw [m.natural, hx, B.compose]⟩ }
  natural f y := by
    apply Sieve.ext
    intro _ g
    change (∃ x, m.app x = B.res g (B.res f y)) ↔ ∃ x, m.app x = B.res (C.comp g f) y
    rw [B.compose]

theorem image_id (m : Map A B) (y : B.obj i) :
    ((image m).app y).mem (C.id i) ↔ ∃ x, m.app x = y := by
  change (∃ x, m.app x = B.res (C.id i) y) ↔ _
  rw [B.identity]

theorem mono_injective (m : Map A B) (h : Mono (E := category C) (S := A) (X := B) m)
    {x y : A.obj i} (e : m.app x = m.app y) : x = y := by
  have k : element x = element y := by
    apply h (U := rep i)
    apply Map.ext
    intro j f
    change C.Hom j i at f
    change m.app (A.res f x) = m.app (A.res f y)
    rw [m.natural, m.natural, e]
  have same := congrArg (fun t : Map (rep i) A => t.app (i := i) (C.id i)) k
  change A.res (C.id i) x = A.res (C.id i) y at same
  simpa using same

theorem image_spec (m : Map A B) (h : Mono (E := category C) (S := A) (X := B) m) :
    Classifies (E := category C) (S := A) (X := B) m (image m) := by
  intro U s
  change Presheaf C at U
  change Map U B at s
  rw [holds_iff (comp s (image m))]
  constructor
  · intro all
    have ex (i) (x : U.obj i) : ∃ a, m.app a = s.app x := (image_id m _).mp (all i x)
    let k {i} (x : U.obj i) := Classical.choose (ex i x)
    have hk {i} (x : U.obj i) : m.app (k x) = s.app x := Classical.choose_spec (ex i x)
    let t : Map U A := {
      app := k
      natural := fun f x => mono_injective m h (by rw [hk, m.natural, hk, s.natural])
    }
    exact ⟨t, Map.ext fun _ x => hk x⟩
  · rintro ⟨t, rfl⟩ i x
    change Map U A at t
    exact (image_id m _).mpr ⟨t.app x, rfl⟩

theorem image_unique (m : Map A B) (p : Map B (truthValues C))
    (hp : Classifies (E := category C) (S := A) (X := B) m p) : p = image m := by
  have point (i) (y : B.obj i) : (p.app y).mem (C.id i) ↔ ∃ x, m.app x = y := by
    constructor
    · intro h
      obtain ⟨t, ht⟩ := (hp (U := rep i) (element y)).mp ((element_holds p y).mpr h)
      change Map (rep i) A at t
      refine ⟨t.app (C.id i), ?_⟩
      have e := congrArg (fun s : Map (rep i) B => s.app (i := i) (C.id i)) ht
      change m.app _ = B.res (C.id i) y at e
      rwa [B.identity] at e
    · rintro ⟨x, rfl⟩
      have hm := (hp (U := A) m).mpr ⟨ident A, rfl⟩
      exact (holds_iff (comp m p)).mp hm i x
  apply Map.ext
  intro i y
  apply Sieve.ext
  intro j f
  exact (at_id p f y).symm.trans (point j _)

instance presheafTopos (C : Small.{u}) : Topos (category C) where
  classify m _ := image m
  spec := image_spec
  unique m _ := image_unique m

#print axioms presheafTopos
end ToposProof.Presheaf
