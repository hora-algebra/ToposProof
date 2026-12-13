import gravity.Sheaves

/-! Closed cosieves classify monos of sheaves. Use the kernel pair to
prove pointwise injectivity. No subcanonicity assumption on the site. -/
namespace ToposProof.Gravity
open GR.Synthetic GR.Synthetic.Formal Base
noncomputable section
variable {X S : Sheaf} {A B : Stage}

abbrev IsMono (m : Hom S X) := Mono (E := E) (S := S) (X := X) m

theorem pointwise (m : Hom S X) (h : IsMono m) {x y : S.space.obj A}
    (e : m.app x = m.app y) : x = y := by
  let P := pairSheaf S S
  let f : Hom P X := m.comp (E.fst S S)
  let g : Hom P X := m.comp (E.snd S S)
  let U := equalizer f g
  let a : Hom U S := (E.fst S S).comp (incl f g)
  let b : Hom U S := (E.snd S S).comp (incl f g)
  have eq : a = b := h a b (E.condition f g)
  exact congrArg (fun v : Hom U S => v.app (A := A) ⟨(x,y),e⟩) eq

def image (m : Hom S X) : Predicate X.space where
  test x := ∃ y, m.app y = x
  stable u _ := fun ⟨y, hy⟩ => ⟨S.space.map u y, (m.natural u y).symm.trans (congrArg _ hy)⟩

theorem image_local (m : Hom S X) (h : IsMono m) : Local (image m) := by
  intro A x c
  let T := sieve (image m) x
  change Covers T at c
  have lift {B} (u : Arrow A B) (a : T.holds u) :
      ∃ y, m.app y = X.space.map u x := a
  let t {B} (u : Arrow A B) (a : T.holds u) := (lift u a).choose
  have ht {B} (u : Arrow A B) (a : T.holds u) :
      m.app (t u a) = X.space.map u x := (lift u a).choose_spec
  let family : FamilyOn S.space T := {
    val := t
    natural := by
      intro B C u a v
      apply pointwise m h
      rw [← m.natural, ht u a, ht _ (T.stable u v a), X.space.composition] }
  obtain ⟨y, e, _⟩ := S.sheaf T c family
  refine ⟨y, IsSheaf.separated X.sheaf c ?_⟩
  intro B u a
  rw [m.natural, e u a]
  exact ht u a

def characteristic (m : Hom S X) (h : IsMono m) : E.Pred X :=
  classifyLocal X.space ⟨image m, image_local m h⟩

theorem holds_iff (p : E.Pred X) :
    Holds p ↔ ∀ A (x : X.space.obj A), (p.app x).val.holds (Arrow.id A) := by
  constructor
  · rintro h A x
    rw [show p = _ from h]
    exact True.intro
  · intro h
    apply Morph.ext
    intro A x
    apply Subtype.ext
    apply Truth.ext
    exact fun B u => ⟨fun _ => True.intro, fun _ =>
      (p.app x).val.stable (Arrow.id A) u (h A x)⟩

theorem image_spec (m : Hom S X) (h : IsMono m) :
    Classifies (E := E) (S := S) (X := X) m (characteristic m h) := by
  intro U s
  have atId (A) (x : U.space.obj A) :
      ((characteristic m h).app (s.app x)).val.holds (Arrow.id A) ↔
      ∃ y, m.app y = s.app x := by
    change (∃ y, m.app y = X.space.map (Arrow.id A) (s.app x)) ↔ _
    rw [X.space.identity]
  rw [holds_iff]
  constructor
  · intro all
    have ex {A} (x : U.space.obj A) := (atId A x).mp (all A x)
    let t {A} (x : U.space.obj A) := (ex x).choose
    have ht {A} (x : U.space.obj A) : m.app (t x) = s.app x := (ex x).choose_spec
    let u : Hom U S := ⟨t, by
      intro A B v x
      apply pointwise m h
      rw [← m.natural, ht, ht, s.natural]⟩
    exact ⟨u, Morph.ext fun _ x => ht x⟩
  · rintro ⟨u, rfl⟩ A x
    exact (atId A x).mpr ⟨u.app x, rfl⟩

-- Pullback along a predicate's own support detects implication at each stage.
theorem test_support (p q : E.Pred X)
    (h : ∀ (U : Sheaf) (s : Hom U X), Holds (s ≫ₜ p) → Holds (s ≫ₜ q))
    (x : X.space.obj A) (a : (p.app x).val.holds (Arrow.id A)) :
    (q.app x).val.holds (Arrow.id A) := by
  have e : p.app x = top A :=
    Subtype.ext (Truth.ext fun _ u => ⟨fun _ => True.intro,
      fun _ => (p.app x).val.stable (Arrow.id A) u a⟩)
  have sat := (sub_spec p (subobject p)).mpr ⟨E.ident _, rfl⟩
  exact (holds_iff _).mp (h _ _ sat) A ⟨x,e⟩

theorem at_stage (p : E.Pred X) (x : X.space.obj A) (u : Arrow A B) :
    (p.app x).val.holds u ↔ (p.app (X.space.map u x)).val.holds (Arrow.id B) := by
  rw [← p.natural]
  rfl

theorem classify_unique (m : Hom S X) (h : IsMono m) (p : E.Pred X)
    (hp : Classifies (E := E) (S := S) (X := X) m p) : p = characteristic m h := by
  let q := characteristic m h
  have e (U : Sheaf) (s : Hom U X) : Holds (s ≫ₜ p) ↔ Holds (s ≫ₜ q) :=
    (hp s).trans (image_spec m h s).symm
  apply Morph.ext
  intro A x
  apply Subtype.ext
  apply Truth.ext
  intro B u
  rw [at_stage p x u, at_stage (characteristic m h) x u]
  exact ⟨test_support p q (fun U s => (e U s).mp) _,
    test_support q p (fun U s => (e U s).mpr) _⟩

instance smoothTopos : Topos E where
  classify := characteristic
  spec := image_spec
  unique := classify_unique

#print axioms smoothTopos
end
end ToposProof.Gravity
