import Init

/-!
Chosen finite products, equalizers, exponentials and a subobject classifier.
All data refer to a single category. No points, generators, choice of sections,
natural numbers object or completeness for infinite diagrams are required.
-/

namespace ToposProof
universe u v

structure Base where
  Obj : Type u
  Hom : Obj → Obj → Type v
  ident : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (ident X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (ident Y) = f
  assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    comp (comp f g) h = comp f (comp g h)
  one : Obj
  bang : (X : Obj) → Hom X one
  terminal : ∀ {X} (f : Hom X one), f = bang X
  prod : Obj → Obj → Obj
  fst : (X Y : Obj) → Hom (prod X Y) X
  snd : (X Y : Obj) → Hom (prod X Y) Y
  pair : {X A B : Obj} → Hom X A → Hom X B → Hom X (prod A B)
  pair_fst : ∀ {X A B} (x : Hom X A) (y : Hom X B), comp (pair x y) (fst A B) = x
  pair_snd : ∀ {X A B} (x : Hom X A) (y : Hom X B), comp (pair x y) (snd A B) = y
  pair_eta : ∀ {X A B} (x : Hom X (prod A B)), pair (comp x (fst A B)) (comp x (snd A B)) = x
  exp : Obj → Obj → Obj
  ev : (A B : Obj) → Hom (prod (exp A B) A) B
  curry : {X A B : Obj} → Hom (prod X A) B → Hom X (exp A B)
  beta : ∀ {X A B} (f : Hom (prod X A) B),
    comp (pair (comp (fst X A) (curry f)) (snd X A)) (ev A B) = f
  eta : ∀ {X A B} (g : Hom X (exp A B)),
    curry (comp (pair (comp (fst X A) g) (snd X A)) (ev A B)) = g
  equalizer : {X Y : Obj} → Hom X Y → Hom X Y → Obj
  incl : {X Y : Obj} → (f g : Hom X Y) → Hom (equalizer f g) X
  condition : ∀ {X Y} (f g : Hom X Y), comp (incl f g) f = comp (incl f g) g
  incl_mono : ∀ {X Y} (f g : Hom X Y) {U} (s t : Hom U (equalizer f g)),
    comp s (incl f g) = comp t (incl f g) → s = t
  factor : ∀ {X Y} (f g : Hom X Y) {U} (s : Hom U X), comp s f = comp s g →
    ∃ t : Hom U (equalizer f g), comp t (incl f g) = s
  Ω : Obj
  truth : Hom one Ω

namespace Base
variable {E : Base.{u,v}} {A B X Y Z S : E.Obj}

scoped notation:80 x:81 " ≫ₜ " y:80 => Base.comp _ x y

attribute [simp] id_comp comp_id pair_fst pair_snd pair_eta

abbrev Mono (m : E.Hom S X) : Prop :=
  ∀ {U} (s t : E.Hom U S), s ≫ₜ m = t ≫ₜ m → s = t

def Epi (e : E.Hom X Y) : Prop :=
  ∀ {U} (s t : E.Hom Y U), e ≫ₜ s = e ≫ₜ t → s = t

abbrev Pred (E : Base) (X : E.Obj) := E.Hom X E.Ω

def trueAt (E : Base) (X : E.Obj) : E.Pred X := E.bang X ≫ₜ E.truth

def Holds (p : E.Pred X) : Prop := p = E.trueAt X

/-- For a mono m this is exactly the pullback property for truth.
The factor in the right-hand side is unique by monicity. -/
def Classifies (m : E.Hom S X) (p : E.Pred X) : Prop :=
  ∀ {U} (x : E.Hom U X), Holds (x ≫ₜ p) ↔ ∃ y : E.Hom U S, y ≫ₜ m = x

class Topos (E : Base.{u,v}) where
  classify : {S X : E.Obj} → (m : E.Hom S X) → Mono m → E.Pred X
  spec : ∀ {S X} (m : E.Hom S X) (h : Mono m), Classifies m (classify m h)
  unique : ∀ {S X} (m : E.Hom S X) (h : Mono m) (p : E.Pred X),
    Classifies m p → p = classify m h

theorem prod_ext {s t : E.Hom X (E.prod A B)}
    (ha : s ≫ₜ E.fst A B = t ≫ₜ E.fst A B) (hb : s ≫ₜ E.snd A B = t ≫ₜ E.snd A B) :
    s = t := by
  calc
    _ = E.pair (s ≫ₜ E.fst A B) (s ≫ₜ E.snd A B) := (E.pair_eta s).symm
    _ = _ := by rw [ha, hb, pair_eta]

theorem comp_pair (u : E.Hom Y X) (x : E.Hom X A) (y : E.Hom X B) :
    u ≫ₜ E.pair x y = E.pair (u ≫ₜ x) (u ≫ₜ y) := by
  apply prod_ext <;> simp [assoc]

@[simp] theorem pair_proj (E : Base) (X Y : E.Obj) :
    E.pair (E.fst X Y) (E.snd X Y) = E.ident (E.prod X Y) := by
  apply prod_ext <;> simp

@[simp] theorem comp_bang (f : E.Hom X Y) : f ≫ₜ E.bang Y = E.bang X :=
  E.terminal _

@[simp] theorem comp_true (f : E.Hom X Y) : f ≫ₜ E.trueAt Y = E.trueAt X := by
  unfold trueAt
  rw [← assoc, comp_bang]

theorem pull {p : E.Pred X} (hp : Holds p) (x : E.Hom Y X) : Holds (x ≫ₜ p) :=
  (congrArg (fun q => x ≫ₜ q) hp).trans (comp_true x)

def lift (s : E.Hom Y X) (A : E.Obj) : E.Hom (E.prod Y A) (E.prod X A) :=
  E.pair (E.fst Y A ≫ₜ s) (E.snd Y A)

@[simp] theorem pair_lift (s : E.Hom Y X) (u : E.Hom Z Y) (a : E.Hom Z A) :
    E.pair u a ≫ₜ lift s A = E.pair (u ≫ₜ s) a := by
  simp [lift, comp_pair, ← assoc]

def ap (f : E.Hom X (E.exp A B)) (x : E.Hom X A) : E.Hom X B :=
  E.pair f x ≫ₜ E.ev A B

theorem ap_pull (f : E.Hom X (E.exp A B)) (x : E.Hom X A) (u : E.Hom Y X) :
    u ≫ₜ ap f x = ap (u ≫ₜ f) (u ≫ₜ x) := by
  unfold ap
  rw [← assoc, comp_pair]

theorem curry_apply (f : E.Hom (E.prod X A) B) (s : E.Hom Y X) (a : E.Hom Y A) :
    ap (s ≫ₜ E.curry f) a = E.pair s a ≫ₜ f := by
  have h := congrArg (fun k => E.pair s a ≫ₜ k) (E.beta f)
  simpa only [← assoc, comp_pair, pair_fst, pair_snd, ap] using h

theorem exp_ext {f g : E.Hom X (E.exp A B)}
    (h : ∀ {Y} (s : E.Hom Y X) (a : E.Hom Y A), ap (s ≫ₜ f) a = ap (s ≫ₜ g) a) :
    f = g := by
  have e := congrArg (fun k => E.curry k) (h (E.fst X A) (E.snd X A))
  simpa only [ap, eta] using e

theorem curry_pull (f : E.Hom (E.prod X A) B) (u : E.Hom Y X) :
    u ≫ₜ E.curry f = E.curry (lift u A ≫ₜ f) := by
  apply exp_ext
  intro Z s a
  rw [← assoc, curry_apply, curry_apply, ← assoc, pair_lift]

abbrev support (p : E.Pred X) := E.equalizer p (E.trueAt X)
def subobject (p : E.Pred X) : E.Hom (support p) X := E.incl p (E.trueAt X)

theorem sub_mono (p : E.Pred X) : Mono (subobject p) := E.incl_mono _ _

theorem sub_spec (p : E.Pred X) : Classifies (subobject p) p := by
  intro U x
  constructor
  · intro h
    exact E.factor _ _ x (Eq.trans h (comp_true x).symm)
  · rintro ⟨y, rfl⟩
    unfold Holds subobject
    rw [assoc, condition, comp_true, comp_true]

variable [Topos E]

theorem pred_ext {p q : E.Pred X}
    (h : ∀ {Y} (s : E.Hom Y X), Holds (s ≫ₜ p) ↔ Holds (s ≫ₜ q)) : p = q := by
  have hq : Classifies (subobject p) q := fun x => (h x).symm.trans (sub_spec p x)
  exact (Topos.unique _ (sub_mono p) _ (sub_spec p)).trans
    (Topos.unique _ (sub_mono p) _ hq).symm

def equal (f g : E.Hom X A) : E.Pred X :=
  Topos.classify (E.incl f g) (E.incl_mono f g)

theorem equal_at (f g : E.Hom X A) (s : E.Hom Y X) :
    Holds (s ≫ₜ equal f g) ↔ s ≫ₜ f = s ≫ₜ g := by
  rw [equal, Topos.spec _ _ s]
  constructor
  · rintro ⟨y, rfl⟩
    rw [assoc, assoc, condition]
  · exact E.factor f g s

theorem hold_equal (f g : E.Hom X A) : Holds (equal f g) ↔ f = g := by
  simpa only [id_comp] using equal_at f g (E.ident X)

theorem equal_pull (f g : E.Hom X A) (s : E.Hom Y X) :
    s ≫ₜ equal f g = equal (s ≫ₜ f) (s ≫ₜ g) := by
  apply pred_ext
  intro Z t
  rw [← assoc, equal_at, equal_at, assoc, assoc]

end Base
end ToposProof
