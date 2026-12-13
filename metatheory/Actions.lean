import metatheory.Sequent

/-! A concrete elementary topos of small left group actions.
Its exponential uses conjugation. Its truth object has trivial action. -/
namespace ToposProof.Actions
open Base

structure Group where
  Carrier : Type
  unit : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  unit_mul : ∀ g, mul unit g = g
  mul_unit : ∀ g, mul g unit = g
  assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  inv_unit : inv unit = unit
  inv_mul : ∀ g, mul (inv g) g = unit
  mul_inv : ∀ g, mul g (inv g) = unit
  inv_product : ∀ g h, inv (mul g h) = mul (inv h) (inv g)

structure Action (G : Group) where
  Carrier : Type
  act : G.Carrier → Carrier → Carrier
  identity : ∀ x, act G.unit x = x
  product : ∀ g h x, act (G.mul g h) x = act g (act h x)

variable {G : Group}
structure Map (X Y : Action G) where
  run : X.Carrier → Y.Carrier
  natural : ∀ g x, run (X.act g x) = Y.act g (run x)

variable {X Y Z W : Action G}

theorem Map.ext {f g : Map X Y} (h : ∀ x, f.run x = g.run x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def ident (X : Action G) : Map X X := ⟨id, fun _ _ => rfl⟩

def comp (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.run (f.run x), by intros; rw [f.natural, g.natural]⟩

abbrev trivial (G : Group) (T : Type) : Action G :=
  ⟨T, fun _ => id, fun _ => rfl, fun _ _ _ => rfl⟩

abbrev regular (G : Group) : Action G :=
  ⟨G.Carrier, G.mul, G.unit_mul, G.assoc⟩

def orbit (X : Action G) (x : X.Carrier) : Map (regular G) X :=
  ⟨fun g => X.act g x, fun g h => X.product g h x⟩

def prod (X Y : Action G) : Action G where
  Carrier := X.Carrier × Y.Carrier
  act g p := (X.act g p.1, Y.act g p.2)
  identity p := by rw [X.identity, Y.identity]
  product g h p := by rw [X.product, Y.product]

theorem cancel (X : Action G) (g : G.Carrier) (x : X.Carrier) :
    X.act (G.inv g) (X.act g x) = x := by
  rw [← X.product, G.inv_mul, X.identity]

theorem cancel' (X : Action G) (g : G.Carrier) (x : X.Carrier) :
    X.act g (X.act (G.inv g) x) = x := by
  rw [← X.product, G.mul_inv, X.identity]

def expo (A B : Action G) : Action G where
  Carrier := A.Carrier → B.Carrier
  act g f x := B.act g (f (A.act (G.inv g) x))
  identity f := by
    funext x
    simp only [G.inv_unit, A.identity, B.identity]
  product g h f := by
    funext x
    simp only [G.inv_product, A.product, B.product]

def evaluate (A B : Action G) : Map (prod (expo A B) A) B :=
  ⟨fun t => t.1 t.2, by
    intro g t
    change B.act g (t.1 (A.act (G.inv g) (A.act g t.2))) = _
    rw [cancel]⟩

def transpose (f : Map (prod X Y) Z) : Map X (expo Y Z) :=
  ⟨fun x y => f.run (x, y), by
    intro g x
    funext y
    have h := f.natural g (x, Y.act (G.inv g) y)
    change f.run (X.act g x, Y.act g (Y.act (G.inv g) y)) = _ at h
    rwa [cancel'] at h⟩

def eqAction (f g : Map X Y) : Action G where
  Carrier := { x // f.run x = g.run x }
  act a x := ⟨X.act a x.val, by rw [f.natural, g.natural, x.property]⟩
  identity x := Subtype.ext (X.identity _)
  product a b x := Subtype.ext (X.product _ _ _)

def incl (f g : Map X Y) : Map (eqAction f g) X := ⟨Subtype.val, fun _ _ => rfl⟩

abbrev category (G : Group) : Base where
  Obj := Action G
  Hom := Map
  ident := ident
  comp := comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  one := trivial G Unit
  bang _ := ⟨fun _ => (), fun _ _ => rfl⟩
  terminal _ := Map.ext fun _ => rfl
  prod := prod
  fst _ _ := ⟨Prod.fst, fun _ _ => rfl⟩
  snd _ _ := ⟨Prod.snd, fun _ _ => rfl⟩
  pair f g := ⟨fun x => (f.run x, g.run x), fun a x => Prod.ext (f.natural a x) (g.natural a x)⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_eta _ := rfl
  exp := expo
  ev := evaluate
  curry := transpose
  beta _ := rfl
  eta _ := rfl
  equalizer := eqAction
  incl := incl
  condition f g := Map.ext fun x => x.property
  incl_mono f g _ s t h := Map.ext fun x => Subtype.ext (congrArg (fun a => a.run x) h)
  factor f g U s h := by
    let t : Map U (eqAction f g) := {
      run := fun x => ⟨s.run x, congrArg (fun a => a.run x) h⟩
      natural := fun a x => Subtype.ext (s.natural a x)
    }
    exact ⟨t, rfl⟩
  Ω := trivial G Prop
  truth := ⟨fun _ => True, fun _ _ => rfl⟩

def image (m : Map X Y) : Map Y (trivial G Prop) where
  run y := ∃ x, m.run x = y
  natural g y := by
    apply propext
    constructor
    · rintro ⟨x, h⟩
      exact ⟨X.act (G.inv g) x, by rw [m.natural, h, cancel]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨X.act g x, m.natural _ _⟩

theorem mono_injective (m : Map X Y) (h : Mono (E := category G) (S := X) (X := Y) m)
    {s t} (e : m.run s = m.run t) : s = t := by
  have eq : orbit X s = orbit X t := by
    apply h (U := regular G)
    apply Map.ext
    intro g
    change m.run (X.act g s) = m.run (X.act g t)
    rw [m.natural, m.natural, e]
  have pt := congrArg (fun f => f.run G.unit) eq
  change X.act G.unit s = X.act G.unit t at pt
  rwa [X.identity, X.identity] at pt

theorem holds_iff (p : Map X (trivial G Prop)) :
    Holds (E := category G) (X := X) p ↔ ∀ x, p.run x := by
  constructor
  · intro h x
    change p = (⟨fun _ => True, fun _ _ => rfl⟩ : Map X (trivial G Prop)) at h
    rw [h]
    exact True.intro
  · intro h
    apply Map.ext
    exact fun x => propext ⟨fun _ => True.intro, fun _ => h x⟩

theorem image_spec (m : Map X Y) (h : Mono (E := category G) (S := X) (X := Y) m) :
    Classifies (E := category G) (S := X) (X := Y) m (image m) := by
  intro U s
  change Action G at U
  change Map U Y at s
  rw [holds_iff (comp s (image m))]
  constructor
  · intro all
    let f (x : U.Carrier) := Classical.choose (all x)
    have hf : ∀ x, m.run (f x) = s.run x := fun x => Classical.choose_spec (all x)
    let t : Map U X := ⟨f, fun a x => mono_injective m h (by
      rw [hf, m.natural, hf, s.natural])⟩
    exact ⟨t, Map.ext hf⟩
  · rintro ⟨t, rfl⟩
    exact fun x => ⟨Map.run (X := U) (Y := X) t x, rfl⟩

theorem image_unique (m : Map X Y) (p : Map Y (trivial G Prop))
    (hp : Classifies (E := category G) (S := X) (X := Y) m p) : p = image m := by
  apply Map.ext
  intro y
  apply propext
  constructor
  · intro py
    have hs : Holds (E := category G) (X := regular G) (comp (orbit Y y) p) := by
      apply (holds_iff _).mpr
      intro g
      change p.run (Y.act g y)
      rw [p.natural]
      exact py
    obtain ⟨t, ht⟩ := (hp (U := regular G) (orbit Y y)).mp hs
    change Map (regular G) X at t
    refine ⟨t.run G.unit, ?_⟩
    have e := congrArg (fun f : Map (regular G) Y => f.run G.unit) ht
    change m.run (t.run G.unit) = Y.act G.unit y at e
    rwa [Y.identity] at e
  · intro e
    change ∃ x, m.run x = y at e
    obtain ⟨x, ex⟩ := e
    have hm := (hp (U := X) m).mpr ⟨ident X, rfl⟩
    exact Eq.mp (congrArg p.run ex) ((holds_iff (comp m p)).mp hm x)

instance actionTopos (G : Group) : Topos (category G) where
  classify m _ := image m
  spec := image_spec
  unique m _ := image_unique m

end ToposProof.Actions
