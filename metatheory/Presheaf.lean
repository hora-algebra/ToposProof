import metatheory.Sequent

/-! Contravariant set-valued functors on any small category. The exponential
contains coherent families over every map to the current stage. -/
namespace ToposProof
universe u

structure Small where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (i : Obj) → Hom i i
  comp : {i j k : Obj} → Hom i j → Hom j k → Hom i k
  id_comp : ∀ {i j} (f : Hom i j), comp (id i) f = f
  comp_id : ∀ {i j} (f : Hom i j), comp f (id j) = f
  assoc : ∀ {i j k l} (f : Hom i j) (g : Hom j k) (h : Hom k l),
    comp (comp f g) h = comp f (comp g h)

structure Presheaf (C : Small.{u}) where
  obj : C.Obj → Type u
  res : {i j : C.Obj} → C.Hom i j → obj j → obj i
  identity : ∀ (i : C.Obj) (x : obj i), res (C.id i) x = x
  compose : ∀ {i j k : C.Obj} (f : C.Hom i j) (g : C.Hom j k) (x : obj k),
    res (C.comp f g) x = res f (res g x)

namespace Presheaf
open Base

variable {C : Small.{u}} {i j k : C.Obj}
attribute [simp] Small.id_comp Small.comp_id identity

structure Map (A B : Presheaf C) where
  app : ∀ {i}, A.obj i → B.obj i
  natural : ∀ {i j} (f : C.Hom i j) (x : A.obj j), app (A.res f x) = B.res f (app x)

variable {A B D : Presheaf C}
theorem Map.ext {f g : Map A B} (e : ∀ i (x : A.obj i), f.app x = g.app x) : f = g := by
  cases f
  cases g
  congr
  funext i x
  exact e i x

def ident (A : Presheaf C) : Map A A := ⟨fun x => x, fun _ _ => rfl⟩

def comp (f : Map A B) (g : Map B D) : Map A D :=
  ⟨fun x => g.app (f.app x), by intros; rw [f.natural, g.natural]⟩

def const (C : Small.{u}) (X : Type u) : Presheaf C :=
  ⟨fun _ => X, fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩

def rep (i : C.Obj) : Presheaf C :=
  ⟨fun j => C.Hom j i, fun f g => C.comp f g, fun _ _ => C.id_comp _,
    fun f g h => C.assoc f g h⟩

def element (x : A.obj i) : Map (rep i) A :=
  ⟨fun f => A.res f x, fun f g => A.compose f g x⟩

theorem yoneda (f : Map (rep i) A) : element (f.app (C.id i)) = f := by
  apply Map.ext
  intro j u
  have h := (f.natural u (C.id i)).symm
  change C.Hom j i at u
  change A.res u _ = _
  simpa only [rep, Small.comp_id] using h

def prod (A B : Presheaf C) : Presheaf C where
  obj i := A.obj i × B.obj i
  res f x := (A.res f x.1, B.res f x.2)
  identity _ _ := Prod.ext (A.identity _ _) (B.identity _ _)
  compose f g _ := Prod.ext (A.compose f g _) (B.compose f g _)

structure Family (A B : Presheaf C) (i : C.Obj) where
  run : ∀ {j}, C.Hom j i → A.obj j → B.obj j
  natural : ∀ {j k} (f : C.Hom j i) (g : C.Hom k j) (x : A.obj j),
    B.res g (run f x) = run (C.comp g f) (A.res g x)

theorem Family.ext {s t : Family A B i}
    (e : ∀ j (f : C.Hom j i) (x : A.obj j), s.run f x = t.run f x) : s = t := by
  cases s
  cases t
  congr
  funext j f x
  exact e j f x

def restrict (f : C.Hom i j) (p : Family A B j) : Family A B i :=
  ⟨fun g x => p.run (C.comp g f) x, by
    intro _ _ g h x
    rw [p.natural, C.assoc]⟩

def expo (A B : Presheaf C) : Presheaf C where
  obj := Family A B
  res := restrict
  identity i p := Family.ext fun _ f _ => by simp only [restrict, Small.comp_id]
  compose f g p := Family.ext fun _ h _ => by simp only [restrict, Small.assoc]

def evaluate (A B : Presheaf C) : Map (prod (expo A B) A) B where
  app {i} p := p.1.run (C.id i) p.2
  natural {i j} f p := by
    change p.1.run (C.comp (C.id i) f) (A.res f p.2) = B.res f (p.1.run (C.id j) p.2)
    rw [p.1.natural, C.id_comp, C.comp_id]

def transpose (f : Map (prod A B) D) : Map A (expo B D) where
  app x := {
    run := fun u y => f.app (A.res u x, y)
    natural := by
      intro j k u v y
      rw [A.compose]
      exact (f.natural v (A.res u x, y)).symm }
  natural u x := by
    apply Family.ext
    intro _ v y
    change f.app (A.res v (A.res u x), y) = f.app (A.res (C.comp v u) x, y)
    rw [A.compose]

def eqObj (f g : Map A B) : Presheaf C where
  obj i := {x : A.obj i // f.app x = g.app x}
  res u x := ⟨A.res u x.val, by rw [f.natural, g.natural, x.property]⟩
  identity i x := Subtype.ext (A.identity _ _)
  compose u v x := Subtype.ext (A.compose u v _)

def incl (f g : Map A B) : Map (eqObj f g) A :=
  ⟨fun x => x.val, fun _ _ => rfl⟩

structure Sieve (i : C.Obj) where
  mem : ∀ {j}, C.Hom j i → Prop
  down : ∀ {j k} (u : C.Hom j i) (v : C.Hom k j), mem u → mem (C.comp v u)

theorem Sieve.ext {s t : Sieve i} (h : ∀ j (u : C.Hom j i), s.mem u ↔ t.mem u) :
    s = t := by
  cases s
  cases t
  congr
  funext j u
  exact propext (h j u)

def maximal (i : C.Obj) : Sieve i := ⟨fun _ => True, fun _ _ _ => True.intro⟩

def restrictSieve (u : C.Hom i j) (p : Sieve j) : Sieve i :=
  ⟨fun f => p.mem (C.comp f u), fun f g h => by
    rw [C.assoc]
    exact p.down _ _ h⟩

def truthValues (C : Small.{u}) : Presheaf C where
  obj := Sieve
  res := restrictSieve
  identity i p := Sieve.ext fun _ _ => by simp only [restrictSieve, Small.comp_id]
  compose f g p := Sieve.ext fun _ _ => by simp only [restrictSieve, Small.assoc]

abbrev category (C : Small.{u}) : Base.{u+1,u} where
  Obj := Presheaf C
  Hom := Map
  ident := ident
  comp := comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  one := const C PUnit
  bang _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  terminal _ := Map.ext fun _ _ => rfl
  prod := prod
  fst _ _ := ⟨Prod.fst, fun _ _ => rfl⟩
  snd _ _ := ⟨Prod.snd, fun _ _ => rfl⟩
  pair f g := ⟨fun x => (f.app x, g.app x), fun u x => Prod.ext (f.natural u x) (g.natural u x)⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_eta _ := rfl
  exp := expo
  ev := evaluate
  curry := transpose
  beta {X A B} f := by
    apply Map.ext
    intro i x
    change f.app (X.res (C.id i) x.1, x.2) = _
    rw [X.identity]
    rfl
  eta {X A B} f := by
    apply Map.ext
    intro i x
    apply Family.ext
    intro j u a
    change (f.app (X.res u x)).run (C.id j) a = (f.app x).run u a
    rw [f.natural]
    change (f.app x).run (C.comp (C.id j) u) a = _
    rw [C.id_comp]
  equalizer := eqObj
  incl := incl
  condition f g := Map.ext fun _ x => x.property
  incl_mono f g _ s t h := Map.ext fun i x =>
    Subtype.ext (congrArg (fun a => a.app (i := i) x) h)
  factor f g X s h := by
    let t : Map X (eqObj f g) := {
      app := fun {i} x => ⟨s.app x, congrArg (fun a => a.app (i := i) x) h⟩
      natural := fun u x => Subtype.ext (s.natural u x)
    }
    exact ⟨t, rfl⟩
  Ω := truthValues C
  truth := ⟨fun {i} _ => maximal i, fun _ _ => rfl⟩

end Presheaf
end ToposProof
