import representation.Categories

/-! Restriction of vector presheaves along functors of small categories.
The slice over `i` is the category of arrows into `i`. Its presheaf topos
is the one in which a statement at stage `i` is tested. -/
namespace ToposProof.Representations
open CategoryTheory
noncomputable section

/-- A functor between the small categories used as sites. -/
structure SiteMap (D C : Small.{0}) where
  obj : D.Obj → C.Obj
  hom : ∀ {i j}, D.Hom i j → C.Hom (obj i) (obj j)
  id : ∀ i, hom (D.id i) = C.id (obj i)
  comp : ∀ {i j k} (u : D.Hom i j) (v : D.Hom j k), hom (D.comp u v) = C.comp (hom u) (hom v)

variable {K : Type} [Field K] {B C D : Small.{0}}

namespace Linear

def pull (F : SiteMap D C) (A : Linear K C) : Linear K D where
  space := {
    obj := fun i => A.space.obj (F.obj i)
    res := fun u => A.space.res (F.hom u)
    identity := fun i x => by rw [F.id]; exact A.space.identity _ x
    compose := fun u v x => by rw [F.comp]; exact A.space.compose _ _ x }
  group := fun i => A.group (F.obj i)
  action := fun i => A.action (F.obj i)
  add := fun u x y => A.add (F.hom u) x y
  scale := fun u a x => A.scale (F.hom u) a x

def Hom.pull (F : SiteMap D C) {X Y : Linear K C} (f : Hom X Y) :
    Hom (X.pull F) (Y.pull F) where
  app i := f.app (F.obj i)
  natural u x := f.natural (F.hom u) x

/-- Restriction is a functor, in particular it carries isomorphisms to isomorphisms. -/
def pullFunctor (F : SiteMap D C) : Linear K C ⥤ Linear K D where
  obj := Linear.pull F
  map f := Hom.pull F f
  map_id _ := Hom.ext fun _ _ => rfl
  map_comp _ _ := Hom.ext fun _ _ => rfl

/-- Two composites that agree have the same restriction. -/
theorem res_square (A : Linear K C) {i j k l : C.Obj} (u : C.Hom i j) (v : C.Hom j l)
    (u' : C.Hom i k) (v' : C.Hom k l) (h : C.comp u v = C.comp u' v') (x : A.space.obj l) :
    A.space.res u (A.space.res v x) = A.space.res u' (A.space.res v' x) :=
  (A.space.compose u v x).symm.trans
    ((congrArg (fun w => A.space.res w x) h).trans (A.space.compose u' v' x))

theorem res_cancel (A : Linear K C) {i j : C.Obj} (u : C.Hom i j) (v : C.Hom j i)
    (h : C.comp u v = C.id i) (x : A.space.obj i) : A.space.res u (A.space.res v x) = x :=
  (A.space.compose u v x).symm.trans
    ((congrArg (fun w => A.space.res w x) h).trans (A.space.identity i x))

/-- A natural family of invertible arrows between two functors. -/
structure SiteIso (F G : SiteMap D C) where
  go : ∀ i, C.Hom (F.obj i) (G.obj i)
  back : ∀ i, C.Hom (G.obj i) (F.obj i)
  go_back : ∀ i, C.comp (go i) (back i) = C.id _
  back_go : ∀ i, C.comp (back i) (go i) = C.id _
  natural : ∀ {i j} (u : D.Hom i j), C.comp (F.hom u) (go j) = C.comp (go i) (G.hom u)

theorem SiteIso.natural_back {F G : SiteMap D C} (t : SiteIso F G) {i j : D.Obj}
    (u : D.Hom i j) : C.comp (G.hom u) (t.back j) = C.comp (t.back i) (F.hom u) := by
  have h := congrArg (fun w => C.comp (t.back i) (C.comp w (t.back j))) (t.natural u)
  simp only [C.assoc, t.go_back, C.comp_id] at h
  rw [h, ← C.assoc, t.back_go, C.id_comp]

/-- Restriction along isomorphic functors gives isomorphic objects. -/
def pullIso {F G : SiteMap D C} (t : SiteIso F G) (A : Linear K C) : A.pull F ≅ A.pull G where
  hom := ⟨fun i => A.res (t.back i), fun {i j} u x =>
    A.res_square (t.back i) (F.hom u) (G.hom u) (t.back j) (t.natural_back u).symm x⟩
  inv := ⟨fun i => A.res (t.go i), fun {i j} u x =>
    A.res_square (t.go i) (G.hom u) (F.hom u) (t.go j) (t.natural u).symm x⟩
  hom_inv_id := Hom.ext fun i x => A.res_cancel (t.go i) (t.back i) (t.go_back i) x
  inv_hom_id := Hom.ext fun i x => A.res_cancel (t.back i) (t.go i) (t.back_go i) x

end Linear

/-- Composition of functors between sites. -/
def SiteMap.then (F : SiteMap B C) (G : SiteMap C D) : SiteMap B D where
  obj i := G.obj (F.obj i)
  hom u := G.hom (F.hom u)
  id i := by rw [F.id, G.id]
  comp u v := by rw [F.comp, G.comp]

theorem Linear.pull_then (F : SiteMap B C) (G : SiteMap C D) (A : Linear K D) :
    (A.pull G).pull F = A.pull (F.then G) := rfl

/-- The slice of a small category. Objects are arrows into `i`. -/
abbrev slice (C : Small.{0}) (i : C.Obj) : Small.{0} where
  Obj := Σ j, C.Hom j i
  Hom x y := { u : C.Hom x.1 y.1 // C.comp u y.2 = x.2 }
  id x := ⟨C.id _, C.id_comp _⟩
  comp u v := ⟨C.comp u.1 v.1, by rw [C.assoc, v.2, u.2]⟩
  id_comp u := Subtype.ext (C.id_comp _)
  comp_id u := Subtype.ext (C.comp_id _)
  assoc u v w := Subtype.ext (C.assoc _ _ _)

def forget (C : Small.{0}) (i : C.Obj) : SiteMap (slice C i) C where
  obj x := x.1
  hom u := u.1
  id _ := rfl
  comp _ _ := rfl

/-- Composition with an arrow `u : j ⟶ i` moves the slice over `j` to that over `i`. -/
def post {i j : C.Obj} (u : C.Hom j i) : SiteMap (slice C j) (slice C i) where
  obj x := ⟨x.1, C.comp x.2 u⟩
  hom v := ⟨v.1, by rw [← C.assoc, v.2]⟩
  id _ := rfl
  comp _ _ := rfl

namespace Linear

/-- The restriction of an object of the topos to the slice over a stage. -/
abbrev over (A : Linear K C) (i : C.Obj) : Linear K (slice C i) := A.pull (forget C i)

theorem over_post (A : Linear K C) {i j : C.Obj} (u : C.Hom j i) :
    (A.over i).pull (post u) = A.over j := rfl

/-- Isomorphism after restriction to the slice over every stage. Theorem
`iso_formula` identifies this with validity of the internal formula. -/
def LocallyIso (A B : Linear K C) : Prop := ∀ i, Nonempty (A.over i ≅ B.over i)

theorem locally_of_iso {A B : Linear K C} (d : A ≅ B) : A.LocallyIso B :=
  fun i => ⟨(pullFunctor (forget C i)).mapIso d⟩

end Linear
end
end ToposProof.Representations
