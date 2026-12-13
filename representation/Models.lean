import representation.Internal
import Mathlib.RepresentationTheory.Basic
import Mathlib.CategoryTheory.PathCategory.Basic

/-! Three specializations of a single TPW proof. Covariant left group
actions are presheaves on the opposite delooping. A presheaf on Paths Q
has a linear map from the target of each generating edge to its source. -/
namespace ToposProof.Representations
open Presheaf Base
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {X : Linear K C}

namespace Linear.Hom

def HasSplit (f : Hom X X) (e : ∀ i x, f.app i (f.app i x) = f.app i x) : Prop :=
  let p := f.projection e
  ∃ split : Map X.space p.summands,
    Presheaf.comp split p.left = Presheaf.comp ((category C).pair (ident X.space) f.map) X.minus ∧
    Presheaf.comp split p.right = f.map ∧
    Presheaf.comp split p.sum = ident X.space ∧ Presheaf.comp p.sum split = ident p.summands

theorem natural_parts (f : Hom X X) {i j : C.Obj} (u : C.Hom i j) (x : X.space.obj j) :
    X.res u (x - f.app j x) = X.res u x - f.app i (X.res u x) ∧
    X.res u (f.app j x) = f.app i (X.res u x) := by
  have h : X.res u (f.app j x) = f.app i (X.res u x) := (f.natural u x).symm
  exact ⟨by rw [map_sub, h], h⟩

end Linear.Hom

abbrev pointSite : Small.{0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

section SetModel
variable {V : Type} [AddCommGroup V] [Module K V]

def onSet (f : V →ₗ[K] V) :
    Linear.Hom (Linear.constant pointSite K V) (Linear.constant pointSite K V) where
  app _ := f
  natural _ _ := rfl

theorem set_split (f : V →ₗ[K] V) (e : ∀ v, f (f v) = f v) :
    (onSet f).HasSplit (fun _ => e) := (onSet f).splitting _

end SetModel

section GroupModel

-- An arrow g followed by h is g*h. Contravariance thus gives
-- res(g*h) = res(g) ∘ res(h), the left action convention.
abbrev groupSite (G : Type) [Group G] : Small.{0} where
  Obj := Unit
  Hom _ _ := G
  id _ := 1
  comp g h := g * h
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V)

def groupObject (ρ : Representation K G V) : Linear K (groupSite G) where
  space := {
    obj := fun _ => V
    res := fun g => ρ g
    identity := fun _ x => by rw [map_one]; rfl
    compose := fun g h x => by rw [map_mul]; rfl }
  group := fun _ => (inferInstance : AddCommGroup V)
  action := fun _ => (inferInstance : Module K V)
  add := fun g x y => map_add (ρ g) x y
  scale := fun g a x => map_smul (ρ g) a x

def onGroup (f : V →ₗ[K] V) (hf : ∀ g x, f (ρ g x) = ρ g (f x)) :
    Linear.Hom (groupObject ρ) (groupObject ρ) where
  app _ := f
  natural g x := hf g x

theorem group_split (f : V →ₗ[K] V) (hf : ∀ g x, f (ρ g x) = ρ g (f x))
    (e : ∀ x, f (f x) = f x) :
    (onGroup ρ f hf).HasSplit (fun _ => e) :=
  (onGroup ρ f hf).splitting _

end GroupModel

abbrev pathSite (Q : Type) [Quiver.{0} Q] : Small.{0} where
  Obj := Q
  Hom := Quiver.Path
  id _ := .nil
  comp := Quiver.Path.comp
  id_comp := Quiver.Path.nil_comp
  comp_id := Quiver.Path.comp_nil
  assoc := Quiver.Path.comp_assoc

structure OppRep (K Q : Type) [Field K] [Quiver.{0} Q] where
  V : Q → Type
  [group : ∀ i, AddCommGroup (V i)]
  [action : ∀ i, Module K (V i)]
  arrow : ∀ {i j : Q}, (i ⟶ j) → (V j →ₗ[K] V i)

namespace OppRep
attribute [instance] group action
variable {Q : Type} [Quiver.{0} Q] (R S : OppRep K Q)

def restrict : {i j : Q} → Quiver.Path i j → (R.V j →ₗ[K] R.V i)
  | _, _, .nil => LinearMap.id
  | _, _, .cons p a => (restrict p).comp (R.arrow a)

theorem restrict_comp {i j k : Q} (p : Quiver.Path i j) (q : Quiver.Path j k) (x : R.V k) :
    R.restrict (p.comp q) x = R.restrict p (R.restrict q x) := by
  induction q with
  | nil => simp only [Quiver.Path.comp_nil, restrict, LinearMap.id_apply]
  | cons q a ih => simp only [Quiver.Path.comp_cons, restrict, LinearMap.comp_apply, ih]

def object : Linear K (pathSite Q) where
  space := {
    obj := R.V
    res := fun p => R.restrict p
    identity := fun i x => by change R.restrict (.nil : Quiver.Path i i) x = x; simp [restrict]
    compose := R.restrict_comp }
  group := R.group
  action := R.action
  add p x y := map_add (R.restrict p) x y
  scale p a x := map_smul (R.restrict p) a x

structure Hom where
  app : ∀ i, R.V i →ₗ[K] S.V i
  commute : ∀ {i j : Q} (a : i ⟶ j) (x : R.V j),
    app i (R.arrow a x) = S.arrow a (app j x)

variable {R S}

theorem Hom.path (f : Hom R S) {i j} (p : Quiver.Path i j) (x : R.V j) :
    f.app i (R.restrict p x) = S.restrict p (f.app j x) := by
  induction p with
  | nil => simp only [restrict, LinearMap.id_apply]
  | cons p a ih =>
    simp only [restrict, LinearMap.comp_apply, ih, f.commute]

def Hom.transform (f : Hom R S) : Linear.Hom R.object S.object where
  app := f.app
  natural := f.path

theorem path_split (f : Hom R R) (e : ∀ i x, f.app i (f.app i x) = f.app i x) :
    f.transform.HasSplit e := f.transform.splitting e

end OppRep

#print axioms set_split
#print axioms group_split
#print axioms OppRep.path_split
#print axioms OppRep.Hom.path
end
end ToposProof.Representations
