import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import metatheory.Summands
import metatheory.Classifier

/-! Vector spaces over a constant field in a presheaf category.
Operations are computed at each stage. Every restriction is linear. -/
namespace ToposProof.Representations
open Presheaf Splitting Base
noncomputable section

structure Linear (K : Type) [Field K] (C : Small.{0}) where
  space : Presheaf C
  [group : ∀ i, AddCommGroup (space.obj i)]
  [action : ∀ i, Module K (space.obj i)]
  add : ∀ {i j} (u : C.Hom i j) (x y : space.obj j),
    space.res u (x + y) = space.res u x + space.res u y
  scale : ∀ {i j} (u : C.Hom i j) (a : K) (x : space.obj j),
    space.res u (a • x) = a • space.res u x

namespace Linear
attribute [instance] group action
variable {K : Type} [Field K] {C : Small.{0}} {i j k : C.Obj}
  (A B : Linear K C)

def res (u : C.Hom i j) : A.space.obj j →ₗ[K] A.space.obj i where
  toFun := A.space.res u
  map_add' := A.add u
  map_smul' := A.scale u

theorem restrict_comp (u : C.Hom i j) (v : C.Hom j k) :
    A.res (C.comp u v) = (A.res u).comp (A.res v) :=
  LinearMap.ext fun x => A.space.compose u v x

theorem restrict_id (i : C.Obj) : A.res (C.id i) = LinearMap.id :=
  LinearMap.ext fun x => A.space.identity _ x

structure Hom where
  app : ∀ i, A.space.obj i →ₗ[K] B.space.obj i
  natural : ∀ {i j} (u : C.Hom i j) (x : A.space.obj j),
    app i (A.space.res u x) = B.space.res u (app j x)

def constant (C : Small.{0}) (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Linear K C where
  space := Presheaf.const C V
  group := fun _ => inferInstanceAs (AddCommGroup V)
  action := fun _ => inferInstanceAs (Module K V)
  add := fun _ _ _ => rfl
  scale := fun _ _ _ => rfl

def zero : Map (const C PUnit) A.space where
  app _ := 0
  natural u _ := (map_zero (A.res u)).symm

def plus : Map (prod A.space A.space) A.space where
  app p := p.1 + p.2
  natural u p := (A.add u p.1 p.2).symm

def minus : Map (prod A.space A.space) A.space where
  app p := p.1 - p.2
  natural u p := (map_sub (A.res u) p.1 p.2).symm

def negative : Map A.space A.space where
  app x := -x
  natural u x := (map_neg (A.res u) x).symm

def smul : Map (prod (const C K) A.space) A.space where
  app {i} p := @SMul.smul K (A.space.obj i) _ p.1 p.2
  natural u p := (A.scale u p.1 p.2).symm

def arithmetic : Arithmetic (category C) A.space where
  z := A.zero
  add := A.plus
  sub := A.minus
  zero_add x := Map.ext fun _ y => zero_add (x.app y)
  sub_self x := Map.ext fun _ y => sub_self (x.app y)
  sub_add x y := Map.ext fun _ z => sub_add_cancel (x.app z) (y.app z)
  add_sub x y := Map.ext fun _ z => add_sub_cancel_right (x.app z) (y.app z)

variable {A B}

def Hom.map (f : Hom A B) : Map A.space B.space where
  app := fun {i} x => f.app i x
  natural := f.natural

def Hom.projection (f : Hom A A) (e : ∀ i x, f.app i (f.app i x) = f.app i x) :
    Projection A.arithmetic where
  e := f.map
  add x y := Map.ext fun i z => map_add (f.app i) (x.app z) (y.app z)
  sub x y := Map.ext fun i z => map_sub (f.app i) (x.app z) (y.app z)
  idem := Map.ext e

theorem Hom.splitting (f : Hom A A) (e : ∀ i x, f.app i (f.app i x) = f.app i x) :
    let p := f.projection e
    ∃ split : Map A.space p.summands,
      comp split p.left = comp ((category C).pair (ident A.space) f.map) A.minus ∧
      comp split p.right = f.map ∧
      comp split p.sum = ident A.space ∧ comp p.sum split = ident p.summands :=
  (f.projection e).decomposition

#print axioms Hom.splitting
end Linear
end
end ToposProof.Representations
