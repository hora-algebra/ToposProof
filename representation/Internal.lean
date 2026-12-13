import representation.Interpretation
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms

/-! Recover the fibrewise vector spaces from a model of the 19 formulas.
The only fixed data in this direction are the base and its constant field. -/
namespace ToposProof.Representations
open Presheaf Base Model VectorSyntax
noncomputable section

structure Internal (K : Type) [Field K] (C : Small.{0}) where
  symbols : Operations K C
  valid : Satisfies symbols.ops laws

variable {K : Type} [Field K] {C : Small.{0}}

def Linear.internal (A : Linear K C) : Internal K C :=
  ⟨A.symbols, A.theoryModel.laws⟩

namespace Internal
variable (A : Internal K C)

theorem equations : A.symbols.ModuleLaws := A.symbols.laws_iff.mp A.valid

abbrev space : Presheaf C := A.symbols.space

abbrev group (i : C.Obj) : AddCommGroup (A.space.obj i) :=
  letI : Add (A.space.obj i) := ⟨A.symbols.add⟩
  letI : Neg (A.space.obj i) := ⟨A.symbols.negation⟩
  letI : Zero (A.space.obj i) := ⟨A.symbols.z i⟩
  letI : AddGroup (A.space.obj i) :=
    { AddGroup.ofLeftAxioms (A.equations.v_assoc i) (A.equations.v_zero i)
        (A.equations.v_neg i) with
      sub := A.symbols.sub
      sub_eq_add_neg := A.equations.v_sub i }
  { add_comm := A.equations.v_comm i }

attribute [local instance] group

abbrev action (i : C.Obj) : Module K (A.space.obj i) :=
  letI : SMul K (A.space.obj i) := ⟨A.symbols.scale⟩
  Module.ofMinimalAxioms (A.equations.scale_sum i) (A.equations.sum_scale i)
    (A.equations.action i) (A.equations.unit i)

attribute [local instance] action

def fibres : Linear K C where
  space := A.space
  group := A.group
  action := A.action
  add u x y := (A.symbols.plus.natural u (x, y)).symm
  scale u a x := (A.symbols.smul.natural u (a, x)).symm

theorem recover : A.fibres.symbols = A.symbols := by
  cases A with
  | mk s h =>
    cases s
    rfl

/-- An internal linear morphism is an arrow commuting with both operations.
Writing these equalities stagewise is extensional by Map.ext. -/
structure Hom (A B : Internal K C) where
  map : Map A.space B.space
  add : ∀ i (x y : A.space.obj i),
    map.app (A.symbols.add x y) = B.symbols.add (map.app x) (map.app y)
  scale : ∀ i (a : K) (x : A.space.obj i),
    map.app (A.symbols.scale a x) = B.symbols.scale a (map.app x)

variable {A B : Internal K C}

def Hom.fibres (f : Hom A B) : Linear.Hom A.fibres B.fibres where
  app i := {
    toFun := f.map.app
    map_add' := f.add i
    map_smul' := f.scale i }
  natural := f.map.natural

theorem Hom.ext {f g : Hom A B}
    (h : ∀ i (x : A.space.obj i), f.map.app x = g.map.app x) : f = g := by
  cases f
  cases g
  congr
  exact Map.ext h

end Internal

def Linear.Hom.internal {X Y : Linear K C} (f : Hom X Y) :
    Internal.Hom X.internal Y.internal where
  map := f.map
  add i := map_add (f.app i)
  scale i := map_smul (f.app i)

#print axioms Internal.fibres
#print axioms Internal.recover
end
end ToposProof.Representations
