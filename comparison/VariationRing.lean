import comparison.RelativeEquation

/-! Scalar fields on a sheaf form a ring, with operations computed at
every stage. The vertical partial derivatives of a relative field are
characterized by the expansion along an infinitesimal spacetime step. -/
namespace ToposProof.Gravity.Relative
open GR.Synthetic GR.Synthetic.Formal Base Model Four Coordinates Koszul
noncomputable section
variable {X Y : Sheaf} {A : Stage}

variable {S : Space.{1}}

def both (f g : Morph S line.space) : Morph S (pairSheaf line line).space :=
  ⟨fun x => (f.app x, g.app x), fun u x => Prod.ext (f.natural u x) (g.natural u x)⟩

instance : Zero (Morph S line.space) := ⟨zero.comp ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩⟩
instance : One (Morph S line.space) := ⟨unit.comp ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩⟩
instance : Add (Morph S line.space) := ⟨fun f g => plus.comp (both f g)⟩
instance : Mul (Morph S line.space) := ⟨fun f g => times.comp (both f g)⟩
instance : Neg (Morph S line.space) := ⟨negate.comp⟩

instance scalars (S : Space.{1}) : CommRing (Morph S line.space) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := Morph.ext fun _ _ => add_assoc _ _ _
  zero_add _ := Morph.ext fun _ _ => zero_add _
  add_zero _ := Morph.ext fun _ _ => add_zero _
  add_comm _ _ := Morph.ext fun _ _ => add_comm _ _
  neg_add_cancel _ := Morph.ext fun _ _ => neg_add_cancel _
  mul_assoc _ _ _ := Morph.ext fun _ _ => mul_assoc _ _ _
  one_mul _ := Morph.ext fun _ _ => one_mul _
  mul_one _ := Morph.ext fun _ _ => mul_one _
  mul_comm _ _ := Morph.ext fun _ _ => mul_comm _ _
  left_distrib _ _ _ := Morph.ext fun _ _ => mul_add _ _ _
  right_distrib _ _ _ := Morph.ext fun _ _ => add_mul _ _ _
  zero_mul _ := Morph.ext fun _ _ => zero_mul _
  mul_zero _ := Morph.ext fun _ _ => mul_zero _

/-- Evaluation at a generalized point. -/
def evalAt (x : X.space.obj A) : Hom X line →+* R.obj A where
  toFun f := f.app x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Restriction along a map of sheaves. -/
def restrictBy (s : Hom Y X) : Hom X line →+* Hom Y line where
  toFun f := f.comp s
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem scalar_ext {f g : Hom X line}
    (h : ∀ (A : Stage) (x : X.space.obj A), evalAt x f = evalAt x g) : f = g :=
  Morph.ext fun A x => h A x

/-- The constant one half. -/
def halfOn (X : Sheaf) : Hom X line := half.comp (E.bang X)

theorem half_twice (X : Sheaf) : halfOn X + halfOn X = 1 :=
  Morph.ext fun _ x => real_halves ((E.bang X).app x)

/-- Partial derivatives along spacetime. The expansion is tested at every
generalized point, velocity and first-order parameter. -/
structure Slopes (X : Sheaf) where
  d : K → Hom (World X) line → Hom (World X) line
  law : ∀ (f : Hom (World X) line) {Y : Sheaf} (p : Hom Y (World X)) (u : Hom Y V)
    (h : Hom Y delta) {A : Stage} (y : Y.space.obj A),
    f.app ((step p u h).app y) = f.app (p.app y) +
      inc.app (h.app y) * ∑ i : K, (Coordinates.read u i).app y * (d i f).app (p.app y)

/-- The KL law leaves no choice of partial derivatives. -/
theorem Slopes.unique (a b : Slopes X) : a.d = b.d := by
  funext i f
  have key : a.d i f - b.d i f = 0 := by
    apply Gravity.Scalar.cancel
    intro Y s v
    apply Morph.ext
    intro A y
    have k := (a.law f s (axis Y i) v y).symm.trans (b.law f s (axis Y i) v y)
    simp only [axis_entry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at k
    have k' := add_left_cancel k
    change inc.app (v.app y) * evalAt (s.app y) (a.d i f - b.d i f) = 0
    rw [map_sub, mul_sub]
    exact sub_eq_zero.mpr k'
  exact sub_eq_zero.mp key

#print axioms Slopes.unique
end
end ToposProof.Gravity.Relative
