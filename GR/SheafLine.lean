import GR.SampledSheaf
import Mathlib.Algebra.Ring.TransferInstance

/-!
# A smooth line sheaf and its infinitesimal subobject

The scalar algebra on a general context is a compatible family of
formal coefficients. On any formal context it recovers the original
algebra by an explicit ring isomorphism. Squaring to zero is also
determined coefficientwise.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
variable {A B : Stage}

def coherent (A : Stage) : Subring ((T : Test) → Arrow A T.alg → T.alg.ring) where
  carrier := {z | ∀ (T W : Test) (φ : Arrow A T.alg) (ψ : Arrow T.alg W.alg),
    ψ.hom (z T φ) = z W (ψ.comp φ)}
  zero_mem' := fun _ _ _ ψ => map_zero ψ.hom
  one_mem' := fun _ _ _ ψ => map_one ψ.hom
  add_mem' {_ _} h k := fun T W φ ψ =>
    (map_add ψ.hom _ _).trans (congrArg₂ (·+·) (h T W φ ψ) (k T W φ ψ))
  mul_mem' {_ _} h k := fun T W φ ψ =>
    (map_mul ψ.hom _ _).trans (congrArg₂ (·*·) (h T W φ ψ) (k T W φ ψ))
  neg_mem' {_} h := fun T W φ ψ => (map_neg ψ.hom _).trans (congrArg Neg.neg (h T W φ ψ))

def compatibleValues (A : Stage) : Sample Line A ≃ ↥(coherent A) where
  toFun x := ⟨x.val,x.natural⟩
  invFun z := ⟨z.val,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (A : Stage) : CommRing (Sample Line A) := (compatibleValues A).commRing

abbrev R := sampled Line
abbrev Delta := sampled D

def read (T : Test) (φ : Arrow A T.alg) : R.obj A →+* T.alg.ring where
  toFun x := x.val T φ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def subst (φ : Arrow A B) : R.obj A →+* R.obj B where
  toFun := R.map φ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def constants (A : Stage) : A.ring →+* R.obj A where
  toFun := (sample Line).app
  map_zero' := Sample.ext fun _ φ => map_zero φ.hom
  map_one' := Sample.ext fun _ φ => map_one φ.hom
  map_add' _ _ := Sample.ext fun _ φ => map_add φ.hom _ _
  map_mul' _ _ := Sample.ext fun _ φ => map_mul φ.hom _ _

theorem at_test (x : R.obj A) (T : Test) (φ : Arrow A T.alg) :
    subst φ x = constants T.alg (read T φ x) :=
  Sample.ext fun W ψ => (x.natural T W φ ψ).symm

def exactRing (T : Test) : T.alg.ring ≃+* R.obj T.alg where
  toEquiv := exactTest Line T
  map_add' := map_add (constants _)
  map_mul' := map_mul (constants _)

def forget : Morph Delta R :=
  sampledMap ⟨fun d => d.val,fun _ _ => rfl⟩

theorem square (x : Delta.obj A) : forget.app x * forget.app x = 0 :=
  Sample.ext fun T φ => (x.val T φ).property

def infinitesimal (A : Stage) : Delta.obj A ≃ {x : R.obj A // x*x = 0} where
  toFun x := ⟨forget.app x,square x⟩
  invFun x := {
    val T φ := ⟨read T φ x.val,by rw [← map_mul,x.property,map_zero]⟩
    natural T W φ ψ := Subtype.ext (x.val.natural T W φ ψ) }
  left_inv _ := rfl
  right_inv _ := rfl

theorem gluing_D : Gluing D := by
  intro T V k mem z hz
  have eq (x y : Point T.dom) :=
    congrArg (fun s => s.val) (hz x y)
  obtain ⟨f,hf,u⟩ := gluing_line T V k mem (fun x => (z x).val) eq
  have e (x : Point T.dom) : (T.res (k x)).hom f = (z x).val := hf x
  have nil : f * f = (0 : T.alg.ring) := by
    apply gluing_line.local_eq T
    intro x
    refine ⟨V x,k x,mem x,?_⟩
    change (T.res (k x)).hom (f*f) = (T.res (k x)).hom 0
    rw [map_mul,e,(z x).property,map_zero]
  exact ⟨⟨f,nil⟩,fun x => Subtype.ext (hf x),fun t ht =>
    Subtype.ext (u t.val fun x => congrArg Subtype.val (ht x))⟩

theorem delta_sheaf : IsSheaf Delta := gluing_D.sheaf

end GR.Synthetic.Formal
