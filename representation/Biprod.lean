import representation.QuiverEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.LinearAlgebra.Prod

/-! Vertexwise direct sums as categorical biproducts, with both
universal properties. This lets us use mathlib's Indecomposable. -/
namespace ToposProof.Representations.OppRep
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q]
variable {A B D : OppRep K Q}

instance : HasZeroMorphisms (OppRep K Q) where
  zero _ B := ⟨⟨fun _ => 0, fun a _ => (map_zero (B.arrow a)).symm⟩⟩
  comp_zero _ _ := Hom.ext fun _ _ => rfl
  zero_comp _ {_ _} f := Hom.ext fun i _ => map_zero (f.app i)

theorem Hom.at_eq {f g : A ⟶ B} (h : f = g) (i : Q) (x : A.V i) :
    f.app i x = g.app i x := congrArg (fun v => v.app i x) h

theorem zero_iff (A : OppRep K Q) : IsZero A ↔ ∀ i (x : A.V i), x = 0 :=
  (IsZero.iff_id_eq_zero A).trans ⟨fun h => Hom.at_eq h, fun h => Hom.ext fun i x => h i x⟩

def direct (A B : OppRep K Q) : OppRep K Q where
  V i := A.V i × B.V i
  arrow a := (A.arrow a).prodMap (B.arrow a)

def bicone (A B : OppRep K Q) : BinaryBicone A B where
  pt := direct A B
  fst := ⟨fun _ => LinearMap.fst K _ _, fun _ _ => rfl⟩
  snd := ⟨fun _ => LinearMap.snd K _ _, fun _ _ => rfl⟩
  inl := ⟨fun _ => LinearMap.inl K _ _, fun a _ => Prod.ext rfl (map_zero (B.arrow a)).symm⟩
  inr := ⟨fun _ => LinearMap.inr K _ _, fun a _ => Prod.ext (map_zero (A.arrow a)).symm rfl⟩
  inl_fst := Hom.ext fun _ _ => rfl
  inl_snd := Hom.ext fun _ _ => rfl
  inr_fst := Hom.ext fun _ _ => rfl
  inr_snd := Hom.ext fun _ _ => rfl

def pair (f : D ⟶ A) (g : D ⟶ B) : D ⟶ direct A B where
  app i := (f.app i).prod (g.app i)
  commute a x := Prod.ext (f.commute a x) (g.commute a x)

def copair (f : A ⟶ D) (g : B ⟶ D) : direct A B ⟶ D where
  app i := (f.app i).coprod (g.app i)
  commute {i j} a x := by
    change f.app i (A.arrow a x.1) + g.app i (B.arrow a x.2) =
      D.arrow a (f.app j x.1 + g.app j x.2)
    rw [f.commute, g.commute, map_add]

def bilimit (A B : OppRep K Q) : (bicone A B).IsBilimit where
  isLimit := BinaryFan.isLimitMk (fun s => pair s.fst s.snd)
    (fun _ => Hom.ext fun _ _ => rfl) (fun _ => Hom.ext fun _ _ => rfl)
    (fun _ _ h k => Hom.ext fun i x => Prod.ext (Hom.at_eq h i x) (Hom.at_eq k i x))
  isColimit := BinaryCofan.isColimitMk (fun s => copair s.inl s.inr)
    (fun s => Hom.ext fun i x => (congrArg (s.inl.app i x + ·) (map_zero (s.inr.app i))).trans
      (add_zero _))
    (fun s => Hom.ext fun i x => (congrArg (· + s.inr.app i x) (map_zero (s.inl.app i))).trans
      (zero_add _))
    (by
      intro s m h k
      apply Hom.ext
      rintro i ⟨x,y⟩
      have sum : ((x,0) : A.V i × B.V i) + (0,y) = (x,y) :=
        Prod.ext (add_zero x) (zero_add y)
      exact ((congrArg (m.app i) sum).symm.trans (map_add (m.app i) _ _)).trans
        (congrArg₂ (· + ·) (Hom.at_eq h i x) (Hom.at_eq k i y)))

instance : HasBinaryBiproducts (OppRep K Q) where
  has_binary_biproduct A B := HasBinaryBiproduct.mk ⟨_, bilimit A B⟩

def directIso (A B : OppRep K Q) : direct A B ≅ A ⊞ B :=
  (bilimit A B).isLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit A B)

#print axioms directIso
end
end ToposProof.Representations.OppRep
