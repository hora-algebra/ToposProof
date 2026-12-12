import GR.TaylorStage

/-!
# Universal property of the generic infinitesimal in smooth contexts

A smooth arrow out of a dual extension is exactly an arrow on the original
stage together with any square-zero scalar at the target stage. This is a
statement at all generalized points, including non-reduced stages.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth TrivSqZeroExt
open scoped DualNumber Classical

variable {A B C : Stage} {I : Type} [Fintype I] {U : Domain I}

def Inf (A : Stage) := {t : A.ring // t*t = 0}

def Inf.map (φ : Arrow A B) (t : Inf A) : Inf B :=
  ⟨φ.hom t.val, by rw [← map_mul, t.property, map_zero]⟩

def genericInf (A : Stage) : Inf A.tangent := ⟨ε, DualNumber.eps_mul_eps⟩

def includeBase (A : Stage) : Arrow A A.tangent where
  hom := inlHom A.ring A.ring
  real _ := rfl
  faces p hp := by
    obtain ⟨q,hq,rfl⟩ := hp
    exact hq
  natural {I} _ {U} {x} hx f := by
    apply TrivSqZeroExt.ext
    · rfl
    · change (0 : A.ring) = Stage.velocity (A:=A) (x:=fun i => inl (x i)) (Stage.over hx) f
      simp [Stage.velocity]

def reduceBase (A : Stage) : Arrow A.tangent A where
  hom := A.forget
  real _ := rfl
  faces p hp := ⟨p,hp,rfl⟩
  natural _ _ := rfl

namespace Arrow
variable (φ : Arrow A B) (t : Inf B)

def evaluateRing : A.tangent.ring →+* B.ring where
  toFun z := φ.hom z.fst + t.val * φ.hom z.snd
  map_zero' := by change φ.hom 0 + t.val * φ.hom 0 = 0; simp
  map_one' := by change φ.hom 1 + t.val * φ.hom 0 = 1; simp
  map_add' x y := by
    change φ.hom (x.fst+y.fst) + t.val * φ.hom (x.snd+y.snd) = _
    rw [map_add, map_add]
    ring
  map_mul' x y := by
    change φ.hom (x.fst*y.fst) + t.val * φ.hom (x.fst*y.snd + x.snd*y.fst) = _
    rw [map_add, map_mul, map_mul, map_mul]
    calc
      _ = (φ.hom x.fst + t.val * φ.hom x.snd) * (φ.hom y.fst + t.val * φ.hom y.snd) -
          t.val * t.val * (φ.hom x.snd * φ.hom y.snd) := by ring
      _ = _ := by rw [t.property, zero_mul, sub_zero]

theorem evaluate_inl (x : A.ring) : φ.evaluateRing t (inl x) = φ.hom x := by
  change φ.hom x + t.val * φ.hom 0 = _
  simp

theorem evaluate_faces : A.tangent.Reduction B.toBase (φ.evaluateRing t) := by
  intro p hp
  have z : p t.val = 0 := mul_self_eq_zero.mp (by rw [← map_mul, t.property, map_zero])
  refine ⟨p.comp φ.hom, φ.faces p hp, RingHom.ext fun x => ?_⟩
  change p (φ.hom x.fst) = p (φ.hom x.fst + t.val * φ.hom x.snd)
  rw [map_add, map_mul, z, zero_mul, add_zero]

def evaluate : Arrow A.tangent B where
  hom := φ.evaluateRing t
  real r := (φ.evaluate_inl t (A.scalar r)).trans (φ.real r)
  faces := φ.evaluate_faces t
  natural {I} _ {U} {x} hx f := by
    let h := (Stage.foot hx).map φ.faces
    have e := B.taylor h t.val t.property (fun i => φ.hom (x i).snd) f
    change φ.hom (A.act (Stage.foot hx) f) + t.val * φ.hom (Stage.velocity hx f) =
      B.act (h.move t.property (fun i => φ.hom (x i).snd)) f
    rw [e]
    simp only [Stage.velocity, map_sum, map_mul, φ.natural]

theorem evaluate_eps : (φ.evaluate t).hom ε = t.val := by
  change φ.hom 0 + t.val * φ.hom 1 = _
  simp

theorem evaluate_base : (φ.evaluate t).comp (includeBase A) = φ :=
  ext (φ.evaluate_inl t)

theorem eta (ψ : Arrow A.tangent B) :
    (ψ.comp (includeBase A)).evaluate (Inf.map ψ (genericInf A)) = ψ := by
  apply ext
  intro z
  change ψ.hom (inl z.fst) + ψ.hom ε * ψ.hom (inl z.snd) = ψ.hom z
  rw [← map_mul, ← map_add]
  exact congrArg ψ.hom (TrivSqZeroExt.ext (by simp) (by simp))

def split (A B : Stage) : Arrow A.tangent B ≃ Arrow A B × Inf B where
  toFun ψ := (ψ.comp (includeBase A), Inf.map ψ (genericInf A))
  invFun pair := pair.1.evaluate pair.2
  left_inv := eta
  right_inv _ := Prod.ext (evaluate_base _ _) (Subtype.ext (evaluate_eps _ _))

def tangent : Arrow A.tangent B.tangent :=
  ((includeBase B).comp φ).evaluate (genericInf B)

theorem tangent_apply (z : A.ring[ε]) : φ.tangent.hom z = (φ.hom z.fst, φ.hom z.snd) := by
  change inl (φ.hom z.fst) + (ε : B.ring[ε]) * inl (φ.hom z.snd) = _
  apply TrivSqZeroExt.ext <;> simp

theorem tangent_id (A : Stage) : (id A).tangent = id A.tangent := by
  apply ext
  intro x
  rw [tangent_apply]
  rfl

theorem tangent_comp (ψ : Arrow B C) :
    (ψ.comp φ).tangent = ψ.tangent.comp φ.tangent := by
  apply ext
  intro x
  rw [tangent_apply]
  change _ = ψ.tangent.hom (φ.tangent.hom x)
  rw [tangent_apply, tangent_apply]
  rfl

end Arrow
end GR.Synthetic
