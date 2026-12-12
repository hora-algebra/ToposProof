import GR.Rectangle
import Mathlib.Algebra.DualNumber

/-!
# The universal pair of infinitesimal sides

Adjoin two independent square-zero parameters to the *parameter* algebra,
keeping the target and the connection fixed. In particular the proof
does not divide by a nilpotent or assume that its annihilator is small.
-/

namespace GR.Curve
open TrivSqZeroExt
open scoped DualNumber

variable {A I B : Type*} [CommRing A] [CommRing B] [Fintype I]
variable {d : I → A → A} (p q : Curve d B) (Γ : I → I → I → A)

def extend : Curve d B[ε] where
  pull := (inlHom B B).comp p.pull
  v i := inl (p.v i)
  dt := {
    toFun x := (p.dt x.fst, p.dt x.snd)
    map_zero' := TrivSqZeroExt.ext (map_zero p.dt) (map_zero p.dt)
    map_add' _ _ := TrivSqZeroExt.ext (map_add p.dt _ _) (map_add p.dt _ _) }
  prod x y := TrivSqZeroExt.ext (p.prod _ _) (by
    change p.dt (x.fst*y.snd + x.snd*y.fst) =
      p.dt x.fst*y.snd + p.dt x.snd*y.fst + (x.fst*p.dt y.snd + x.snd*p.dt y.fst)
    rw [map_add, p.prod, p.prod]
    ring)
  chain f := by
    apply TrivSqZeroExt.ext
    · rw [fst_sum]
      exact p.chain f
    · rw [snd_sum]
      change p.dt 0 = ∑ i, (p.pull (d i f) * 0 + 0 * p.v i)
      simp

variable {p q}

theorem Surface.extend (s : Surface p q) : Surface p.extend q.extend where
  same := congrArg ((inlHom B B).comp) s.same
  comm _ := TrivSqZeroExt.ext (s.comm _) (s.comm _)
  mixed i := TrivSqZeroExt.ext (s.mixed i) (by
    change p.dt 0 = q.dt 0
    simp)

def side₁ (B : Type*) [CommRing B] : B[ε][ε] := inl (ε : B[ε])
def side₂ (B : Type*) [CommRing B] : B[ε][ε] := ε

variable (p) in
theorem dt_eps : p.extend.dt (ε : B[ε]) = 0 :=
  TrivSqZeroExt.ext (map_zero _) p.dt_one

variable (p) in
theorem dt_inner : p.extend.extend.dt (side₁ B) = 0 :=
  TrivSqZeroExt.ext p.dt_eps (map_zero _)

theorem Surface.generic (s : Surface p q) :
    Square p.extend.extend q.extend.extend (side₁ B) (side₂ B) where
  toSurface := s.extend.extend
  tt := by
    change inl (ε : B[ε]) * inl (ε : B[ε]) = (0 : B[ε][ε])
    rw [← inl_mul, DualNumber.eps_mul_eps, inl_zero]
  uu := DualNumber.eps_mul_eps
  pt := p.dt_inner
  pu := p.extend.dt_eps
  qt := q.dt_inner
  qu := q.extend.dt_eps

theorem mixed_coeff (x : B[ε][ε]) : (side₁ B * side₂ B * x).snd.snd = x.fst.fst := by
  simp only [side₁, side₂, DualNumber.snd_mul, fst_mul, fst_inl, snd_inl,
    DualNumber.snd_eps, DualNumber.fst_eps, zero_mul, mul_zero, mul_one, one_mul, zero_add, add_zero]

/-- The coefficient extracted from actual transport around the generic square. -/
def readLoop (p q : Curve d B) (w : I → B) (a : I) : B :=
  (p.extend.extend.circuit q.extend.extend Γ (side₁ B) (side₂ B)
    (fun b => inl (inl (w b))) a).snd.snd

theorem readLoop_eq (s : Surface p q) (w : I → B) (a : I) :
    readLoop Γ p q w a =
      ∑ b, (∑ i, ∑ j, p.pull (curvature d Γ a b i j) * p.v i * q.v j) * w b := by
  unfold readLoop
  rw [holonomy Γ s.generic, snd_add, snd_add, mixed_coeff, snd_inl, snd_zero, zero_add]
  simp only [fst_sum, fst_mul, fst_inl]
  rfl

theorem extend_along (p : Curve d B) (w : I → B) (a : I) :
    (p.extend.along Γ (fun b => inl (w b)) a).fst = p.along Γ w a := by
  simp only [along, coeff, fst_add, fst_sum, fst_mul, fst_inl]
  rfl

theorem parallel_iff (p : Curve d B) (w : I → B) :
    p.extend.back Γ ε (fun b => inl (w b)) = (fun b => inl (w b)) ↔
    ∀ a, p.along Γ w a = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro a
  rw [back, TrivSqZeroExt.ext_iff]
  simp only [fst_add, snd_add, fst_mul, DualNumber.snd_mul, DualNumber.fst_eps,
    DualNumber.snd_eps, snd_inl, zero_mul, zero_add, one_mul, add_zero, extend_along, true_and]

theorem geodesic_iff (p : Curve d B) :
    p.Geodesic Γ ↔ p.extend.back Γ ε (fun b => inl (p.v b)) = (fun b => inl (p.v b)) := by
  rw [parallel_iff, along_self]
  rfl

end GR.Curve
