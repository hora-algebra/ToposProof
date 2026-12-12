import GR.ChartStage

/-!
# Prolongation of smooth operations to dual numbers

The domain condition tests only the footpoint. The operation on a tangent
tuple is forced by the first derivative. We check the ring laws and all
smooth substitutions including maps between different dimensions.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth TrivSqZeroExt
open scoped DualNumber Classical

variable {I J : Type} [Fintype I] [Fintype J] {U : Domain I} {V : Domain J}

namespace Stage

variable (A : Stage)

abbrev forget : A.ring[ε] →+* A.ring := (fstHom A.ring A.ring A.ring).toRingHom

abbrev tangentBase : Base where
  ring := A.ring[ε]
  scalar := (inlHom A.ring A.ring).comp A.scalar
  faces := (fun p : A.ring →+* ℝ => p.comp A.forget) '' A.faces

variable {A} {x : I → A.ring[ε]}

theorem foot (hx : A.tangentBase.In U x) : A.In U (fun i => (x i).fst) :=
  fun p hp => hx (p.comp A.forget) ⟨p,hp,rfl⟩

theorem over (hx : A.In U (fun i => (x i).fst)) : A.tangentBase.In U x := by
  rintro _ ⟨p,hp,rfl⟩
  exact hx p hp

def velocity (hx : A.tangentBase.In U x) (f : Fn U) : A.ring :=
  ∑ i, (x i).snd * A.act (foot hx) (d i f)

theorem velocity_mul (hx : A.tangentBase.In U x) (f g : Fn U) :
    velocity hx (f*g) = A.act (foot hx) f * velocity hx g + velocity hx f * A.act (foot hx) g := by
  simp only [velocity, partials.mul, map_add, map_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def tangentAct (hx : A.tangentBase.In U x) : Fn U →+* A.ring[ε] where
  toFun f := (A.act (foot hx) f, velocity hx f)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    change velocity hx 0 = 0
    simp [velocity, partials.zero])
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    change velocity hx 1 = 0
    simp [velocity, partials.one])
  map_add' f g := TrivSqZeroExt.ext (map_add _ _ _) (by
    change velocity hx (f+g) = velocity hx f + velocity hx g
    simp only [velocity, partials.add, map_add, mul_add, Finset.sum_add_distrib])
  map_mul' f g := TrivSqZeroExt.ext (map_mul _ _ _) (velocity_mul hx f g)

theorem tangent_fst (hx : A.tangentBase.In U x) (f : Fn U) :
    (tangentAct hx f).fst = A.act (foot hx) f := rfl

theorem tangent_snd (hx : A.tangentBase.In U x) (f : Fn U) :
    (tangentAct hx f).snd = velocity hx f := rfl

theorem velocity_subst (hx : A.tangentBase.In U x) (F : Map U V)
    (hy : A.tangentBase.In V (fun j => tangentAct hx (F.pullback (coord V j)))) (f : Fn V) :
    velocity hx (F.pullback f) = velocity hy f := by
  unfold velocity
  simp only [F.chain _ f, map_sum, map_mul, tangent_snd, velocity, Map.jac, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, A.subst (foot hx) F (A.maps (foot hx) F)]
  rfl

abbrev tangentCalc (A : Stage) : Calculus where
  toBase := A.tangentBase
  act hx := tangentAct hx
  real hx r := TrivSqZeroExt.ext (A.real _ _) (by
    change velocity hx (C _ r) = 0
    simp [velocity, d_const])
  projections hx j := TrivSqZeroExt.ext (A.projections _ j) (by
    rw [tangent_snd]
    simp [velocity, d_coord, apply_ite (A.act _), mul_ite])
  reduce hx p hp f := by
    obtain ⟨q,hq,rfl⟩ := hp
    exact A.reduce (foot hx) q hq f
  subst hx F hy f := TrivSqZeroExt.ext (A.subst (foot hx) F (A.maps (foot hx) F) f)
    (velocity_subst hx F hy f)

end Stage
end GR.Synthetic
