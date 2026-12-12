import GR.TangentStage

/-!
# Stability of the square-zero Taylor rule

The infinitesimal can be *any* square-zero element of the prolonged ring,
even one with a nonzero base component. The mixed coefficient uses symmetry
of the smooth Hessian. This proves closure under iterating the construction.
-/

noncomputable section
namespace GR.Synthetic.Stage
open GR.Smooth TrivSqZeroExt
open scoped DualNumber Classical

variable {I : Type} [Fintype I] {U : Domain I} {A : Stage} {x : I → A.ring[ε]}

private theorem exchange (hx : A.tangentBase.In U x) (v : I → A.ring[ε]) (f : Fn U) :
    (∑ i, (x i).snd * ∑ j, (v j).fst * A.act (foot hx) (d j (d i f))) =
    ∑ i, (v i).fst * velocity hx (d i f) := by
  simp only [velocity, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [partials.comm i j, mul_left_comm]

private theorem expandTerm {R : Type} [CommRing R] {a b : R}
    (aa : a*a = 0) (ab : a*b = 0) (y u v F G : R) :
    (y + (a*v + b*u)) * (F + a*G) = y*F + a*(y*G + v*F) + b*(u*F) := by
  calc
    _ = y*F + a*(y*G + v*F) + b*(u*F) + (a*a)*(v*G) + (a*b)*(u*G) := by ring
    _ = _ := by rw [aa, ab]; ring

private theorem tangent_step (hx : A.tangentBase.In U x) (t : A.ring[ε])
    (ht : t*t = 0) (v : I → A.ring[ε]) (f : Fn U) :
    tangentAct (hx.move ht v) f = tangentAct hx f +
      t * ∑ i, v i * tangentAct hx (d i f) := by
  have aa : t.fst*t.fst = 0 := congrArg fst ht
  have ab : t.fst*t.snd = 0 := by
    have h := congrArg snd ht
    rw [DualNumber.snd_mul, mul_comm t.snd, snd_zero] at h
    exact A.halve h
  have evalMove (g : Fn U) :
      A.act (foot (hx.move ht v)) g = A.act (foot hx) g +
        t.fst * ∑ j, (v j).fst * A.act (foot hx) (d j g) :=
    A.taylor (foot hx) _ aa (fun j => (v j).fst) g
  apply TrivSqZeroExt.ext
  · simp only [tangent_fst, fst_add, fst_mul, fst_sum]
    exact evalMove f
  · rw [tangent_snd, snd_add, tangent_snd, DualNumber.snd_mul, snd_sum, fst_sum]
    conv => lhs; unfold velocity
    simp only [snd_add, DualNumber.snd_mul, evalMove, expandTerm aa ab, fst_mul,
      tangent_snd, tangent_fst]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, exchange hx v f]
    exact add_assoc _ _ _

theorem tangent_taylor (A : Stage) : A.tangentCalc.Taylor := by
  intro I _ dec U x hx t ht v f
  have e : dec = Classical.typeDecidableEq I := Subsingleton.elim _ _
  subst dec
  exact tangent_step hx t ht v f

abbrev tangent (A : Stage) : Stage := ⟨A.tangentCalc, tangent_taylor A⟩

end GR.Synthetic.Stage
