import GR.ElectromagneticAction
import GR.MaxwellPotential

/-!
# Simultaneous metric and field perturbations

Mixed products of the two tangent coefficients vanish in the dual
number ring. Consequently the coefficient of the full electromagnetic
term is the sum of the two partial variations.
-/
namespace GR.Variation
open TrivSqZeroExt
open scoped DualNumber
variable {I A : Type*} [Fintype I] [CommRing A]

theorem kinetic_joint_base (h K F C : I → I → A) :
    (kinetic (raised h K) (raised F C)).fst = kinetic h F := by
  have f (x : I → A[ε]) : (∑ i, x i).fst = ∑ i, (x i).fst := fst_sum _ _
  have r (H L : I → I → A) (i j : I) : (raised H L i j).fst = H i j := rfl
  simp only [kinetic,trace,maxwellSq,cotangentPair,f,fst_mul,r]

theorem kinetic_joint (h K F C : I → I → A) :
    (kinetic (raised h K) (raised F C)).snd =
      (kinetic (raised h K) (constantField F)).snd +
        (kinetic (constantField h) (raised F C)).snd := by
  have f (x : I → A[ε]) : (∑ i, x i).fst = ∑ i, (x i).fst := fst_sum _ _
  have s (x : I → A[ε]) : (∑ i, x i).snd = ∑ i, (x i).snd := snd_sum _ _
  have r (H L : I → I → A) (i j : I) : (raised H L i j).fst = H i j := rfl
  have k (H L : I → I → A) (i j : I) : (raised H L i j).snd = L i j := rfl
  simp only [kinetic,trace,maxwellSq,cotangentPair,constantField, f,s,fst_mul,DualNumber.snd_mul,
    fst_inl,snd_inl,r,k,mul_zero,zero_mul,add_zero,zero_add,mul_add,Finset.sum_add_distrib]
  ring

variable [DecidableEq I] {g h K : I → I → A} {ρ : A}

theorem cost_joint (l : Lift g h ρ K) (d : I → A → A) (F : I → I → A)
    (B : I → A) (half κ : A) :
    (electromagneticCost (raised h K) (raised F (curl d B)) (inl half) (inl κ) l.z).snd =
      (electromagneticCost (raised h K) (constantField F) (inl half) (inl κ) l.z).snd +
        (potentialCost d h F half κ ρ B).snd := by
  simp only [potentialCost,electromagneticCost,DualNumber.snd_mul,fst_mul,
    fst_inl,snd_inl,kinetic_joint_base,kinetic_joint,kinetic_base,l.density]
  ring

end GR.Variation
