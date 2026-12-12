import GR.MaxwellKinetic

/-!
# The source term from metric variation of the electromagnetic action

Use the convention S = ∫ ρ(R−2Λ−κ F²/2). The electromagnetic cost
is subtracted from the Hilbert density. Its first variation at fixed
field strength is the work of the Maxwell stress.
-/
namespace GR.Variation
open TrivSqZeroExt
open scoped DualNumber
variable {I A : Type*} [Fintype I] [CommRing A]

def electromagneticCost (h F : I → I → A) (half κ ρ : A) :=
  half * κ * ρ * kinetic h F

theorem maxwell_pair (g h K F : I → I → A) (half κ : A) :
    trace K (fun i j => κ * maxwellStress g h F half i j) =
      κ * (trace K (maxwellSq h F) - half * half * kinetic h F * trace K g) := by
  have e := trace_op K g h (maxwellSq h F) (half * half) 0
  have k : einstein g h (maxwellSq h F) (half * half) 0 = maxwellStress g h F half := by
    funext i j
    rw [einstein,zero_sub,maxwellStress]
  rw [k,zero_sub,neg_mul,← sub_eq_add_neg] at e
  rw [kinetic,← e]
  simp only [trace,Finset.mul_sum,mul_left_comm κ]

variable [DecidableEq I] {g h K : I → I → A} {half ρ : A}

theorem cost_base (l : Lift g h ρ K) (F : I → I → A) (half κ : A) :
    (electromagneticCost (raised h K) (constantField F) (inl half) (inl κ) l.z).fst =
      electromagneticCost h F half κ ρ := by
  rw [electromagneticCost,fst_mul,fst_mul,fst_mul,fst_inl,fst_inl,l.density,kinetic_base]
  rfl

theorem cost_metric (l : Lift g h ρ K) (two : half + half = 1)
    (F : I → I → A) (alt : ∀ i j, F i j = -F j i) (κ : A) :
    (electromagneticCost (raised h K) (constantField F) (inl half) (inl κ) l.z).snd =
      ρ * trace K (fun i j => κ * maxwellStress g h F half i j) := by
  simp only [electromagneticCost,DualNumber.snd_mul,fst_mul,fst_inl,snd_inl,l.density,
    l.density_tangent two,kinetic_base,kinetic_inverse h K F alt,mul_zero,zero_mul,add_zero,
    maxwell_pair]
  calc
    _ = ρ * κ * ((half+half) * trace K (maxwellSq h F) -
        half * half * kinetic h F * trace K g) := by ring
    _ = _ := by rw [two,one_mul,mul_assoc]

end GR.Variation
