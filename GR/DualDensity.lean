import GR.ActionDensity

/-!
# First-order change of the metric density

The square-root condition determines the ε coefficient, for any lift
of a symmetric perturbation of the inverse metric.
-/
namespace GR.Variation
open TrivSqZeroExt
open scoped DualNumber
variable {A I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
  {g h K : I → I → A} {ρ half : A}

theorem Lift.density_tangent (l : Lift g h ρ K) (two : half + half = 1) :
    l.z.snd = -half * ρ * trace K g := by
  have hd : Partial (fun (_ : I) (_ : A) => 0) :=
    ⟨fun _ _ _ => (zero_add _).symm,fun _ _ _ => by simp,fun _ _ _ => rfl⟩
  have v := euler_variation hd
  have ht : (inl half : A[ε]) + inl half = 1 := TrivSqZeroExt.ext two (zero_add _)
  have e := density_variation l.metric euler v.add v.mul (inl half) l.z ht
    (density_unit l.metric l.square) l.square
  have first (i j : I) : (euler (raised h K i j)).fst = 0 := rfl
  have second (i j : I) : (euler (raised h K i j)).snd = K i j := rfl
  have f (x : I → A[ε]) : (∑ i, x i).fst = ∑ i, (x i).fst := fst_sum _ _
  have s (x : I → A[ε]) : (∑ i, x i).snd = ∑ i, (x i).snd := snd_sum _ _
  have e' := congrArg TrivSqZeroExt.snd e
  have et : (euler l.z).snd = l.z.snd := rfl
  simpa only [et,DualNumber.snd_mul,fst_mul,fst_neg,fst_inl,l.density,trace,f,s,first,
    second,l.base,zero_mul,zero_add,Finset.sum_const_zero,mul_zero,add_zero] using e'

end GR.Variation
