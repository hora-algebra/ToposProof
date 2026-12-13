import gravity.Glue

/-! A model for the whole five-sort theory. -/
namespace ToposProof.Gravity.Tangent
open GR.Synthetic GR.Synthetic.Formal Model
open scoped ContDiff _root_.Manifold
noncomputable section
variable {X : Space.{0}}

theorem all_valid (h : GR.Synthetic.Fans X) : Satisfies (ops X) laws := by
  refine Satisfies.cons ?_ (kl_valid X)
  refine Satisfies.cons ?_ (add_assoc_valid X)
  refine Satisfies.cons ?_ (add_comm_valid X)
  refine Satisfies.cons ?_ (add_neg_valid X)
  refine Satisfies.cons ?_ (add_zero_valid X)
  refine Satisfies.cons ?_ (ax21_1_valid X)
  refine Satisfies.cons ?_ (ax21_2_valid X)
  refine Satisfies.cons ?_ (ax22_1_valid X)
  refine Satisfies.cons ?_ (ax22_2_valid X)
  refine Satisfies.cons ?_ (ax31_1_valid X)
  refine Satisfies.cons ?_ (ax31_2_valid X)
  refine Satisfies.cons ?_ (ax31_3_valid X)
  refine Satisfies.cons ?_ (ax32_1_valid X)
  refine Satisfies.cons ?_ (ax32_2_valid X)
  refine Satisfies.cons ?_ (ax32_3_valid X)
  refine Satisfies.cons ?_ (ax33_1_valid X)
  refine Satisfies.cons ?_ (ax33_2_valid X)
  refine Satisfies.cons ?_ (ax33_3_valid X)
  refine Satisfies.cons ?_ (back_1_valid X)
  refine Satisfies.cons ?_ (back_2_valid X)
  refine Satisfies.cons ?_ (back_3_valid X)
  refine Satisfies.cons ?_ (both_1_valid X)
  refine Satisfies.cons ?_ (both_2_valid X)
  refine Satisfies.cons ?_ (covers_valid X)
  refine Satisfies.cons ?_ (covers2_valid X)
  refine Satisfies.cons ?_ (covers3_valid X)
  refine Satisfies.cons ?_ (diag2_1_valid X)
  refine Satisfies.cons ?_ (diag2_2_valid X)
  refine Satisfies.cons ?_ (diag3_1_valid X)
  refine Satisfies.cons ?_ (diag3_2_valid X)
  refine Satisfies.cons ?_ (diag3_3_valid X)
  refine Satisfies.cons ?_ (dist_valid X)
  refine Satisfies.cons ?_ (ext2_valid X)
  refine Satisfies.cons ?_ (ext3_valid X)
  refine Satisfies.cons ?_ (flip_1_valid X)
  refine Satisfies.cons ?_ (flip_2_valid X)
  refine Satisfies.cons ?_ (front_1_valid X)
  refine Satisfies.cons ?_ (front_2_valid X)
  refine Satisfies.cons ?_ (front_3_valid X)
  refine Satisfies.cons ?_ (glue2_valid h)
  refine Satisfies.cons ?_ (glue3_valid h)
  refine Satisfies.cons ?_ (inc_lin_valid X)
  refine Satisfies.cons ?_ (inc_origin_valid X)
  refine Satisfies.cons ?_ (inc_scale_valid X)
  refine Satisfies.cons ?_ (monic_valid X)
  refine Satisfies.cons ?_ (mul_assoc_valid X)
  refine Satisfies.cons ?_ (mul_comm_valid X)
  refine Satisfies.cons ?_ (mul_one_valid X)
  refine Satisfies.cons ?_ (orthogonal2_valid X)
  refine Satisfies.cons ?_ (orthogonal3_valid X)
  refine Satisfies.cons ?_ (repeatL_1_valid X)
  refine Satisfies.cons ?_ (repeatL_2_valid X)
  refine Satisfies.cons ?_ (repeatL_3_valid X)
  refine Satisfies.cons ?_ (repeatR_1_valid X)
  refine Satisfies.cons ?_ (repeatR_2_valid X)
  refine Satisfies.cons ?_ (repeatR_3_valid X)
  refine Satisfies.cons ?_ (separate2_valid h)
  refine Satisfies.cons ?_ (square_valid X)
  intro _ h'
  cases h'

def smooth (h : GR.Synthetic.Fans X) : (model X).TheoryModel laws := ⟨ops X, all_valid h⟩

def manifold (I : Type) [Fintype I] (M : Type) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    (model (Spacetime.glued I M)).TheoryModel laws := smooth (Spacetime.glued_fan I M)

#print axioms all_valid
#print axioms manifold
end
end ToposProof.Gravity.Tangent
