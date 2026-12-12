import GR.IntrinsicFluid

/-!
# Euler's equation on all paths and the coordinate comparison

The metric dual of the acceleration and that of the velocity are
paired with a test path. At the generic chart point these tests recover
each coefficient of the Euler equation.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open Fan GR.Smooth PerfectPairing
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem form_force {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : I → R → R) (Γ : I → I → I → R) (g : I → I → R) (u : I → R) (e p : R)
    (w : I → S) :
    (f e + f p) * form (fun j => f (lower g (LocalFields.nabla d Γ u u) j)) w +
    form (fun j => f (d j p)) w + f (LocalFields.der d u p) * form (fun j => f (lower g u j)) w =
    form (fun j => f (Flow.euler d Γ g u e p j)) w := by
  rw [← map_add]
  simp only [Flow.euler,form,map_add,map_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg (· + _) ?_) ?_ <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {q : M} {A : Stage}
  (g : MetricTensor (glued I M)) (u : VectorField (glued I M))
  (e p : Scalar (glued I M))

theorem pair_path_field (z : Here I q A) (w : TangentAt (glued I M) ((into I q).app z)) :
    Bilinear.value g.val w (u.value ((into I q).app z)) =
      form (fun j => Grid.read z (lower ((fromPaths g).g.val q) ((vectorFields I M u).val q) j))
        ((localFrame z).basis w) := by
  rw [local_gram,contraction]
  refine congrArg (fun a => form a ((localFrame z).basis w)) ?_
  funext j
  let f : ((atlas I M).patch q).ring →+* A.ring := Grid.read z
  change _ = f _
  unfold lower
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [field_coords]
  exact (map_mul f ((fromPaths g).g.val q j i) ((vectorFields I M u).val q i)).symm

theorem slope_frame (z : Here I q A) (w : TangentAt (glued I M) ((into I q).app z)) :
    slopeOf p w =
      form (fun j => Grid.read z (Synthetic.diff j ((globalScalars I M p).val q)))
        ((localFrame z).basis w) := by
  obtain ⟨v,rfl⟩ := (push_bijective z).surjective w
  have eq : (localFrame z).basis (push (into I q) v) = coords z v :=
    congrArg (coords z) ((tangentChart z).symm_apply_apply v)
  rw [eq]
  exact Grid.path_slope v ((globalScalars I M p).val q)

theorem euler_at (z : Here I q A) (w : TangentAt (glued I M) ((into I q).app z)) :
    (connection g).pressureForce g.val u e p w =
      form (fun j => Grid.read z (chartEuler g u e p q j)) ((localFrame z).basis w) := by
  rw [Connector.pressureForce,Connector.gradient_value,pair_path_field,pair_path_field,
    derivative_match,slope_frame,scalar_along]
  let f : ((atlas I M).patch q).ring →+* A.ring := Grid.read z
  exact form_force f (atlas I M |>.patch q).d ((fromPaths g).gamma q) ((fromPaths g).g.val q)
    ((vectorFields I M u).val q) ((globalScalars I M e).val q) ((globalScalars I M p).val q) _

theorem euler_iff :
    (connection g).FluidEuler g.val u e p ↔ ∀ q j, chartEuler g u e p q j = 0 := by
  constructor
  · intro h q j
    let U := Smooth.Manifold.patch I q
    let z : Here I q (chartStage U) := genericPoint U
    let w := (localFrame z).basis.symm (axis j)
    have eq := h _ ((into I q).app z) w
    rw [euler_at,show (localFrame z).basis w = axis j from Equiv.apply_symm_apply _ _,
      coordinate] at eq
    apply (smoothEquiv U).symm.injective
    exact eq
  · intro h B x w
    obtain ⟨a,z,rfl⟩ := representatives x
    rw [euler_at]
    simp only [h,map_zero,form,mul_zero,Finset.sum_const_zero]

end GR.Synthetic.Spacetime
