import GR.EulerPaths

/-!
# Perfect fluid dynamics from the Einstein equation

All statements test arbitrary infinitesimal paths. Conservation is
equivalent to energy balance and Euler's equation. Both follow from
the Einstein equation with constant real couplings and κ nonzero.
Pressureless dust with invertible energy density has zero acceleration.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open Fan GR.Smooth
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M)) (u : VectorField (glued I M)) (e p : Scalar (glued I M))

theorem fluid_balance (unit : UnitVelocity g.val u) :
    Conserved g (fluidStress g u e p) ↔
      (connection g).FluidEnergy u e p ∧ (connection g).FluidEuler g.val u e p := by
  rw [conserved_iff, energy_iff, euler_iff,← forall_and]
  refine forall_congr' fun q => ?_
  simp only [chartDiv,fluid_components]
  let N := fromPaths g
  exact Flow.balance_iff (N.metric q) (atlas I M |>.patch q).partials
    (christoffel_compatible (N.metric q) _ (N.two q)) (N.two q)
    ((velocity_iff g u).mp unit q) ((globalScalars I M e).val q) ((globalScalars I M p).val q)

theorem einstein_fluid {l k : ℝ} (hk : k ≠ 0) (unit : UnitVelocity g.val u)
    (eq : Einstein g (scalarConstant _ l) (scalarConstant _ k) (fluidStress g u e p)) :
    (connection g).FluidEnergy u e p ∧ (connection g).FluidEuler g.val u e p :=
  (fluid_balance g u e p unit).mp (real_coupling hk eq)

theorem dust_free_fall (unit : UnitVelocity g.val u) (density : IsUnit e)
    (c : Conserved g (fluidStress g u e 0)) {A : Stage} (x : (glued I M).obj A) :
    (connection g).gradient u (u.value x) = zeroPath x := by
  have eq := ((fluid_balance g u e 0 unit).mp c).2
  apply separates g (frames I M)
  intro w
  have a := eq A x w
  have z (v : TangentAt (glued I M) x) : slopeOf 0 v = 0 := rfl
  have he : IsUnit (e.val A x) := density.map (character (X:=glued I M) x)
  simp only [Connector.pressureForce,show (0 : Scalar (glued I M)).val A x = 0 from rfl,
    add_zero,z,zero_mul,he.mul_right_eq_zero] at a
  rw [(g.property A x).1,a]
  exact ((pairs_zero g.val w).1).symm


theorem comoving_density (unit : UnitVelocity g.val u) {A : Stage} (x : (glued I M).obj A) :
    Bilinear.value (fluidStress g u e p) (u.value x) (u.value x) = e.val A x := by
  rw [fluid_value,unit]
  ring

theorem spatial_pressure {A : Stage} {x : (glued I M).obj A}
    (v w : TangentAt (glued I M) x) (orth : Bilinear.value g.val v (u.value x) = 0) :
    Bilinear.value (fluidStress g u e p) v w = p.val A x * Bilinear.value g.val v w := by
  rw [fluid_value,orth,mul_zero,zero_mul,zero_add]

section FourDimensions
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (Four → ℝ) N]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ N]
  (G : MetricTensor (glued Four N)) (H : LorentzSignature G.val)
  (v : VectorField (glued Four N)) (r P : Scalar (glued Four N))

theorem stationary_fluid {l k : ℝ} (hk : k ≠ 0) (unit : UnitVelocity G.val v)
    (s : HilbertStationary G H (scalarConstant _ l) (scalarConstant _ k) (fluidStress G v r P)) :
    (connection G).FluidEnergy v r P ∧ (connection G).FluidEuler G.val v r P :=
  einstein_fluid G v r P hk unit
    ((einstein_stationary G H _ _ _ (fluid_symmetric G v r P)).mpr s)

end FourDimensions
end GR.Synthetic.Spacetime
