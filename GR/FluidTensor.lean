import GR.FluidAtlas
import GR.IntrinsicBalance
import GR.SpacetimeAction

/-!
# Perfect fluids on infinitesimal paths

The matching construction gives a pairing of paths, with a coordinate
free evaluation law at every stage. Density and pressure are independent
smooth scalars. The unit velocity condition is also tested on paths.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth Fan PerfectPairing
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}}

def UnitVelocity (g : Bilinear X) (u : VectorField X) : Prop :=
  ∀ (A : Stage) (x : X.obj A), g.value (u.value x) (u.value x) = -1

namespace Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M)) (u : VectorField (glued I M))
  (e p : Scalar (glued I M))

def fluidStress : Bilinear (glued I M) :=
  (bilinear I M).symm (Atlas.fluid (fromPaths g).g (vectorFields I M u)
    (globalScalars I M e) (globalScalars I M p))

theorem fluid_components (q : M) :
    (bilinear I M (fluidStress g u e p)).val q =
      Flow.stress ((fromPaths g).g.val q) ((vectorFields I M u).val q)
        ((globalScalars I M e).val q) ((globalScalars I M p).val q) := by
  rw [fluidStress,Equiv.apply_symm_apply]
  rfl

theorem fluid_value {A : Stage} {x : (glued I M).obj A} (v w : TangentAt (glued I M) x) :
    Bilinear.value (fluidStress g u e p) v w =
      (e.val A x + p.val A x) * Bilinear.value g.val v (u.value x) *
        Bilinear.value g.val w (u.value x) + p.val A x * Bilinear.value g.val v w := by
  obtain ⟨q,z,rfl⟩ := representatives x
  let f : ((atlas I M).patch q).ring →+* A.ring := Grid.read z
  have he : atMatrix (fluidStress g u e p) z =
      Flow.stress (atMatrix g.val z) ((localFrame z).basis (u.value ((into I q).app z)))
        (e.val A ((into I q).app z)) (p.val A ((into I q).app z)) := by
    funext i j
    unfold atMatrix
    rw [fluid_components]
    have h : (localFrame z).basis (u.value ((into I q).app z)) =
        fun a => f ((vectorFields I M u).val q a) := funext (field_coords u z)
    rw [h]
    exact Flow.stress_map f _ _ _ _ _ _
  rw [local_gram,he,Flow.stress_pair,local_gram,local_gram,local_gram]

theorem fluid_symmetric : SymmetricPairing (fluidStress g u e p) := by
  intro A x v w
  rw [fluid_value,fluid_value,(g.property A x).1 v w]
  ring

theorem velocity_iff :
    UnitVelocity g.val u ↔ ∀ q, gram ((fromPaths g).g.val q)
      ((vectorFields I M u).val q) ((vectorFields I M u).val q) = -1 := by
  constructor
  · intro h q
    let U := Smooth.Manifold.patch I q
    let z : Here I q (chartStage U) := genericPoint U
    have k := (pair_field g.val u u z).symm.trans (h _ _)
    apply (smoothEquiv U).symm.injective
    exact k
  · intro h A x
    obtain ⟨q,z,rfl⟩ := representatives x
    have a : (Atlas.pair (bilinear I M g.val) (vectorFields I M u) (vectorFields I M u)).val q =
        -1 := h q
    rw [pair_field,a]
    rfl

end Spacetime
end GR.Synthetic
