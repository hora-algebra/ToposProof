import GR.FluidTensor
import GR.VelocityGradient

/-!
# Intrinsic equations of relativistic hydrodynamics

Energy balance uses the trace of the velocity gradient. In the Euler
equation any path is allowed as a test, including the velocity itself.
All derivatives below are actual first-order path evaluations.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth PerfectPairing
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {A : Stage}

def Connector.FluidEnergy (K : Connector X) (u : VectorField X) (e p : Scalar X) : Prop :=
  ∀ (A : Stage) (x : X.obj A), ∃ θ : A.ring,
    HasTrace (K.gradient u (x:=x)) θ ∧
    slopeOf e (u.value x) + (e.val A x + p.val A x) * θ = 0

def Connector.pressureForce (K : Connector X) (g : Bilinear X) (u : VectorField X)
    (e p : Scalar X) {x : X.obj A} (w : TangentAt X x) : A.ring :=
  (e.val A x + p.val A x) * g.value w (K.gradient u (u.value x)) +
    slopeOf p w + slopeOf p (u.value x) * g.value w (u.value x)

def Connector.FluidEuler (K : Connector X) (g : Bilinear X) (u : VectorField X)
    (e p : Scalar X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (w : TangentAt X x), K.pressureForce g u e p w = 0

namespace Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {q : M}
  (g : MetricTensor (glued I M)) (u : VectorField (glued I M))
  (e p : Scalar (glued I M))

def chartEnergy (q : M) : Functions (Smooth.Manifold.patch I q) :=
  Flow.energy Synthetic.diff ((fromPaths g).gamma q) ((vectorFields I M u).val q)
    ((globalScalars I M e).val q) ((globalScalars I M p).val q)

def chartEuler (q : M) (j : I) : Functions (Smooth.Manifold.patch I q) :=
  Flow.euler Synthetic.diff ((fromPaths g).gamma q) ((fromPaths g).g.val q)
    ((vectorFields I M u).val q) ((globalScalars I M e).val q) ((globalScalars I M p).val q) j

theorem scalar_along (z : Here I q A) :
    slopeOf e (u.value ((into I q).app z)) =
      Grid.read z (LocalFields.der Synthetic.diff ((vectorFields I M u).val q)
        ((globalScalars I M e).val q)) :=
  congrArg (fun a : (atlas I M).Scalar => Grid.read z (a.val q)) (action u e)

theorem energy_at (z : Here I q A) :
    let x := (into I q).app z
    slopeOf e (u.value x) + (e.val A x + p.val A x) * Grid.read z (chartExpansion g u q) =
      Grid.read z (chartEnergy g u e p q) := by
  intro x
  let f : ((atlas I M).patch q).ring →+* A.ring := Grid.read z
  have eq (a b c r : ((atlas I M).patch q).ring) :
      f a + (f b + f c) * f r = f (a + (b+c) * r) := by rw [map_add,map_mul,map_add]
  rw [scalar_along]
  exact eq _ ((globalScalars I M e).val q) ((globalScalars I M p).val q) (chartExpansion g u q)

theorem energy_iff :
    (connection g).FluidEnergy u e p ↔ ∀ q, chartEnergy g u e p q = 0 := by
  constructor
  · intro h q
    let U := Smooth.Manifold.patch I q
    let z : Here I q (chartStage U) := genericPoint U
    obtain ⟨θ,ht,he⟩ := h _ ((into I q).app z)
    rw [HasTrace.unique (frames I M) ht (expansion_trace g u z),energy_at] at he
    apply (smoothEquiv U).symm.injective
    exact he
  · intro h B x
    obtain ⟨a,z,rfl⟩ := representatives x
    refine ⟨_,expansion_trace g u z,?_⟩
    rw [energy_at,h,map_zero]

end Spacetime
end GR.Synthetic
