import GR.SheafFunctions
import GR.IntrinsicEinstein

/-!
# Perfect symmetric pairings in the sheaf model

Test the pairing over every formal point using arbitrary covectors on
the fibre. At a generic point this constructs the inverse metric over
the entire chart algebra, which then specializes to any test algebra.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime Fan
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {I : Type} [Fintype I] [DecidableEq I]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

abbrev Pairing (X : Space.{u}) := Covariant X Bool

def pairingAt (G : Pairing X) (W : Test) {x : X.obj W.alg} (v w : TangentAt X x) : W.alg.ring :=
  coefficient G.val W (.of x (Tensor.two v w))

def Perfect (G : Pairing X) : Prop :=
  ∀ (W : Test) (x : X.obj W.alg),
    (∀ v w : TangentAt X x, pairingAt G W v w = pairingAt G W w v) ∧
    ∀ a, IsCovector x a → ∃! w, ∀ v, pairingAt G W v w = a v

abbrev MetricField (X : Space.{u}) := {G : Pairing X // Perfect G}

theorem pairingOf (g : Bilinear X) (W : Test) {x : X.obj W.alg} (v w : TangentAt X x) :
    pairingAt (tensorOf g) W v w = Bilinear.value g v w :=
  tensorOf_read _ _ _

theorem perfect_iff (g : Bilinear (glued I M)) : Perfect (tensorOf g) ↔ IsMetric g := by
  have e : Perfect (tensorOf g) ↔
      ∀ (W : Test) (x : (glued I M).obj W.alg), AtMetric g x := by
    simp only [Perfect,pairingOf,AtMetric]
  rw [e]
  refine ⟨?_,fun h W x => h W.alg x⟩
  intro h A t
  obtain ⟨p,x,rfl⟩ := representatives t
  let U := Smooth.Manifold.patch I p
  let z : Here I p (chartStage U) := genericPoint U
  obtain ⟨k,hk⟩ := (metric_at g z).mp (h (basic U) _)
  have m := PerfectPairing.map hk (classify x.property).hom
  have same : (fun i j => (classify x.property).hom (atMatrix g z i j)) = atMatrix g x := by
    funext i j
    have d := ((bilinear I M g).val p i j).property _ _ (classify x.property) z
    erw [reindex_generic] at d
    exact d
  rw [same] at m
  exact (metric_at g x).mpr ⟨_,m⟩

def metrics (I : Type) [Fintype I] [DecidableEq I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    MetricTensor (glued I M) ≃ MetricField (glued I M) :=
  (tensors I M Bool).subtypeEquiv fun g => (perfect_iff g).symm

end GR.Synthetic.Formal
