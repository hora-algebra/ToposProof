import GR.SyntheticScalar
import GR.AtlasEquiv
import GR.Manifold

/-!
# From a real smooth manifold to the atlas of its synthetic charts

The atlas uses every preferred chart with its full overlap. The scalar ring
in a synthetic patch consists of all natural scalar fields, differentiated
using the generic infinitesimal. We identify the complete matching families,
not only those globally described by polynomials.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth
open scoped ContDiff Manifold

variable {I : Type} [Fintype I] [DecidableEq I]

def differential (U : Domain I) : DifferentialEquiv (asPatch U) (patch U) :=
  ⟨smoothEquiv U, fun i f => diff_eq f i⟩

theorem restriction {U V : Domain I} (F : Map U V) (G : Map V U)
    (hF : ∀ x, G.atPt (F.atPt x) = x) (hG : ∀ x, F.atPt (G.atPt x) = x) :
    ((differential V).change (differential U)
      (⟨_,_,_,F.chart G hF hG⟩ : Restriction (asPatch V) (asPatch U))).f =
      restrict (realizeMap F) := by
  apply RingHom.ext
  intro g
  obtain ⟨f,rfl⟩ := (smoothEquiv V).surjective g
  exact ((differential V).change_apply (differential U) _ f).trans (restrict_smooth F f).symm

namespace Spacetime

variable (I : Type) [Fintype I] [DecidableEq I] (M : Type*)
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

abbrev classicalAtlas := Smooth.Manifold.diagram I M

def presentation : (classicalAtlas I M).Presentation where
  patch p := Synthetic.patch (Smooth.Manifold.patch I p)
  overlap e := Synthetic.patch (Smooth.Manifold.common I e.1 e.2)
  onPatch p := differential (Smooth.Manifold.patch I p)
  onOverlap e := differential (Smooth.Manifold.common I e.1 e.2)

abbrev atlas := (presentation I M).atlas

variable {I M}

def LoopEquation (N : (atlas I M).Geometry) (Λ κ : (atlas I M).Scalar)
    (S : (atlas I M).Tensor) : Prop :=
  ∀ p, Field (N.g.val p) (N.h p) (ricci (N.holonomyTensor p))
    (S.val p) (N.half p) (Λ.val p) (κ.val p)

theorem equivalence (g : (classicalAtlas I M).Geometry)
    (Λ κ : (classicalAtlas I M).Scalar) (S : (classicalAtlas I M).Tensor) :
    let P := presentation I M
    g.einsteinTensor Λ = (classicalAtlas I M).scale κ S ↔
      LoopEquation (P.geometry g) (P.scalar Λ) (P.scalar κ) (P.tensor S) := by
  intro P
  exact (P.field_iff Λ κ S g).trans ((P.geometry g).loop_field_iff _ _ _).symm

/-- Bijection in *both* directions, at arbitrary fixed matching sources
and couplings, on the same charted spacetime. -/
def solutionSpace (Λ κ : (classicalAtlas I M).Scalar) (S : (classicalAtlas I M).Tensor) :
    let P := presentation I M
    {g : (classicalAtlas I M).Geometry // g.einsteinTensor Λ =
       (classicalAtlas I M).scale κ S} ≃
    {N : (atlas I M).Geometry // LoopEquation N (P.scalar Λ) (P.scalar κ) (P.tensor S)} :=
  (presentation I M).geometry.subtypeEquiv fun g => equivalence g Λ κ S

end Spacetime
end GR.Synthetic
