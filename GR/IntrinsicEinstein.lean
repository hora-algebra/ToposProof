import GR.RicciMeasurement
import GR.SpacetimeCorrespondence

/-!
# A coordinate-free Einstein equation in the language of D-paths

The definition at the top of this file uses no manifold atlas or coordinate
ring. Every quantity auxiliary to the equation is characterized by paths.
The comparison theorem proves existence and uniqueness of this auxiliary
data on the glued smooth object and gives a bijection of solution types.
-/

noncomputable section
namespace GR.Synthetic
open Fan
open scoped ContDiff Manifold
universe u

/-- Curvature data specified only through symmetry, the metric law,
horizontal lifts, two-route observations and frame-independent traces. -/
structure IntrinsicData {X : Space.{u}} (g : MetricTensor X) where
  connection : Connector X
  leviCivita : connection.LeviCivita g.val
  lifts : connection.Complete
  ricci : Bilinear X
  measured : connection.Ricci lifts g.val ricci
  scalar : Scalar X
  contracted : Contraction g.val ricci scalar

/-- The sourced field equation as a predicate on a perfect pairing. -/
def Einstein {X : Space.{u}} (g : MetricTensor X) (Λ κ : Scalar X) (S : Bilinear X) : Prop :=
  ∃ aux : IntrinsicData g, Balance aux.ricci g.val S (Λ - half X * aux.scalar) κ

abbrev EinsteinSpacetimes {X : Space.{u}} (Λ κ : Scalar X) (S : Bilinear X) :=
  {z : MetricTensor X × VectorField X //
    LorentzSignature z.1.val ∧ Observer z.1.val z.2 ∧ Einstein z.1 Λ κ S}

theorem IntrinsicData.unique {X : Space.{u}} {g : MetricTensor X} (frame : Framed X)
    (sq : HasSquares X) (d e : IntrinsicData g) : d = e := by
  obtain ⟨K,hK,h,r,hr,t,ht⟩ := d
  obtain ⟨L,hL,k,s,hs,w,hw⟩ := e
  have sep : Separates g.val := fun v u => separates g frame v u
  have eq := K.unique _ L hK hL g.property sep sq
  subst L
  have rs := K.ricci_unique h g.val sep sq frame hr hs
  subst s
  have tw := contraction_unique (g:=g) frame ht hw
  subst w
  rfl

namespace Spacetime

variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M))

def intrinsicData : IntrinsicData g where
  connection := connection g
  leviCivita := compatible g
  lifts := horizontal_exists g
  ricci := ricciPaths g
  measured := ricci_measured g
  scalar := scalarPaths g
  contracted := scalar_contraction g

@[instance_reducible] def uniqueData : Unique (IntrinsicData g) where
  default := intrinsicData g
  uniq d := IntrinsicData.unique (frames I M) (squares I M) d _

theorem intrinsic_iff (Λ κ : Scalar (glued I M)) (S : Bilinear (glued I M)) :
    Einstein g Λ κ S ↔ Equation g Λ κ S := by
  constructor
  · rintro ⟨d,hd⟩
    have e : d = intrinsicData g := (uniqueData g).uniq d
    subst d
    exact hd
  · intro h
    exact ⟨intrinsicData g,h⟩

theorem intrinsic_loop (Λ κ : Scalar (glued I M)) (S : Bilinear (glued I M)) :
    Einstein g Λ κ S ↔ LoopEquation (fromPaths g) (globalScalars I M Λ)
      (globalScalars I M κ) (bilinear I M S) :=
  (intrinsic_iff g Λ κ S).trans (equation_loop g Λ κ S)

def intrinsicSolutions (Λ κ : (classicalAtlas I M).Scalar) (S : (classicalAtlas I M).Tensor) :
    {m : (classicalAtlas I M).Geometry // m.einsteinTensor Λ = (classicalAtlas I M).scale κ S} ≃
    {g : MetricTensor (glued I M) // Einstein g (pathScalar Λ) (pathScalar κ) (pathSource S)} :=
  (pathSolutions Λ κ S).trans ((Equiv.refl _).subtypeEquiv fun m => (intrinsic_iff m _ _ _).symm)

end Spacetime

namespace Spacetime
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

/-- The coordinate-free equation on paths is equivalent to the ordinary
smooth chart equations, with time observer and fixed matter included. -/
def intrinsicCorrespondence (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor) :
    SmoothSpacetimes Λ κ S ≃ EinsteinSpacetimes (pathScalar Λ) (pathScalar κ) (pathSource S) :=
  (correspondence Λ κ S).trans ((Equiv.refl _).subtypeEquiv fun z =>
    and_congr Iff.rfl (and_congr Iff.rfl (intrinsic_iff z.1 _ _ _).symm))

end Spacetime
end GR.Synthetic
