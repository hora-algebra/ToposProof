import GR.GenericSquare
import GR.Descent
import GR.Conservation

/-!
# A curvature tensor defined by parallel transport

Coordinate fields are a special case of the surface theorem. The mixed
coefficient, computed before any contraction, descends on every atlas.
-/

namespace GR
open TrivSqZeroExt
open scoped DualNumber

variable {A I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
  {d : I → A → A} (hd : Partial d) (Γ : I → I → I → A)

/-- The b-th basis section over the coefficient algebra. -/
def axis (b a : I) : A := if a = b then 1 else 0

def coordCurve (i : I) : Curve d A where
  pull := RingHom.id _
  dt := hd.additive i
  prod := hd.mul i
  v := axis i
  chain _ := by simp [axis]; rfl

theorem coordSurface (i j : I) : (coordCurve hd i).Surface (coordCurve hd j) where
  same := rfl
  comm := hd.comm i j
  mixed k := by
    change d i (axis j k) = d j (axis i k)
    unfold axis
    split <;> split <;> simp [hd.one, hd.zero]

/-- Evaluate the circuit on each basis section. This definition uses only
translations, transport and projections from the double dual numbers. -/
def loopR (a b i j : I) : A :=
  Curve.readLoop Γ (coordCurve hd i) (coordCurve hd j) (axis b) a

theorem loopR_eq : loopR hd Γ = curvature d Γ := by
  funext a b i j
  rw [loopR, Curve.readLoop_eq Γ (coordSurface hd i j)]
  simp [coordCurve, axis]

theorem flat_iff_loops :
    (∀ a b i j, curvature d Γ a b i j = 0) ↔
    ∀ (i j : I) (w : I → A[ε][ε]),
      (coordCurve hd i).extend.extend.circuit (coordCurve hd j).extend.extend Γ
        (Curve.side₁ A) (Curve.side₂ A) w = w := by
  constructor
  · intro h i j w
    exact Curve.flat_circuit Γ (coordSurface hd i j).generic h w
  · intro h a b i j
    rw [← loopR_eq hd, loopR, Curve.readLoop, h i j]
    rfl

theorem loopR_chart {B : Type*} [CommRing B] {D : I → B → B} {f : A →+* B}
    {J K : I → I → B} {L : I → I → I → B} (hD : Partial D)
    (ch : Chart d D f J K) (tr : Transforms D f J Γ L) (a p i j : I) :
    ∑ l, J a l * loopR hD L l p i j =
    ∑ b, ∑ c, ∑ e, J b p * J c i * J e j * f (loopR hd Γ a b c e) := by
  rw [loopR_eq, loopR_eq]
  exact curvature_chart ch hD tr a p i j

namespace Atlas.Geometry
variable {U W : Type*} {X : Atlas I U W} (M : X.Geometry)

/-- Read curvature locally from circuits, with arbitrary overlap coordinates. -/
def holonomyTensor (p : U) := loopR (X.patch p).partials (M.gamma p)

theorem holonomy_match (e : W) :
    (X.left e).pullR (M.holonomyTensor (X.src e)) =
    (X.right e).pullR (M.holonomyTensor (X.dst e)) := by
  simp only [holonomyTensor, loopR_eq]
  exact M.riemann_match e

theorem loopRicci (p : U) : ricci (M.holonomyTensor p) = M.ricciTensor.val p := by
  rw [holonomyTensor, loopR_eq]
  rfl

theorem loopScalar (p : U) :
    trace (M.h p) (ricci (M.holonomyTensor p)) = M.scalarCurvature.val p := by
  rw [M.loopRicci]
  rfl

/-- The equation obtained solely by tracing infinitesimal transports agrees
with the global Einstein equation in every chart and in both directions. -/
theorem loop_field_iff (Λ κ : X.Scalar) (T : X.Tensor) :
    (∀ p, Field (M.g.val p) (M.h p) (ricci (M.holonomyTensor p))
      (T.val p) (M.half p) (Λ.val p) (κ.val p)) ↔ M.einsteinTensor Λ = X.scale κ T := by
  rw [M.field_iff]
  simp only [holonomyTensor, loopR_eq, gamma]

theorem loop_divergence (Λ : X.Scalar) (p : U) (j : I) :
    div (X.patch p).d (M.gamma p) (M.h p)
      (einstein (M.g.val p) (M.h p) (ricci (M.holonomyTensor p)) (M.half p) (Λ.val p)) j =
      (X.patch p).d j (Λ.val p) := by
  rw [holonomyTensor, loopR_eq]
  exact div_einstein (M.metric p) (X.patch p).partials
    (christoffel_compatible (M.metric p) _ (M.two p))
    (christoffel_torsionFree (M.metric p) _ _) (M.two p) _ _

end Atlas.Geometry
end GR
