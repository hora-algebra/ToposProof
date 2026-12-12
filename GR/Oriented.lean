import GR.IntrinsicEinstein
import GR.TimeCone

/-!
# Einstein spacetimes with a time orientation

Identify all observers inducing the same future causal cones, keeping
the metric fixed. The intrinsic solution correspondence descends to
these quotients. On the ordinary side the equivalence relation can be
tested by strict negativity of a single smooth pairing everywhere.
-/
noncomputable section
namespace GR.Synthetic
universe u

def orientation {X : Space.{u}} (Λ κ : Scalar X) (S : Bilinear X) :
    Setoid (EinsteinSpacetimes Λ κ S) where
  r z w := z.val.1 = w.val.1 ∧ SameFuture z.val.1.val z.val.2 w.val.2
  iseqv := by
    constructor
    · intro z
      exact ⟨rfl,fun _ _ _ _ _ => Iff.rfl⟩
    · rintro z w ⟨e,h⟩
      refine ⟨e.symm,?_⟩
      rw [← e]
      exact fun A x a ha v => (h A x a ha v).symm
    · rintro z w t ⟨e,h⟩ ⟨f,k⟩
      refine ⟨e.trans f,?_⟩
      rw [← e] at k
      exact fun A x a ha v => (h A x a ha v).trans (k A x a ha v)

abbrev OrientedSpacetimes {X : Space.{u}} (Λ κ : Scalar X) (S : Bilinear X) :=
  Quotient (orientation Λ κ S)

/-- A well-defined cone test without a distinguished global observer. -/
def orientedFuture {X : Space.{u}} {Λ κ : Scalar X} {S : Bilinear X}
    (z : OrientedSpacetimes Λ κ S) {A : Stage} {x : X.obj A} (a : A.ring →+* ℝ)
    (ha : a ∈ A.faces) (v : Fan.TangentAt X x) : Prop :=
  Quotient.liftOn z (fun w => Future w.val.1.val w.val.2 a v) (by
    intro y w e
    obtain ⟨eq,h⟩ := e
    apply propext
    rw [← eq]
    exact h A x a ha v)

namespace Spacetime
open GR.Smooth
open scoped ContDiff _root_.Manifold
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

def ordinaryField : VectorField (glued Four M) ≃ (Ordinary M).Vector :=
  (vectorFields Four M).trans (presentation Four M).vector.symm

def Negative (g : (Ordinary M).Geometry) (v w : (Ordinary M).Vector) : Prop :=
  ∀ p (x : Point (Chart p)), eval x ((Atlas.pair g.g v w).val p) < 0

def NegativeD (g : (atlas Four M).Geometry) (v w : (atlas Four M).Vector) : Prop :=
  ∀ (p : M) (A : Stage) (x : Pt (Chart p) A) (a : A.ring →+* ℝ), a ∈ A.faces →
    a (character (X:=openSpace (Chart p)) x ((Atlas.pair g.g v w).val p)) < 0

theorem cooriented_atlas (g : MetricTensor (glued Four M)) (v w : VectorField (glued Four M)) :
    Cooriented g.val v w ↔ NegativeD (metricEquiv Four M g)
      (vectorFields Four M v) (vectorFields Four M w) := by
  constructor
  · intro h p A x a ha
    have e := h A ((into Four p).app x) a ha
    rw [pair_field] at e
    exact e
  · intro h A y a ha
    obtain ⟨p,x,rfl⟩ := representatives y
    rw [pair_field]
    exact h p A x a ha

theorem negative_iff (g : (Ordinary M).Geometry) (v w : (Ordinary M).Vector) :
    let P := presentation Four M
    Negative g v w ↔ NegativeD (P.geometry g) (P.vector v) (P.vector w) := by
  intro P
  change _ ↔ ∀ (p : M) (A : Stage) (x : Pt (Chart p) A) (a : A.ring →+* ℝ), a ∈ A.faces →
    a (character (X:=openSpace (Chart p)) x
      ((Atlas.pair (P.tensor g.g) (P.vector v) (P.vector w)).val p)) < 0
  rw [P.preserve_pair]
  exact forall_congr' fun p =>
    face_test (U:=Chart p) (fun _ : Unit => (Atlas.pair g.g v w).val p) (fun f => f () < 0)

theorem path_negative (g : (Ordinary M).Geometry) (v w : (Ordinary M).Vector) :
    Negative g v w ↔ Cooriented ((ordinaryMetric Four M).symm g).val
      (ordinaryField.symm v) (ordinaryField.symm w) := by
  rw [cooriented_atlas]
  apply (negative_iff g v w).trans
  simp only [ordinaryMetric, ordinaryField, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply]

variable (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

def smoothOrientation : Setoid (SmoothSpacetimes Λ κ S) :=
  Setoid.comap (intrinsicCorrespondence Λ κ S)
    (orientation (pathScalar Λ) (pathScalar κ) (pathSource S))

theorem smoothOrientation_iff (z w : SmoothSpacetimes Λ κ S) :
    (smoothOrientation Λ κ S).r z w ↔
      z.val.1 = w.val.1 ∧ Negative z.val.1 z.val.2 w.val.2 := by
  let e := intrinsicCorrespondence Λ κ S
  change ((e z).val.1 = (e w).val.1 ∧
    SameFuture (e z).val.1.val (e z).val.2 (e w).val.2) ↔ _
  have m (a : SmoothSpacetimes Λ κ S) :
      (e a).val.1 = (ordinaryMetric Four M).symm a.val.1 := rfl
  have t (a : SmoothSpacetimes Λ κ S) :
      (e a).val.2 = ordinaryField.symm a.val.2 := rfl
  have eq : (e z).val.1 = (e w).val.1 ↔ z.val.1 = w.val.1 := by
    rw [m,m,Equiv.apply_eq_iff_eq]
  rw [← eq]
  apply and_congr_right
  intro h
  have hw := (e w).property.2.1
  rw [← h] at hw
  rw [← future_eq _ (e z).property.1 (e z).property.2.1 hw, m, t, t, path_negative]

def orientedCorrespondence :
    Quotient (smoothOrientation Λ κ S) ≃
      OrientedSpacetimes (pathScalar Λ) (pathScalar κ) (pathSource S) :=
  Quotient.congr (intrinsicCorrespondence Λ κ S) (fun _ _ => Iff.rfl)

end Spacetime
end GR.Synthetic
