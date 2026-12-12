import GR.Rechart
import GR.Oriented

/-!
# Detecting Lorentz signature and observer orientation on real points

Strict inequalities and frames are tested on real reductions. Naturality
identifies the time test with one on the body. For signature we lift
components in any chart using the real constants of the test algebra.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth
open scoped ContDiff _root_.Manifold
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {f : Morph X Y}

theorem field_change (v : VectorField X) {B : Stage} (φ : Arrow A B) (x : X.obj A) :
    T.change φ (v.value x) = v.value (X.map φ x) :=
  Subtype.ext (v.sectionMap.natural φ x)

theorem cooriented_body (g : Bilinear X) (v w : VectorField X) :
    Cooriented g v w ↔
      ∀ x : X.obj body, g.value (v.value x) (w.value x) < 0 := by
  constructor
  · exact fun h x => h body x (RingHom.id ℝ) rfl
  · intro h A x a ha
    let φ := face a ha
    have e := h (X.map φ x)
    rw [← field_change, ← field_change, Bilinear.change] at e
    exact e

theorem frame_image (hx : Fans X) (hy : Fans Y) (e : Etale f)
    {g : Bilinear X} {k : Bilinear Y} (iso : Isometry f g k)
    (x : X.obj A) (a : A.ring →+* ℝ) :
    HasLorentzFrame g x a ↔ HasLorentzFrame k (f.app x) a := by
  constructor
  · rintro ⟨h,v,hv⟩
    refine ⟨hy A Four,fun i => push f (v i),fun s t => ?_⟩
    rw [← Fan.linear h _ f,← Fan.linear h _ f,iso]
    exact hv s t
  · rintro ⟨h,v,hv⟩
    let u := fun i => (e.tangent x).symm (v i)
    refine ⟨hx A Four,u,fun s t => ?_⟩
    rw [← iso,Fan.linear _ h,Fan.linear _ h]
    simp only [u,e.inverse]
    exact hv s t

namespace Spacetime
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

theorem lorentz_body (g : MetricTensor (glued Four M)) :
    LorentzSignature g.val ↔
      ∀ x : (glued Four M).obj body, HasLorentzFrame g.val x (RingHom.id ℝ) := by
  refine ⟨fun h x => h body x (RingHom.id ℝ) rfl,?_⟩
  intro h A y a ha
  obtain ⟨p,z,rfl⟩ := representatives y
  let t := (chartSpace Four p).map (face a ha) z
  have e := (signature_criterion (localFrame t) g.val _ (local_gram g.val t)
    (RingHom.id ℝ) rfl (glued_fan Four M _ _)).mp (h _)
  apply (signature_criterion (localFrame z) g.val _ (local_gram g.val z)
    a ha (glued_fan Four M _ _)).mpr
  have eq (i j : Four) : a (atMatrix g.val z i j) = atMatrix g.val t i j :=
    ((bilinear Four M g.val).val p i j).property _ _ (face a ha) z
  simp only [eq]
  exact e

end Spacetime
end GR.Synthetic
