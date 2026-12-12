import GR.ChangeAtlas

/-!
# Diffeomorphisms act on Einstein solutions and on their time orientations

Both directions transport the metric, the two scalar couplings, and
the matter field. Compatibility with time orientation is proved by
local pullback of the strict mixed pairing.
-/
noncomputable section
namespace GR.Synthetic
open Fan
universe u v

theorem pair_restrict {X : Space.{u}} {Y : Space.{v}} {f : Morph X Y}
    (hx : Fans X) (hy : Fans Y) (e : Etale f)
    (g : MetricTensor Y) (s t : VectorField Y) {A : Stage} (x : X.obj A) :
    (e.metric hx hy g).val.value ((e.field s).value x) ((e.field t).value x) =
      g.val.value (s.value (f.app x)) (t.value (f.app x)) := by
  have h (w : VectorField Y) : push f ((e.field w).value x) = w.value (f.app x) :=
    Subtype.ext (e.field_related w x)
  change Bilinear.value (Tensor.pull hy f g.val) ((e.field s).value x) ((e.field t).value x) = _
  rw [Bilinear.value_pull,h,h]

namespace Spacetime
open scoped ContDiff Manifold
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (Four → ℝ) N]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ N]
  (a : LocalMap (glued Four M) (glued Four N)) (e : LocalEquiv (glued Four M) (glued Four N))

theorem cooriented_change {g : MetricTensor (glued Four N)} {s t : VectorField (glued Four N)}
    (h : Cooriented g.val s t) :
    Cooriented (pullMetric a g).val (pullVector a s) (pullVector a t) := by
  apply (cooriented_body _ _ _).mpr
  intro y
  obtain ⟨U,p,q,x,rfl,hpq⟩ := local_lift a y
  rw [← pair_restrict (Tensor.chart_fans U) (glued_fans Four M) p.etale,
    match_metric a hpq,match_vector a hpq,match_vector a hpq]
  exact lt_of_eq_of_lt (pair_restrict (Tensor.chart_fans U) (glued_fans Four N) q.etale g s t x)
    ((cooriented_body _ _ _).mp h _)

theorem lorentz_change {g : MetricTensor (glued Four N)} (h : LorentzSignature g.val) :
    LorentzSignature (pullMetric a g).val := by
  apply (lorentz_body _).mpr
  intro y
  obtain ⟨U,p,q,x,rfl,hpq⟩ := local_lift a y
  let b := Etale.metric p.etale (Tensor.chart_fans U) (glued_fans Four M) (pullMetric a g)
  let c := Etale.metric q.etale (Tensor.chart_fans U) (glued_fans Four N) g
  have k : b = c := match_metric a hpq g
  apply (frame_image (Tensor.chart_fans U) (glued_fans Four M) p.etale
    (g:=b.val) (pull_isometry (glued_fans Four M) p.map (pullMetric a g).val) x _).mp
  rw [k]
  exact (frame_image (Tensor.chart_fans U) (glued_fans Four N) q.etale
    (g:=c.val) (pull_isometry (glued_fans Four N) q.map g.val) x _).mpr ((lorentz_body _).mp h _)

theorem cooriented_transfer (g : MetricTensor (glued Four N)) (s t : VectorField (glued Four N)) :
    Cooriented g.val s t ↔
    Cooriented (metricTransfer e g).val (vectorTransfer e s) (vectorTransfer e t) := by
  refine ⟨cooriented_change e.toMap (g:=g),fun h => ?_⟩
  have k : Cooriented ((metricTransfer e).symm (metricTransfer e g)).val
      ((vectorTransfer e).symm (vectorTransfer e s))
      ((vectorTransfer e).symm (vectorTransfer e t)) :=
    cooriented_change e.invMap (g:=metricTransfer e g) h
  simpa only [Equiv.symm_apply_apply] using k

theorem lorentz_transfer (g : MetricTensor (glued Four N)) :
    LorentzSignature g.val ↔ LorentzSignature (metricTransfer e g).val := by
  refine ⟨lorentz_change e.toMap (g:=g),fun h => ?_⟩
  have k : LorentzSignature ((metricTransfer e).symm (metricTransfer e g)).val :=
    lorentz_change e.invMap (g:=metricTransfer e g) h
  simpa only [Equiv.symm_apply_apply] using k

variable (Λ κ : Scalar (glued Four N)) (S : Bilinear (glued Four N))

def transfer :
    EinsteinSpacetimes Λ κ S ≃
      EinsteinSpacetimes (scalarTransfer e Λ) (scalarTransfer e κ) (sourceTransfer e S) :=
  ((metricTransfer e).prodCongr (vectorTransfer e)).subtypeEquiv fun z =>
    and_congr (lorentz_transfer e z.1)
      (and_congr (cooriented_transfer e z.1 z.2 z.2) (einstein_transfer e z.1 Λ κ S))

theorem orientation_iff (z w : EinsteinSpacetimes Λ κ S) :
    (orientation Λ κ S).r z w ↔ z.val.1 = w.val.1 ∧ Cooriented z.val.1.val z.val.2 w.val.2 := by
  apply and_congr_right
  intro h
  have hw := w.property.2.1
  rw [← h] at hw
  exact (future_eq z.val.1 z.property.1 z.property.2.1 hw).symm

def transferOrientation :
    OrientedSpacetimes Λ κ S ≃
      OrientedSpacetimes (scalarTransfer e Λ) (scalarTransfer e κ) (sourceTransfer e S) := by
  refine Quotient.congr (transfer e Λ κ S) ?_
  intro z w
  rw [orientation_iff,orientation_iff]
  exact and_congr ((metricTransfer e).apply_eq_iff_eq).symm (cooriented_transfer e _ _ _)

def alongDiffeomorph (d : M ≃ₘ⟮𝓘(ℝ, Four → ℝ), 𝓘(ℝ, Four → ℝ)⟯ N) :
    OrientedSpacetimes Λ κ S ≃
      OrientedSpacetimes (scalarTransfer (rechart d) Λ) (scalarTransfer (rechart d) κ)
        (sourceTransfer (rechart d) S) :=
  transferOrientation (rechart d) Λ κ S

end Spacetime
end GR.Synthetic
