import GR.Covariance

/-!
# Tensor fields in an atlas

Each overlap carries its own coordinates, with two differential maps
from the incident charts. Both sides are compared in that common frame.
A tensor section is a matching family. No global frame, inverse between
rings of functions, or choice of coordinates on a global ambient space
is needed. The overlap diagram is input data; a manifold, its topology,
and the existence of charts are not constructed here.
-/

namespace GR

universe u v w x

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem Metric.inverse_unique {A : Type*} [CommRing A] {g h k : I → I → A}
    (m : Metric g h) (n : Metric g k) : h = k := by
  funext i j
  have eq := raise_lower m (fun t ↦ k t j) i
  simp only [n.inv] at eq
  simpa using eq

private theorem half_unique {A : Type*} [CommRing A] {a b : A}
    (ha : a + a = 1) (hb : b + b = 1) : a = b := by
  calc
    a = a * (b + b) := by rw [hb, mul_one]
    _ = (a + a) * b := by ring
    _ = b := by rw [ha, one_mul]

/-- A local coordinate ring with distinguished commuting derivatives. -/
structure Patch (I : Type u) where
  ring : Type v
  [inst : CommRing ring]
  d : I → ring → ring
  partials : Partial d

attribute [instance] Patch.inst

/-- A differential map with invertible change of frame. -/
structure Restriction (X : Patch.{u,v} I) (Y : Patch.{u,w} I) where
  f : X.ring →+* Y.ring
  J : I → I → Y.ring
  K : I → I → Y.ring
  chart : Chart X.d Y.d f J K

namespace Restriction
variable {X : Patch.{u,v} I} {Y : Patch.{u,w} I}
variable (r : Restriction X Y)

/-- The connection computed on an overlap in its own frame. -/
theorem connection {g h : I → I → X.ring} {half : X.ring}
    (m : Metric g h) (two : half + half = 1) :
    pullConnection Y.d r.f r.J r.K (christoffel X.d g h half) =
    christoffel Y.d (pull r.f r.J g) (pullInv r.f r.K h) (r.f half) := by
  have tr := pullConnection_transforms r.chart (christoffel X.d g h half)
  exact christoffel_unique (metric_chart r.chart m) (by rw [← map_add, two, map_one])
    (pullConnection_torsionFree r.chart (christoffel_torsionFree m X.d half))
    (tr.compatible r.chart Y.partials (christoffel_compatible m X.d two))

def pullR (R : I → I → I → I → X.ring) (l p i j : I) : Y.ring :=
  ∑ a, r.K l a * (∑ b, ∑ c, ∑ e, r.J b p * r.J c i * r.J e j * r.f (R a b c e))

theorem curvature (Γ : I → I → I → X.ring) :
    r.pullR (GR.curvature X.d Γ) = GR.curvature Y.d (pullConnection Y.d r.f r.J r.K Γ) := by
  funext l p i j
  have h := curvature_chart r.chart Y.partials (pullConnection_transforms r.chart Γ)
  unfold pullR
  simp_rw [← h _ p i j]
  let u (q : I) := GR.curvature Y.d (pullConnection Y.d r.f r.J r.K Γ) q p i j
  change ∑ a, r.K l a * (∑ q, r.J a q * u q) = u l
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, r.chart.kj]
  simp

end Restriction

/-- A chart diagram indexed by patches and overlaps. Multiple overlaps
between the same two patches and self-overlaps are allowed. -/
structure Atlas (I : Type u) [Fintype I] [DecidableEq I] (U : Type w) (W : Type x) where
  patch : U → Patch.{u,v} I
  overlap : W → Patch.{u,v} I
  src : W → U
  dst : W → U
  left : ∀ e, Restriction (patch (src e)) (overlap e)
  right : ∀ e, Restriction (patch (dst e)) (overlap e)

namespace Atlas

variable {U : Type w} {W : Type x}
variable (X : Atlas I U W)

abbrev Scalar := {a : (p : U) → (X.patch p).ring //
  ∀ e, (X.left e).f (a (X.src e)) = (X.right e).f (a (X.dst e))}

abbrev Tensor := {t : (p : U) → I → I → (X.patch p).ring //
  ∀ e, pull (X.left e).f (X.left e).J (t (X.src e)) =
    pull (X.right e).f (X.right e).J (t (X.dst e))}

omit [DecidableEq I] in
private theorem scale_pull {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (J : I → I → B)
      (x : A) (s : I → I → A) (i j : I) :
      pull f J (fun k l ↦ x * s k l) i j = f x * pull f J s i j := by
    simp only [pull, map_mul, Finset.mul_sum, mul_left_comm (J _ i * J _ j) (f x)]

def scale (a : X.Scalar) (t : X.Tensor) : X.Tensor := by
  refine ⟨fun p i j ↦ a.val p * t.val p i j, ?_⟩
  intro e
  funext i j
  dsimp only
  rw [scale_pull, scale_pull, a.property e, t.property e]

/-- Only the covariant metric is required to match. -/
structure Geometry where
  g : X.Tensor
  h : (p : U) → I → I → (X.patch p).ring
  metric : ∀ p, Metric (g.val p) (h p)
  half : (p : U) → (X.patch p).ring
  two : ∀ p, half p + half p = 1

namespace Geometry
variable {X} (M : X.Geometry)

theorem inverse_match (e : W) :
    pullInv (X.left e).f (X.left e).K (M.h (X.src e)) =
    pullInv (X.right e).f (X.right e).K (M.h (X.dst e)) := by
  have ml := metric_chart (X.left e).chart (M.metric (X.src e))
  rw [M.g.property e] at ml
  exact ml.inverse_unique (metric_chart (X.right e).chart (M.metric (X.dst e)))

theorem half_match (e : W) :
    (X.left e).f (M.half (X.src e)) = (X.right e).f (M.half (X.dst e)) :=
  half_unique (by rw [← map_add, M.two, map_one]) (by rw [← map_add, M.two, map_one])

def gamma (p : U) := christoffel (X.patch p).d (M.g.val p) (M.h p) (M.half p)

theorem connection_match (e : W) :
    pullConnection (X.overlap e).d (X.left e).f (X.left e).J (X.left e).K (M.gamma (X.src e)) =
    pullConnection (X.overlap e).d (X.right e).f (X.right e).J (X.right e).K (M.gamma (X.dst e)) := by
  unfold gamma
  rw [(X.left e).connection (M.metric _) (M.two _), (X.right e).connection (M.metric _) (M.two _),
    M.g.property e, M.inverse_match e, M.half_match e]

def riem (p : U) := curvature (X.patch p).d (M.gamma p)

theorem riemann_match (e : W) :
    (X.left e).pullR (M.riem (X.src e)) = (X.right e).pullR (M.riem (X.dst e)) := by
  unfold riem
  rw [(X.left e).curvature, (X.right e).curvature, M.connection_match e]

def ricciTensor : X.Tensor := by
  refine ⟨fun p ↦ ricci (M.riem p), ?_⟩
  intro e
  dsimp only [riem, gamma]
  rw [← ricci_covariance (X.left e).chart (X.overlap e).partials (M.metric _) (M.two _),
      ← ricci_covariance (X.right e).chart (X.overlap e).partials (M.metric _) (M.two _),
      M.g.property e, M.inverse_match e, M.half_match e]

def scalarCurvature : X.Scalar := by
  refine ⟨fun p ↦ trace (M.h p) (M.ricciTensor.val p), ?_⟩
  intro e
  dsimp only
  rw [← trace_chart (X.left e).chart, ← trace_chart (X.right e).chart,
      M.ricciTensor.property e, M.inverse_match e]

/-- The geometric side, with the cosmological term, as a section. -/
def einsteinTensor (Λ : X.Scalar) : X.Tensor := by
  refine ⟨fun p ↦ einstein (M.g.val p) (M.h p) (M.ricciTensor.val p) (M.half p) (Λ.val p), ?_⟩
  intro e
  dsimp only
  rw [← einstein_chart (X.left e).chart, ← einstein_chart (X.right e).chart,
      M.g.property e, M.inverse_match e, M.ricciTensor.property e, M.half_match e, Λ.property e]

theorem field_iff (Λ κ : X.Scalar) (T : X.Tensor) :
    M.einsteinTensor Λ = X.scale κ T ↔
    ∀ p, Field (M.g.val p) (M.h p)
      (ricci (curvature (X.patch p).d (christoffel (X.patch p).d (M.g.val p) (M.h p) (M.half p))))
      (T.val p) (M.half p) (Λ.val p) (κ.val p) := by
  constructor
  · intro eq p i j
    exact congrArg (fun t : X.Tensor ↦ t.val p i j) eq
  · intro hf
    exact Subtype.ext (funext fun p ↦ funext fun i ↦ funext fun j ↦ hf p i j)

end Geometry
end Atlas
end GR
