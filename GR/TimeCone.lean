import GR.PathOrientation

/-!
# The observer-independent future cone

Strict negativity of the mixed pairing of two timelike vectors is
equivalent to equality of their future causal cones. The proof also
applies when the third vector is null. It tests real reductions only.
-/
noncomputable section
namespace GR.Synthetic
namespace Cone

def spatial (v w : Four → ℝ) : ℝ :=
  v 1 * w 1 + v 2 * w 2 + v 3 * w 3

theorem split (v w : Four → ℝ) :
    minkowski v w = spatial v w - v 0 * w 0 := by
  unfold minkowski spatial
  ring

theorem spatial_nonneg (v : Four → ℝ) : 0 ≤ spatial v v := by
  unfold spatial
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

theorem lagrange (v w : Four → ℝ) : spatial v w ^ 2 ≤ spatial v v * spatial w w := by
  have h := add_nonneg (add_nonneg (sq_nonneg (v 1 * w 2 - v 2 * w 1))
    (sq_nonneg (v 1 * w 3 - v 3 * w 1))) (sq_nonneg (v 2 * w 3 - v 3 * w 2))
  unfold spatial
  linarith

private theorem strict_sign {x y : ℝ} (h : x^2 < y^2) : x - y < 0 ↔ 0 < y := by
  have q : 0 < (y - x) * (y + x) := by nlinarith
  rcases mul_pos_iff.mp q with ⟨a,b⟩ | ⟨a,b⟩
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith

theorem time_sign {u v : Four → ℝ} (hu : minkowski u u < 0) (hv : minkowski v v ≤ 0) :
    minkowski u v < 0 ↔ 0 < u 0 * v 0 := by
  rw [split] at hu hv ⊢
  by_cases h : v 0 = 0
  · have e : spatial v v = 0 := le_antisymm (by simpa [h] using hv) (spatial_nonneg v)
    have b := lagrange u v
    rw [e, mul_zero] at b
    have c : spatial u v = 0 := by nlinarith
    simp [h,c]
  · apply strict_sign
    have l : spatial u u < u 0 * u 0 := sub_neg.mp hu
    have r : spatial v v ≤ v 0 * v 0 := sub_nonpos.mp hv
    apply (lagrange u v).trans_lt
    calc
      _ ≤ spatial u u * (v 0 * v 0) := mul_le_mul_of_nonneg_left r (spatial_nonneg u)
      _ < (u 0 * u 0) * (v 0 * v 0) := mul_lt_mul_of_pos_right l (mul_self_pos.mpr h)
      _ = (u 0 * v 0)^2 := by ring

theorem change {u w v : Four → ℝ} (hu : minkowski u u < 0) (hw : minkowski w w < 0)
    (same : minkowski u w < 0) (hv : minkowski v v ≤ 0) :
    minkowski u v < 0 ↔ minkowski w v < 0 := by
  rw [time_sign hu hw.le] at same
  rw [time_sign hu hv, time_sign hw hv]
  rcases mul_pos_iff.mp same with ⟨a,b⟩ | ⟨a,b⟩
  · rw [mul_pos_iff_of_pos_left a, mul_pos_iff_of_pos_left b]
  · simp [mul_pos_iff, a, b, not_lt.mpr a.le, not_lt.mpr b.le]

end Cone

open Fan
universe u
variable {X : Space.{u}} {A : Stage} {x : X.obj A}

def Future (g : Bilinear X) (o : VectorField X) (a : A.ring →+* ℝ)
    (v : TangentAt X x) : Prop :=
  a (g.value v v) ≤ 0 ∧ a (g.value (o.value x) v) < 0

def Cooriented (g : Bilinear X) (u w : VectorField X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (a : A.ring →+* ℝ), a ∈ A.faces →
    a (g.value (u.value x) (w.value x)) < 0

def SameFuture (g : Bilinear X) (u w : VectorField X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (a : A.ring →+* ℝ), a ∈ A.faces →
    ∀ v : TangentAt X x, (Future g u a v ↔ Future g w a v)

def MinkowskiAt (g : Bilinear X) (x : X.obj A) (a : A.ring →+* ℝ) : Prop :=
  ∃ f : TangentAt X x → Four → ℝ, ∀ v w, a (g.value v w) = minkowski (f v) (f w)

theorem cooriented_iff {g : Bilinear X} {u w : VectorField X}
    (h : ∀ (A : Stage) (x : X.obj A) (a : A.ring →+* ℝ), a ∈ A.faces → MinkowskiAt g x a)
    (hu : Observer g u) (hw : Observer g w) :
    Cooriented g u w ↔ SameFuture g u w := by
  constructor
  · intro same A x a ha v
    obtain ⟨f,hf⟩ := h A x a ha
    have b := hu A x a ha
    have c := hw A x a ha
    have e := same A x a ha
    unfold Future
    simp only [hf] at b c e ⊢
    exact and_congr_right fun hv => Cone.change b c e hv
  · intro same A x a ha
    have k := hw A x a ha
    exact ((same A x a ha (w.value x)).mpr ⟨k.le,k⟩).2

namespace Spacetime
open scoped ContDiff Manifold
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

theorem minkowski_at (g : MetricTensor (glued Four M)) (h : LorentzSignature g.val)
    (A : Stage) (x : (glued Four M).obj A) (a : A.ring →+* ℝ) (ha : a ∈ A.faces) :
    MinkowskiAt g.val x a := by
  obtain ⟨p,z,rfl⟩ := representatives x
  obtain ⟨E,e⟩ := (lorentz_paths g).mp h p A z a ha
  refine ⟨fun v => E.symm (a ∘ (localFrame z).basis v),fun v w => ?_⟩
  rw [local_gram, ← e, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [PerfectPairing.gram, atMatrix, map_sum, map_mul, Function.comp_apply]
  rfl

theorem future_eq (g : MetricTensor (glued Four M)) (h : LorentzSignature g.val)
    {u w : VectorField (glued Four M)} (hu : Observer g.val u) (hw : Observer g.val w) :
    Cooriented g.val u w ↔ SameFuture g.val u w :=
  cooriented_iff (minkowski_at g h) hu hw

end Spacetime
end GR.Synthetic
