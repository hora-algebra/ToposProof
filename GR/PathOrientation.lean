import GR.ReducedFrame

/-!
# An intrinsic observer and Lorentz frame test on the glued spacetime
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold Fan
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A : Stage} {p : M}

theorem local_gram (g : Bilinear (glued I M)) (x : Here I p A)
    (v w : TangentAt (glued I M) ((into I p).app x)) :
    Bilinear.value g v w =
      PerfectPairing.gram (atMatrix g x) ((localFrame x).basis v) ((localFrame x).basis w) := by
  obtain ⟨a,rfl⟩ := (tangentChart x).surjective v
  obtain ⟨b,rfl⟩ := (tangentChart x).surjective w
  have e (t : TangentAt (chartSpace I p) x) :
      (localFrame x).basis (tangentChart x t) = coords x t :=
    congrArg (coords x) ((tangentChart x).symm_apply_apply _)
  rw [e,e]
  exact pairing_at g x a b

theorem field_coords (v : VectorField (glued I M)) (x : Here I p A) (i : I) :
    (localFrame x).basis (v.value ((into I p).app x)) i =
      character (X:=chartSpace I p) x ((vectorFields I M v).val p i) := by
  have e : v.value ((into I p).app x) = tangentChart x ((localField v p).value x) :=
    Subtype.ext (lifted_spec v p x).symm
  rw [e]
  exact congrArg (fun t => coords x t i)
    ((tangentChart x).symm_apply_apply ((localField v p).value x))

theorem pair_field (g : Bilinear (glued I M)) (v w : VectorField (glued I M)) (x : Here I p A) :
    Bilinear.value g (v.value ((into I p).app x)) (w.value ((into I p).app x)) =
    character (X:=chartSpace I p) x ((Atlas.pair (bilinear I M g)
      (vectorFields I M v) (vectorFields I M w)).val p) := by
  rw [local_gram]
  simp only [PerfectPairing.gram, field_coords, atMatrix]
  have transport {R : Type 1} [CommRing R] (f : R →+* A.ring)
      (a b : I → R) (c : I → I → R) :
      (∑ i, ∑ j, f (a i) * f (b j) * f (c i j)) = f (∑ i, ∑ j, a i * b j * c i j) := by
    simp only [map_sum, map_mul]
  exact transport (character (X:=chartSpace I p) x) ((vectorFields I M v).val p)
    ((vectorFields I M w).val p) ((bilinear I M g).val p)

end GR.Synthetic.Spacetime

namespace GR.Synthetic.Spacetime
open Fan
open scoped ContDiff Manifold
universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (Four → ℝ) M] [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

theorem lorentz_paths (g : MetricTensor (glued Four M)) :
    LorentzSignature g.val ↔ LorentzD (fromPaths g) := by
  constructor
  · intro h p A x a ha
    exact (signature_criterion (localFrame x) g.val (atMatrix g.val x) (local_gram g.val x)
      a ha (glued_fan Four M _ _)).mp (h _ _ a ha)
  · intro h A y a ha
    obtain ⟨p,x,rfl⟩ := representatives y
    exact (signature_criterion (localFrame x) g.val (atMatrix g.val x) (local_gram g.val x)
      a ha (glued_fan Four M _ _)).mpr (h p A x a ha)

theorem observer_paths (g : MetricTensor (glued Four M)) (v : VectorField (glued Four M)) :
    Observer g.val v ↔ TimelikeD (fromPaths g) (vectorFields Four M v) := by
  constructor
  · intro h p A x a ha
    have e := h A ((into Four p).app x) a ha
    rw [pair_field] at e
    exact e
  · intro h A y a ha
    obtain ⟨p,x,rfl⟩ := representatives y
    rw [pair_field]
    exact h p A x a ha

end GR.Synthetic.Spacetime
