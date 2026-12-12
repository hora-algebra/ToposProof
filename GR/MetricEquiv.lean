import GR.PathMetric

/-!
# From perfect pairings of paths to ordinary smooth metrics and back

Testing all covectors at the generic point of each chart provides the
smooth inverse metric in one step. Conversely, any matching atlas metric
gives a perfect pairing at every generalized point by scalar extension.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold Fan
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A : Stage} {p : M}

def localFrame (x : Here I p A) : Frame (X:=glued I M) ((into I p).app x) I where
  basis := (tangentChart x).symm.trans (coords x)
  linear {L} _ h c v i := by
    let w (j : L) := (tangentChart x).symm (v j)
    have e : combine h c v =
        tangentChart x (combine (chart_limits _ _) c w) := by
      have a : (fun k => push (into I p) (w k)) = v :=
        funext fun j => (tangentChart x).apply_symm_apply (v j)
      exact ((Fan.linear (chart_limits _ _) h (into I p) c w).trans
        (congrArg (combine h c) a)).symm
    rw [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact combine_coords x c w i

variable [DecidableEq I]

def atMatrix (g : Bilinear (glued I M)) (x : Here I p A) (i j : I) : A.ring :=
  character (X:=chartSpace I p) x ((bilinear I M g).val p i j)

theorem metric_at (g : Bilinear (glued I M)) (x : Here I p A) :
    AtMetric g ((into I p).app x) ↔ ∃ k, Metric (atMatrix g x) k := by
  refine Frame.criterion (localFrame x) g (atMatrix g x) ?_ (glued_fan I M _ _)
  intro v w
  obtain ⟨a,rfl⟩ := (tangentChart x).surjective v
  obtain ⟨b,rfl⟩ := (tangentChart x).surjective w
  have e (t : TangentAt (chartSpace I p) x) :
      (localFrame x).basis (tangentChart x t) = coords x t :=
    congrArg (coords x) ((tangentChart x).symm_apply_apply _)
  rw [e,e]
  exact pairing_at g x a b

theorem generic_inverse (g : Bilinear (glued I M)) (h : IsMetric g) (p : M) :
    ∃ k, Metric ((bilinear I M g).val p) k := by
  let U := Smooth.Manifold.patch I p
  let z : Here I p (chartStage U) := genericPoint U
  obtain ⟨k,m⟩ := (metric_at g z).mp (h _ _)
  have n := PerfectPairing.map m (smoothEquiv U).toRingHom
  have e : (fun i j => (smoothEquiv U).toRingHom (atMatrix g z i j)) =
      (bilinear I M g).val p := by
    funext i j
    exact (smoothEquiv U).apply_symm_apply ((bilinear I M g).val p i j)
  rw [e] at n
  exact ⟨_,n⟩

def fromPaths (g : MetricTensor (glued I M)) : (atlas I M).Geometry where
  g := bilinear I M g.val
  h p := (generic_inverse g.val g.property p).choose
  metric p := (generic_inverse g.val g.property p).choose_spec
  half p := smoothEquiv _ (C (Smooth.Manifold.patch I p) (1/2))
  two p := by
    let U := Smooth.Manifold.patch I p
    change smoothEquiv U (C U (1/2)) + smoothEquiv U (C U (1/2)) = (1 : Functions U)
    rw [← map_add, ← map_add, show (1/2:ℝ) + 1/2 = 1 by norm_num, map_one, map_one]

def toPaths (m : (atlas I M).Geometry) : MetricTensor (glued I M) := by
  refine ⟨(bilinear I M).symm m.g,?_⟩
  intro A x
  obtain ⟨p,z,rfl⟩ := representatives x
  rw [metric_at]
  unfold atMatrix
  rw [Equiv.apply_symm_apply]
  exact ⟨_, PerfectPairing.map (m.metric p) (character (X:=chartSpace I p) z)⟩

variable (I M)

def metricEquiv : MetricTensor (glued I M) ≃ (atlas I M).Geometry where
  toFun := fromPaths
  invFun := toPaths
  left_inv g := Subtype.ext ((bilinear I M).symm_apply_apply g.val)
  right_inv m := Atlas.Geometry.determine ((bilinear I M).apply_symm_apply m.g)

def ordinaryMetric : MetricTensor (glued I M) ≃ (classicalAtlas I M).Geometry :=
  (metricEquiv I M).trans (presentation I M).geometry.symm

end GR.Synthetic.Spacetime
