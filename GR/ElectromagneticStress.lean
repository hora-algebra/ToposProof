import GR.ElectromagneticSquare

/-!
# Characterization of electromagnetic stress

The quadratic pairing, its metric contraction and the trace adjustment
determine the stress uniquely by path tests. Existence uses the overlap
law and proves that the matched stress is the intrinsic one.
-/
noncomputable section
namespace GR.Synthetic
open Fan
open scoped ContDiff Manifold
universe u
variable {X : Space.{u}}

def ElectromagneticStress (g F t : Bilinear X) : Prop :=
  ∃ (Q : Bilinear X) (s : Scalar X), FieldSquare g F Q ∧ Contraction g Q s ∧
    Balance Q g t (-(half X * half X * s)) 1

theorem ElectromagneticStress.unique {g : MetricTensor X} (fr : Framed X)
    {F t z : Bilinear X} (h : ElectromagneticStress g.val F t)
    (k : ElectromagneticStress g.val F z) : t = z := by
  obtain ⟨Q,s,a,b,c⟩ := h
  obtain ⟨P,r,l,m,n⟩ := k
  have q := FieldSquare.unique (g:=g) fr a l
  subst P
  have e := contraction_unique (g:=g) fr b m
  subst r
  apply Bilinear.ext
  intro A x v w
  have d := (c A x v w).symm.trans (n A x v w)
  change 1 * t.value v w = 1 * z.value v w at d
  simpa only [one_mul] using d

namespace Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M)) (t : Bilinear (glued I M))

def contractionSection : (atlas I M).Scalar :=
  ⟨fun p => trace ((fromPaths g).h p) ((bilinear I M t).val p), by
    intro a
    rw [← trace_chart ((atlas I M).left a).chart,← trace_chart ((atlas I M).right a).chart,
      (fromPaths g).inverse_match,(bilinear I M t).property]⟩

def metricTrace : Scalar (glued I M) := (globalScalars I M).symm (contractionSection g t)

theorem trace_contracts : Contraction g.val t (metricTrace g t) := by
  intro A x
  obtain ⟨q,z,rfl⟩ := representatives x
  have e : (metricTrace g t).val A ((into I q).app z) = trace (inverseAt g z) (atMatrix t z) := by
    change Grid.read z ((globalScalars I M (metricTrace g t)).val q) = _
    rw [metricTrace,Equiv.apply_symm_apply]
    let f : ((atlas I M).patch q).ring →+* A.ring := Grid.read z
    have tr (a b : I → I → ((atlas I M).patch q).ring) :
        f (trace a b) = trace (fun i j => f (a i j)) (fun i j => f (b i j)) := by
      simp only [trace,map_sum,map_mul]
    exact tr ((fromPaths g).h q) ((bilinear I M t).val q)
  rw [e]
  exact (localFrame z).contract (glued_fans I M) _ _ _ _ _
    (inverse_law g z) (local_gram g.val z) (local_gram t z)

variable (F : Form (glued I M) 2)

theorem stress_characterization :
    ElectromagneticStress g.val (Form.pairing F) (electromagnetic g F) := by
  let Q := fieldSquare g (Form.pairing F)
  refine ⟨Q,metricTrace g Q,field_square g _,trace_contracts g Q,?_⟩
  rw [balance_iff]
  intro q i j
  have eq : (bilinear I M Q).val q =
      maxwellSq ((fromPaths g).h q) ((bilinear I M (Form.pairing F)).val q) := by
    unfold Q fieldSquare
    rw [Equiv.apply_symm_apply]
    rfl
  have one : (globalScalars I M 1).val q = 1 := rfl
  have z (a : Scalar (glued I M)) :
      (globalScalars I M (-(half _ * half _ * a))).val q =
      -((globalScalars I M (half _)).val q * (globalScalars I M (half _)).val q *
        (globalScalars I M a).val q) := rfl
  rw [one,one_mul,z,half_local g,metricTrace,Equiv.apply_symm_apply,
    electromagnetic_components]
  change _ + -(_ * trace ((fromPaths g).h q) ((bilinear I M Q).val q)) * _ = _
  rw [eq]
  rfl

theorem unique_stress : ∃! t, ElectromagneticStress g.val (Form.pairing F) t :=
  ⟨_,stress_characterization g F, fun _ e =>
    ElectromagneticStress.unique (g:=g) (frames I M) e (stress_characterization g F)⟩

end Spacetime
end GR.Synthetic
