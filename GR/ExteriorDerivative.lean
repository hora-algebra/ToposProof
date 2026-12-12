import GR.FormComparison

/-!
# Exterior differentiation by infinitesimal coefficients

On a chart the coefficients of d are alternating sums of slopes along
the standard infinitesimal paths. The comparison with real forms proves
alternation, the chain law and d² = 0. All conclusions about path forms
are equalities at every stage.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth
open scoped ContDiff Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {U : Domain I} {V : Domain J} {n : ℕ}

def exteriorTensor (a : Form (openSpace U) n) : Tensor (openSpace U) (Fin (n+1)) :=
  Tensor.assemble fun r => ∑ k : Fin (n+1),
    (-1 : Functions U) ^ k.val * Synthetic.diff (r k) (Tensor.read a.val (k.removeNth r))

theorem regular_d (a : Form (openSpace U) n) :
    ContDiffOn ℝ ∞ (extDeriv (ordinary a)) U.carrier := by
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=n) ℝ (I → ℝ) ℝ
  have h : ContDiffOn ℝ ∞ (L ∘ fderiv ℝ (ordinary a)) U.carrier :=
    L.contDiff.comp_contDiffOn (((contDiffOn_infty_iff_fderiv_of_isOpen U.isOpen).mp (regular a)).2)
  exact h

theorem derivative_component (a : Form (openSpace U) n) (r : Fin n → I) (i : I)
    (x : Point U) :
    character (X:=openSpace U) (bodyPoint x) (Synthetic.diff i (Tensor.read a.val r)) =
      fderiv ℝ (fun y => ordinary a y (fun k => dir (r k))) x.val (dir i) := by
  let f := (smoothEquiv U).symm (Tensor.read a.val r)
  have e : Tensor.read a.val r = smoothEquiv U f :=
    ((smoothEquiv U).apply_symm_apply _).symm
  rw [e, diff_eq, body_eval, d_apply, derivative_ext f (F:=fun y => ordinary a y (fun k => dir (r k))) (component_at a r)]

theorem exterior_comparison (a : Form (openSpace U) n) :
    exteriorTensor a = (lift U (extDeriv (ordinary a)) (regular_d a)).val := by
  apply tensor_ext
  intro x r
  rw [← read_value, exteriorTensor, Tensor.read_assemble, map_sum]
  rw [show value (lift U (extDeriv (ordinary a)) (regular_d a)).val x _ = _ from
    lift_tensor_value U (extDeriv (ordinary a)) (regular_d a) x (fun k => dir (r k))]
  rw [extDeriv_apply (((regular a).contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt
    (by simp))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_neg, map_one, derivative_component]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

def exterior (a : Form (openSpace U) n) : Form (openSpace U) (n+1) :=
  ⟨exteriorTensor a, by rw [exterior_comparison]; exact (lift _ _ _).property⟩

theorem read_exterior (a : Form (openSpace U) n) (r : Fin (n+1) → I) :
    Tensor.read (exterior a).val r = ∑ k : Fin (n+1),
      (-1 : Functions U) ^ k.val * Synthetic.diff (r k) (Tensor.read a.val (k.removeNth r)) :=
  congrFun (Tensor.read_assemble _) r

theorem ordinary_d (a : Form (openSpace U) n) (x : Point U) :
    ordinary (exterior a) x.val = extDeriv (ordinary a) x.val := by
  have e : exterior a = lift U (extDeriv (ordinary a)) (regular_d a) :=
    Subtype.ext (exterior_comparison a)
  rw [e, lift_apply]

theorem d_d (a : Form (openSpace U) n) :
    exterior (exterior a) = zero (openSpace U) (n+2) := by
  apply ext
  intro x
  have h : ordinary (exterior a) =ᶠ[𝓝 x.val] extDeriv (ordinary a) := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact ordinary_d a ⟨y,hy⟩
  rw [ordinary_d, h.extDeriv_eq,extDeriv_extDeriv_apply
    ((regular a).contDiffAt (U.isOpen.mem_nhds x.property)) (by simp),ordinary_at]
  ext v
  exact (fibre_apply (zero (openSpace U) (n+2)) x v).symm

theorem d_pull (F : Morph (openSpace U) (openSpace V)) (b : Form (openSpace V) n) :
    exterior (pull (Tensor.chart_fans V) F b) =
      pull (Tensor.chart_fans V) F (exterior b) := by
  obtain ⟨f,rfl⟩ := full F
  apply ext
  intro x
  have e : ordinary (pull (Tensor.chart_fans V) (realizeMap f) b) =ᶠ[𝓝 x.val]
      fun y => (ordinary b (f.fn y)).compContinuousLinearMap (fderiv ℝ f.fn y) := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact pull_at f b ⟨y,hy⟩
  rw [ordinary_d, e.extDeriv_eq, pull_at]
  have h := (regular b).contDiffAt (V.isOpen.mem_nhds (f.into x.property))
  rw [extDeriv_pullback (h.differentiableAt (by simp))
    (f.smooth.contDiffAt (U.isOpen.mem_nhds x.property)) (by simp)]
  exact congrArg (fun v : Alt J (n+1) => v.compContinuousLinearMap (fderiv ℝ f.fn x.val))
    (ordinary_d b (f.atPt x)).symm

end GR.Synthetic.Form
