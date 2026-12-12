import GR.SmoothMap
import GR.Geodesic
import Mathlib.Analysis.Calculus.MeanValue

/-! Real causal inequalities are imposed only after passing to smooth
real charts. A worldline uses an open set in one-dimensional space. -/
noncomputable section
namespace GR.Smooth

variable {I : Type} [Fintype I] [DecidableEq I] {U V : Domain I}

def pairing (g : I → I → Fn U) (x : Point U) (v w : I → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * w j * eval x (g i j)

theorem Map.push_expand (F : Map U V) (x : Point U) (v : I → ℝ) (a : I) :
    F.push x v a = ∑ i, v i * eval x (F.jac a i) := by
  simp only [jac_apply]
  exact expand ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) a).comp
    (fderiv ℝ F.fn x.val)) v

omit [DecidableEq I] in
private theorem exchange (B : I → I → I → I → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, B a b i j = ∑ i, ∑ j, ∑ a, ∑ b, B a b i j := by
  have step (G : I → I → I → ℝ) :
      ∑ a, ∑ b, ∑ i, G a b i = ∑ i, ∑ a, ∑ b, G a b i := by
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  rw [step]
  apply Finset.sum_congr rfl
  intro i _
  rw [step]

theorem pairing_pull (F : Map U V) (g : I → I → Fn V) (x : Point U) (v w : I → ℝ) :
    pairing (pull F.pullback F.jac g) x v w =
    pairing g (F.atPt x) (F.push x v) (F.push x w) := by
  simp only [pairing, pull, map_sum, map_mul, Map.pull_apply, Map.push_expand,
    Finset.mul_sum, Finset.sum_mul]
  rw [exchange]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- With signature (-,+,+,+), a strict time orientation test excludes
the zero vector. The observer is supplied at the same point. -/
def FutureCausal (g : I → I → Fn U) (x : Point U) (u v : I → ℝ) : Prop :=
  pairing g x u u < 0 ∧ pairing g x v v ≤ 0 ∧ pairing g x u v < 0

theorem future_iff (F : Map U V) (g : I → I → Fn V) (x : Point U) (u v : I → ℝ) :
    FutureCausal (pull F.pullback F.jac g) x u v ↔
    FutureCausal g (F.atPt x) (F.push x u) (F.push x v) := by
  simp only [FutureCausal, pairing_pull]

theorem locally_constant {f : Fn U} (hf : ∀ i, d i f = 0)
    (conn : IsPreconnected U.carrier) (x y : Point U) : eval x f = eval y f := by
  have hz : U.carrier.EqOn (fderiv ℝ (extFn f.val)) 0 := by
    intro p hp
    apply ContinuousLinearMap.ext
    intro v
    have e (i : I) : fderiv ℝ (extFn f.val) p (dir i) = 0 := by
      rw [← d_apply i f (⟨p,hp⟩ : Point U), hf, map_zero]
    rw [expand]
    simp [e]
  have h := U.isOpen.is_const_of_fderiv_eq_zero conn
    (fun p hp => (diff f ⟨p,hp⟩).differentiableWithinAt) hz x.property y.property
  rw [ext_val, ext_val] at h
  exact h

variable {T : Domain Unit}

def worldline (c : Map T U) : Curve (d (U:=U)) (Fn T) where
  pull := c.pullback
  dt := partials.additive ()
  prod := partials.mul ()
  v a := c.jac a ()
  chain f := by
    change d () (c.pullback f) = _
    rw [c.chain]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem norm_speed (c : Map T U) (g : I → I → Fn U) (t : Point T) :
    eval t ((worldline c).speedSq g) =
      pairing g (c.atPt t) (c.push t (dir ())) (c.push t (dir ())) := by
  simp only [worldline, Curve.speedSq, pairing, map_sum, map_mul, Map.pull_apply, Map.jac_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem geodesic_norm {g h : I → I → Fn U} (m : Metric g h) (c : Map T U)
    (geo : (worldline c).Geodesic (christoffel d g h (C U (1/2))))
    (conn : IsPreconnected T.carrier) (t s : Point T) :
    pairing g (c.atPt t) (c.push t (dir ())) (c.push t (dir ())) =
    pairing g (c.atPt s) (c.push s (dir ())) (c.push s (dir ())) := by
  have two : C U (1/2) + C U (1/2) = 1 := by
    rw [← map_add, show (1/2:ℝ) + 1/2 = 1 by norm_num, map_one]
  rw [← norm_speed, ← norm_speed]
  refine locally_constant (fun _ => ?_) conn t s
  exact (worldline c).speedSq_conserved m two (christoffel_torsionFree m d _)
    (christoffel_compatible m d two) geo

end GR.Smooth
