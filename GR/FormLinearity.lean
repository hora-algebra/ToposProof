import GR.SheafWedge

/-!
# Linearity of path forms

The module operations are pointwise at each stage, including the
associated sheaf. Pullback preserves both operations. The exterior
derivative is real linear.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth
open scoped Topology
universe u
variable {X : Space.{u}} {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

def plus (a b : Form X n) : Form X n := by
  refine ⟨⟨a.val.val + b.val.val,?_⟩,?_⟩
  · intro A L _ h x c v
    change a.val.val.val A _ + b.val.val.val A _ =
      ∑ r, _ * (a.val.val.val A _ + b.val.val.val A _)
    rw [a.val.property h, b.val.property h]
    simp only [mul_add,Finset.sum_add_distrib]
  · intro A z i j h e
    exact (congrArg₂ (· + ·) (a.property z h e) (b.property z h e)).trans (zero_add _)

def times (r : ℝ) (a : Form X n) : Form X n := by
  refine ⟨⟨⟨fun A z => A.scalar r * a.val.val.val A z, fun _ _ φ z =>
    (map_mul φ.hom _ _).trans (congrArg₂ (· * ·) (φ.real r) (a.val.val.property _ _ φ z))⟩,
    ?_⟩,?_⟩
  · intro A L _ h x c v
    simp only [a.val.property h x c v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro A z i j h e
    exact (congrArg (A.scalar r * ·) (a.property z h e)).trans (mul_zero _)

theorem ordinary_plus (a b : Form (openSpace U) n) (x : Point U) :
    ordinary (plus a b) x.val = ordinary a x.val + ordinary b x.val := by
  rw [ordinary_at,ordinary_at,ordinary_at]
  ext v
  change fibre _ x v = fibre a x v + fibre b x v
  rw [fibre_apply,fibre_apply,fibre_apply]
  rfl

theorem ordinary_times (a : Form (openSpace U) n) (r : ℝ) (x : Point U) :
    ordinary (times r a) x.val = r • ordinary a x.val := by
  rw [ordinary_at,ordinary_at]
  ext v
  change fibre _ x v = r * fibre a x v
  rw [fibre_apply,fibre_apply]
  rfl

theorem d_plus (a b : Form (openSpace U) n) :
    exterior (plus a b) = plus (exterior a) (exterior b) := by
  apply ext
  intro x
  have h : ordinary (plus a b) =ᶠ[𝓝 x.val] ordinary a + ordinary b := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact ordinary_plus a b ⟨y,hy⟩
  rw [ordinary_d,h.extDeriv_eq,ordinary_plus,ordinary_d,ordinary_d]
  exact extDeriv_add (((regular a).contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt
    (by simp)) (((regular b).contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp))

theorem d_times (r : ℝ) (a : Form (openSpace U) n) :
    exterior (times r a) = times r (exterior a) := by
  apply ext
  intro x
  have h : ordinary (times r a) =ᶠ[𝓝 x.val] r • ordinary a := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact ordinary_times a r ⟨y,hy⟩
  rw [ordinary_d,h.extDeriv_eq,ordinary_times,ordinary_d,extDeriv_smul]

end GR.Synthetic.Form
