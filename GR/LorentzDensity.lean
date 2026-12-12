import GR.VolumeFlux
import GR.TimeOrientation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The positive Lorentzian volume density

Signature is tested on real reductions. The determinant is strictly
negative there, and its negative admits a unique smooth positive square
root. The square identity holds on all generalized points.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth
open scoped ContDiff Matrix

def lorentzDiagonal : Matrix Four Four ℝ :=
  Matrix.diagonal (fun i => if i = 0 then -1 else 1)

theorem diagonal_value (i j : Four) : minkowski (dir i) (dir j) = lorentzDiagonal i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [minkowski,dir,Pi.single_apply,lorentzDiagonal,Matrix.diagonal_apply]

theorem signature_det (b : Matrix Four Four ℝ) (h : Signature (fun ij => b ij.1 ij.2)) :
    b.det < 0 := by
  obtain ⟨E,e⟩ := h
  let B : Matrix Four Four ℝ := Matrix.of (fun i => E (dir i))
  have m : B * (b * Bᵀ) = lorentzDiagonal := by
    ext i j
    rw [← diagonal_value, ← e]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,B,Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have l : B.det ^ 2 * b.det = -1 := by
    calc
      _ = (B * (b * Bᵀ)).det := by rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose];ring
      _ = -1 := by rw [m,lorentzDiagonal,Matrix.det_diagonal,Fin.prod_univ_four];norm_num
  exact neg_of_mul_neg_right (l.trans_lt neg_one_lt_zero) (sq_nonneg _)

variable {U : Domain Four} {g : Four → Four → Functions U}

def LorentzChart (g : Four → Four → Functions U) : Prop :=
  ∀ x : Point U, Signature (fun ij => sample x (g ij.1 ij.2))

theorem negative_det (h : LorentzChart g) (x : Point U) :
    0 < sample x (-(Matrix.of g).det) := by
  rw [map_neg,RingHom.map_det,neg_pos]
  exact signature_det _ (h x)

def positiveDensity (h : LorentzChart g) : Functions U :=
  smoothEquiv U (mk U (fun x => √(readout (-(Matrix.of g).det) x))
    ((readout_smooth _).sqrt (fun x hx =>
      (readout_at _ ⟨x,hx⟩).trans_ne (negative_det h ⟨x,hx⟩).ne')))

theorem density_value (h : LorentzChart g) (x : Point U) :
    sample x (positiveDensity h) = √(sample x (-(Matrix.of g).det)) := by
  unfold positiveDensity
  change eval x ((smoothEquiv U).symm (smoothEquiv U _)) = _
  rw [RingEquiv.symm_apply_apply,← readout_at]
  rfl

theorem density_positive (h : LorentzChart g) (x : Point U) :
    0 < sample x (positiveDensity h) := by
  rw [density_value]
  exact Real.sqrt_pos_of_pos (negative_det h x)

theorem density_square (h : LorentzChart g) :
    positiveDensity h ^ 2 = -(Matrix.of g).det := by
  apply sample_ext
  intro x
  rw [map_pow,density_value,Real.sq_sqrt (negative_det h x).le]

theorem density_unique (h : LorentzChart g) {r : Functions U}
    (s : r^2 = -(Matrix.of g).det) (p : ∀ x : Point U, 0 < sample x r) :
    r = positiveDensity h := by
  apply sample_ext
  intro x
  rw [density_value,← s,map_pow,Real.sqrt_sq (p x).le]

end GR.Synthetic.Cubical
