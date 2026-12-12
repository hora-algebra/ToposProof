import GR.ChainPairing
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.GroupTheory.Perm.Fin

/-!
# The coordinate volume and flux forms

Inserting a vector in the first slot of the standard volume gives the
signed coefficients of its flux form. The signs use precisely the same
ordered faces as cubical Stokes.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth
variable {n : ℕ}

def orientedVolume (n : ℕ) : Form.Alt (Fin n) n where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun v : Fin n → Coord n => (Matrix.of v).det)
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_apply j).comp (continuous_apply i)

theorem dir_basis : (dir : Fin n → Coord n) = ⇑(Pi.basisFun ℝ (Fin n)) :=
  (funext (Pi.basisFun_apply _ _)).symm

theorem oriented_basis : orientedVolume n dir = 1 := by
  change Matrix.detRowAlternating dir = (1 : ℝ)
  rw [← Pi.basisFun_det, dir_basis, Module.Basis.det_self]

theorem top_ext {a b : Form.Alt (Fin n) n} (e : a dir = b dir) : a = b := by
  rw [dir_basis] at e
  ext v
  change a.toAlternatingMap v = b.toAlternatingMap v
  rw [a.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n)),
    b.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n))]
  exact congrArg (fun c : ℝ => (c • (Pi.basisFun ℝ (Fin n)).det) v) e

theorem replace_axis (i : Fin n) (v : Coord n) :
    orientedVolume n (Function.update dir i v) = v i := by
  have h (k : Fin n) : (1 : Matrix (Fin n) (Fin n) ℝ) k = dir k := by
    funext j
    simp [dir,Pi.single_apply,Matrix.one_apply,eq_comm]
  have e : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℝ) k) = v := by
    funext j
    simp [Finset.sum_apply,h,dir,Pi.single_apply,mul_ite]
  have eq := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℝ) i v
  rw [e, Matrix.det_one, smul_eq_mul,mul_one] at eq
  change (Matrix.of (Function.update dir i v)).det = v i
  refine Eq.trans (congrArg Matrix.det ?_) eq
  ext k j
  by_cases l : k = i
  · subst k
    simp
  · simp [Function.update_of_ne l, Matrix.updateRow_ne l,h]

theorem volume_face (i : Fin (n+1)) (v : Coord (n+1)) :
    (orientedVolume (n+1)).curryLeft v (i.removeNth dir) = Box.sign i * v i := by
  let a := (orientedVolume (n+1)).toAlternatingMap
  change a (Fin.cons v (i.removeNth dir)) = _
  rw [a.map_congr_perm _ i.cycleRange,Fin.cons_comp_cycleRange,Fin.insertNth_removeNth,
    Fin.sign_cycleRange,show a (Function.update dir i v) = v i from replace_axis i v]
  change ((((-1 : ℤˣ) ^ i.val : ℤˣ) : ℤ) • v i) = _
  simp [Box.sign,zsmul_eq_mul]

end GR.Synthetic.Cubical
