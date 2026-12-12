import GR.OpenLorentz

/-!
# Diagonal charts

The signs are conditions only on real readings. Invertibility is a
separate identity in the ring of smooth natural scalars.
-/
noncomputable section
namespace GR
open PerfectPairing
variable {R I : Type*} [CommRing R] [DecidableEq I]

def diag (g : I → R) (i j : I) := if i = j then g i else 0

theorem diag_symm (g : I → R) (i j : I) : diag g i j = diag g j i := by
  by_cases e : i = j
  · subst j; rfl
  simp [diag,e,Ne.symm e]

variable [Fintype I]

theorem diag_metric {g h : I → R} (e : ∀ i, g i * h i = 1) : Metric (diag g) (diag h) where
  symm := diag_symm _
  invSymm := diag_symm _
  inv i j := by
    simp [diag,ite_mul,mul_ite]
    split
    · subst j; exact e _
    · rfl

theorem diag_gram (g v w : I → R) : gram (diag g) v w = ∑ i, v i * w i * g i := by
  simp [gram,diag,mul_ite]

theorem diag_trace (h : I → R) (t : I → I → R) : trace (diag h) t = ∑ i, h i * t i i := by
  simp [trace,diag,ite_mul]

theorem diag_christoffel (d : I → R → R) (g h : I → R) (q : R) (a i j : I) :
    christoffel d (diag g) (diag h) q a i j =
      h a * (q * (d i (diag g j a) + d j (diag g i a) - d a (diag g i j))) := by
  unfold christoffel
  simp [diag,ite_mul]

namespace Synthetic.Patch
open GR.Smooth Cubical
variable {U : Domain Four} {g : Four → Functions U}

def scale (c : Four → ℝ) : (Four → ℝ) →ₗ[ℝ] (Four → ℝ) where
  toFun v i := c i * v i
  map_add' v w := by ext; simp [mul_add]
  map_smul' a v := by ext; simp; ring

theorem normalized (z : ℝ) (p : 0 < z) (u v : ℝ) :
    (√z)⁻¹ * u * ((√z)⁻¹ * v) * z = u * v := by
  have h := Real.sqrt_pos.mpr p
  field_simp
  rw [Real.sq_sqrt p.le]
  ring

theorem diagonal_lorentz
    (e : ∀ x : Point U, sample x (g 0) < 0 ∧ 0 < sample x (g 1) ∧
      0 < sample x (g 2) ∧ 0 < sample x (g 3)) : LorentzChart (diag g) := by
  intro x
  let z i := sample x (g i)
  let c (i : Four) := (√(if i = 0 then -z i else z i))⁻¹
  have neg : 0 < -z 0 := neg_pos.mpr (e x).1
  obtain ⟨_,a,b,d⟩ := e x
  apply signature_of_map _ (scale c)
  intro v w
  have eq : (fun i j => sample x (diag g i j)) = diag z := by
    funext i j
    by_cases h : i = j <;> simp [diag,z,h]
  rw [eq,diag_gram,Fin.sum_univ_four]
  have en := normalized _ neg (v 0) (w 0)
  rw [mul_neg,neg_eq_iff_eq_neg] at en
  simp only [scale,LinearMap.coe_mk,AddHom.coe_mk,c,minkowski]
  norm_num
  rw [en,normalized _ a,normalized _ b,normalized _ d]

end Synthetic.Patch
end GR
