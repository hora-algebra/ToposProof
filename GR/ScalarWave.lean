import GR.Scalar
import GR.WaveExample

/-! A massless scalar source for the Brinkmann family in the affine model. -/
namespace GR.Wave

variable {A : Type*} [CommRing A] {d : Fin 4 → A → A} {half : A}

/-- The null coordinate u has parallel differential. Its stress is du ⊗ du. -/
theorem null_coordinate (D : Partial d) (half H u : A) (v : d 1 H = 0)
    (du : ∀ i, d i u = if i = 0 then 1 else 0) :
    (∀ i j, hessian d (christoffel d (g H) (h H) half) u i j = 0) ∧
    (∀ i j, scalarStress d (g H) (h H) half u 0 i j =
      if i = 0 ∧ j = 0 then 1 else 0) := by
  have norm : trace (h H) (gradSq d u) = 0 := by
    simp [trace, gradSq, h, du]
  constructor
  · intro i j
    rw [connection d H half D v]
    unfold hessian
    have sec : d i (d j u) = 0 := by
      rw [du]
      split
      · exact D.one i
      · exact D.zero i
    rw [sec]
    simp [du, gamma]
  · intro i j
    rw [scalarStress, norm]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [gradSq, du, hi, hj]

/-- One may superpose an arbitrary transverse harmonic wave on the scalar source.
No division by the gravitational coupling is needed. -/
theorem scalar_wave (D : Partial d) (two : half + half = 1) (H κ x u : A)
    (v : d 1 H = 0) (harmonic : lap d H = 0) (constant : ∀ i, d i κ = 0)
    (dx : ∀ i, d i x = if i = 2 then 1 else 0)
    (du : ∀ i, d i u = if i = 0 then 1 else 0) :
    let P := H - κ * (x * x)
    let Γ := christoffel d (g P) (h P) half
    let T := scalarStress d (g P) (h P) half u 0
    let R := curvature d Γ
    Metric (g P) (h P) ∧ Lorentz (g P) ∧
      Field (g P) (h P) (ricci R) T half 0 κ ∧
      box d Γ (h P) u = 0 ∧ div d Γ (h P) T = 0 ∧
      T 0 0 = 1 ∧ ricci R 0 0 = κ := by
  let P := H - κ * (x * x)
  let Γ := christoffel d (g P) (h P) half
  have vp : d 1 P = 0 := by simp [P, D.sub, D.mul, v, dx, constant]
  have source : -(half * lap d P) = κ := by
    have laplace : lap d P = lap d H - (κ + κ) := by
      simp [P, lap, D.sub, D.mul, D.add, dx, constant]
      ring
    rw [laplace, harmonic]
    calc
      _ = (half + half) * κ := by ring
      _ = κ := by rw [two, one_mul]
  have Ric (i j : Fin 4) :
      ricci (curvature d Γ) i j = if i = 0 ∧ j = 0 then κ else 0 := by
    rw [ricci_formula d P half D vp two, source]
  have scal : trace (h P) (ricci (curvature d Γ)) = 0 := by
    simp [trace, Fin.sum_univ_four, Ric, h]
  obtain ⟨parallel, stress⟩ := null_coordinate D half P u vp du
  have massless : box d Γ (h P) u = 0 := by
    simp [box, trace, Γ, parallel]
  refine ⟨metric P, lorentz P half two, ?_, massless, ?_, ?_, ?_⟩
  · intro i j
    change einstein (g P) (h P) (ricci (curvature d Γ)) half 0 i j =
      κ * scalarStress d (g P) (h P) half u 0 i j
    rw [einstein, scal, Ric, stress]
    split <;> simp
  · funext j
    have cons := kleinGordon_conserved (metric P) D (christoffel_compatible (metric P) d two)
      (christoffel_torsionFree (metric P) d half) two 0 u D.zero
      (by rw [zero_mul]; exact massless) j
    simpa using cons
  · exact (stress 0 0).trans (ite_eq_left ⟨rfl, rfl⟩)
  · exact (Ric 0 0).trans (ite_eq_left ⟨rfl, rfl⟩)

open SDG

/-- A concrete coupled solution at every stage with two invertible. -/
theorem synthetic_scalar_wave {S : Type} [CommRing S] (c k : S) (hc : c + c = 1) :
    let κ := const (Fin 4) k
    let half := const (Fin 4) c
    let x := coord S (2 : Fin 4)
    let u := coord S (0 : Fin 4)
    let P := -(κ * (x * x))
    let Γ := christoffel deriv (g P) (h P) half
    let T := scalarStress deriv (g P) (h P) half u 0
    let R := curvature deriv Γ
    Metric (g P) (h P) ∧ Lorentz (g P) ∧
      Field (g P) (h P) (ricci R) T half 0 κ ∧
      box deriv Γ (h P) u = 0 ∧ div deriv Γ (h P) T = 0 ∧
      T 0 0 = 1 ∧ ricci R 0 0 = κ := by
  have e : const (Fin 4) c + const (Fin 4) c = 1 := by rw [← map_add, hc, map_one]
  have D := partial_deriv (S := S) (I := Fin 4)
  simpa only [zero_sub] using scalar_wave D e 0 (const (Fin 4) k) (coord S 2) (coord S 0)
    (D.zero 1) (by simp [lap, D.zero]) (fun i => deriv_const i k)
    (fun i => deriv_coord i 2) (fun i => deriv_coord i 0)

end GR.Wave
