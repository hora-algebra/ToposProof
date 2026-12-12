import GR.Wave

namespace GR.Wave

variable {A : Type*} [CommRing A]

/-- Columns are e₀ = ∂ᵤ + m∂ᵥ, e₁ = ∂ᵤ + (m+1)∂ᵥ, e₂ = ∂ₓ, e₃ = ∂ᵧ. -/
def frame (m : A) (i j : Fin 4) : A :=
  if i = 0 ∧ (j = 0 ∨ j = 1) then 1
  else if i = 1 ∧ j = 0 then m
  else if i = 1 ∧ j = 1 then m + 1
  else if i = j then 1 else 0

def coframe (m : A) (i j : Fin 4) : A :=
  if i = 0 ∧ j = 0 then m + 1
  else if i = 0 ∧ j = 1 then -1
  else if i = 1 ∧ j = 0 then -m
  else if i = j then 1 else 0

def minkowski (i j : Fin 4) : A :=
  if i = j then (if i = 0 then -1 else 1) else 0

/-- Algebraic local Lorentz form, witnessed by a global frame on this chart. -/
def Lorentz (G : Fin 4 → Fin 4 → A) : Prop :=
  ∃ E F : Fin 4 → Fin 4 → A,
    (∀ i j, ∑ k, E i k * F k j = if i = j then 1 else 0) ∧
    (∀ i j, ∑ k, F i k * E k j = if i = j then 1 else 0) ∧
    (∀ i j, ∑ a, ∑ b, E a i * G a b * E b j = minkowski i j)

set_option maxHeartbeats 2000000 in
theorem lorentz (H half : A) (e : half + half = 1) : Lorentz (g H) := by
  let m := -(half * (H+1))
  have he : H = -(m + m + 1) := by
    dsimp [m]
    rw [← neg_add, ← add_mul, e]
    ring
  refine ⟨frame m, coframe m, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [frame, coframe, Fin.sum_univ_four]; ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [frame, coframe, Fin.sum_univ_four]
  · rw [he]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [frame, g, minkowski, Fin.sum_univ_four] <;> ring

end GR.Wave
