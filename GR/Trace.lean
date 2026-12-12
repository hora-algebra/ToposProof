import GR.Basic

/-! Trace reversal in dimension four. The affine involution includes the
cosmological term, so no assumption about the coupling constant is needed. -/

namespace GR
variable {A : Type*} {I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
    {g h : I → I → A} {half : A}

theorem trace_metric (m : Metric g h) : trace h g = (Fintype.card I : A) := by
  have row (i : I) : (∑ j, h i j * g i j) = 1 := by
    calc
      _ = ∑ j, g i j * h j i :=
        Finset.sum_congr rfl fun j _ => by rw [m.invSymm i j, mul_comm]
      _ = 1 := by simp [m.inv i i]
  simp [trace, row]

omit [DecidableEq I] in
theorem trace_scale (h t : I → I → A) (κ : A) :
    trace h (fun i j => κ * t i j) = κ * trace h t := by
  simp only [trace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem trace_einstein (m : Metric g h) (two : half + half = 1)
    (dim : Fintype.card I = 4) (Λ : A) (r : I → I → A) :
    trace h (einstein g h r half Λ) = 4 * Λ - trace h r := by
  have expand (k : A) :
      trace h (fun i j => r i j + k * g i j) = trace h r + k * trace h g := by
    rw [← trace_scale]
    simp only [trace, mul_add, Finset.sum_add_distrib]
  unfold einstein
  rw [expand, trace_metric m, dim, Nat.cast_ofNat]
  calc
    _ = 4 * Λ + trace h r - 2 * (half + half) * trace h r := by ring
    _ = _ := by rw [two]; ring

/-- The affine Einstein operator is an involution in dimension four. -/
theorem einstein_involutive (m : Metric g h) (two : half + half = 1)
    (dim : Fintype.card I = 4) (Λ : A) (r : I → I → A) :
    einstein g h (einstein g h r half Λ) half Λ = r := by
  funext i j
  rw [einstein]
  rw [trace_einstein m two dim, einstein]
  calc
    _ = r i j + 2 * Λ * (1 - (half + half)) * g i j := by ring
    _ = _ := by rw [two]; ring

/-- The source form of the trace-reversed Einstein equations is equivalent
to the usual equations, even if the coupling is a zero divisor. -/
theorem field_iff_trace_reversed (m : Metric g h) (two : half + half = 1)
    (dim : Fintype.card I = 4) (Λ κ : A) (r t : I → I → A) :
    Field g h r t half Λ κ ↔
      ∀ i j, r i j = κ * (t i j - half * trace h t * g i j) + Λ * g i j := by
  let src := fun i j => κ * t i j
  have src_formula (i j : I) :
      einstein g h src half Λ i j = κ * (t i j - half * trace h t * g i j) + Λ * g i j := by
    unfold einstein src
    rw [trace_scale]
    ring
  constructor
  · intro hf i j
    have e : einstein g h r half Λ = src := funext fun a => funext (hf a)
    rw [← src_formula, ← e, einstein_involutive m two dim]
  · intro ht i j
    have e : r = einstein g h src half Λ :=
      funext fun a => funext fun b => (ht a b).trans (src_formula a b).symm
    rw [e, einstein_involutive m two dim]

end GR
