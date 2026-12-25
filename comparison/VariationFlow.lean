import comparison.VariationLinear
import GR.Covariance

/-! First-order coordinate changes. A vector field ξ gives an automorphism
of the dual numbers over the ring of functions, f ↦ f + ε ξ(f), and its
Jacobian 1 + ε ∂ξ makes it a change of chart. Pulling back a metric (g, h)
adds the Lie derivative of g to h. Covariance of the Einstein equation then
shows that Lie derivatives of a solution solve the linearized equation, and
linearity shows that adding them never changes whether h is a solution. -/

namespace ToposProof.Gravity.Linear
open GR GR.Variation TrivSqZeroExt
open scoped DualNumber

variable {A I : Type*} [CommRing A] [Fintype I]

/-- The derivative of a function along a vector field. -/
def lieScalar (d : I → A → A) (ξ : I → A) (f : A) : A := ∑ k, ξ k * d k f

/-- The Lie derivative of a covariant two-tensor in coordinates. -/
def lie (d : I → A → A) (ξ : I → A) (g : I → I → A) (i j : I) : A :=
  ∑ k, ξ k * d k (g i j) + ∑ a, (d i (ξ a) * g a j + d j (ξ a) * g i a)

variable {d : I → A → A} {g H h h' : I → I → A} {half : A}

theorem lieScalar_add (hd : Partial d) (ξ : I → A) (x y : A) :
    lieScalar d ξ (x + y) = lieScalar d ξ x + lieScalar d ξ y := by
  simp only [lieScalar, hd.add, mul_add, Finset.sum_add_distrib]

theorem lieScalar_mul (hd : Partial d) (ξ : I → A) (x y : A) :
    lieScalar d ξ (x * y) = x * lieScalar d ξ y + lieScalar d ξ x * y := by
  simp only [lieScalar, hd.mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The first-order flow of a vector field on functions. -/
def flow (hd : Partial d) (ξ : I → A) : A[ε] →+* A[ε] where
  toFun z := dual z.fst (z.snd + lieScalar d ξ z.fst)
  map_zero' := TrivSqZeroExt.ext rfl (by
    change 0 + lieScalar d ξ 0 = 0
    simp [lieScalar, hd.zero])
  map_one' := TrivSqZeroExt.ext rfl (by
    change 0 + lieScalar d ξ 1 = 0
    simp [lieScalar, hd.one])
  map_add' x y := TrivSqZeroExt.ext rfl (by
    change x.snd + y.snd + lieScalar d ξ (x.fst + y.fst) =
      x.snd + lieScalar d ξ x.fst + (y.snd + lieScalar d ξ y.fst)
    rw [lieScalar_add hd]
    ring)
  map_mul' x y := TrivSqZeroExt.ext rfl (by
    change x.fst * y.snd + x.snd * y.fst + lieScalar d ξ (x.fst * y.fst) =
      x.fst * (y.snd + lieScalar d ξ y.fst) + (x.snd + lieScalar d ξ x.fst) * y.fst
    rw [lieScalar_mul hd]
    ring)

/-- On a pair of functions the flow adds the derivative along ξ. -/
theorem flow_dual (hd : Partial d) (ξ : I → A) (x y : A) :
    flow hd ξ (dual x y) = dual x (y + lieScalar d ξ x) := rfl

private theorem fst_total {J : Type*} [Fintype J] (f : J → A[ε]) :
    (∑ j, f j).fst = ∑ j, (f j).fst := fst_sum _ _
private theorem snd_total {J : Type*} [Fintype J] (f : J → A[ε]) :
    (∑ j, f j).snd = ∑ j, (f j).snd := snd_sum _ _
private theorem fst_product (x y : A[ε]) : (x * y).fst = x.fst * y.fst := rfl
private theorem snd_product (x y : A[ε]) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

variable [DecidableEq I]

/-- The Jacobian of the flow. -/
def jacobian (d : I → A → A) (ξ : I → A) (a i : I) : A[ε] :=
  dual (if a = i then 1 else 0) (d i (ξ a))

/-- The inverse Jacobian of the flow. -/
def jacobianInv (d : I → A → A) (ξ : I → A) (a i : I) : A[ε] :=
  dual (if a = i then 1 else 0) (-d i (ξ a))

/-- The first-order flow of a vector field is a change of chart. -/
theorem flow_chart (hd : Partial d) (ξ : I → A) :
    Chart (prolong d) (prolong d) (flow hd ξ) (jacobian d ξ) (jacobianInv d ξ) where
  chain i x := by
    apply TrivSqZeroExt.ext
    · rw [fst_total]
      change d i x.fst = ∑ a, (if a = i then 1 else 0) * d a x.fst
      simp
    · rw [snd_total]
      change d i (x.snd + lieScalar d ξ x.fst) = ∑ a, ((if a = i then 1 else 0) *
        (d a x.snd + lieScalar d ξ (d a x.fst)) + d i (ξ a) * d a x.fst)
      simp only [lieScalar, hd.add, hd.sum, hd.mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hd.comm i]
      ring
  mixed a i j := by
    have flat (i k : I) : d i (if a = k then (1 : A) else 0) = 0 := by
      split
      · exact hd.one i
      · exact hd.zero i
    exact TrivSqZeroExt.ext ((flat i j).trans (flat j i).symm) (hd.comm i j (ξ a))
  jk a b := by
    apply TrivSqZeroExt.ext
    · rw [fst_total]
      change (∑ k, (if a = k then (1 : A) else 0) * (if k = b then 1 else 0)) = _
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      split <;> rfl
    · rw [snd_total]
      change (∑ k, ((if a = k then (1 : A) else 0) * -d b (ξ k) +
        d k (ξ a) * (if k = b then 1 else 0))) = _
      simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_add_cancel]
      split <;> rfl
  kj a b := by
    apply TrivSqZeroExt.ext
    · rw [fst_total]
      change (∑ k, (if a = k then (1 : A) else 0) * (if k = b then 1 else 0)) = _
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      split <;> rfl
    · rw [snd_total]
      change (∑ k, ((if a = k then (1 : A) else 0) * d b (ξ k) +
        -d k (ξ a) * (if k = b then 1 else 0))) = _
      simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_neg_cancel]
      split <;> rfl

/-- Pulling a pair of tensors back along the flow adds the Lie derivative. -/
theorem pull_flow (hd : Partial d) (ξ : I → A) (g h : I → I → A) :
    pull (flow hd ξ) (jacobian d ξ) (fun i j => dual (g i j) (h i j)) =
      fun i j => dual (g i j) (h i j + lie d ξ g i j) := by
  funext i j
  apply TrivSqZeroExt.ext
  · simp only [pull, fst_total, fst_product]
    change (∑ a, ∑ b, (if a = i then (1 : A) else 0) * (if b = j then 1 else 0) * g a b) = g i j
    simp
  · simp only [pull, snd_total]
    change (∑ a, ∑ b, ((if a = i then (1 : A) else 0) * (if b = j then 1 else 0) *
        (h a b + lieScalar d ξ (g a b)) +
      ((if a = i then (1 : A) else 0) * d j (ξ b) + d i (ξ a) * (if b = j then 1 else 0)) *
        g a b)) = h i j + lie d ξ g i j
    simp only [lie, lieScalar, add_mul, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun a b => if a = i then d j (ξ b) * g a b else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

omit [DecidableEq I] in
theorem inverseVar_add (H h h' : I → I → A) (i j : I) :
    inverseVar H (fun i j => h i j + h' i j) i j = inverseVar H h i j + inverseVar H h' i j := by
  simp only [inverseVar, mul_add, add_mul, Finset.sum_add_distrib, neg_add]

omit [DecidableEq I] in
/-- The variation of the Ricci tensor is additive in the perturbation. -/
theorem ricciVar_add (hd : Partial d) (g H h h' : I → I → A) (half : A) (i j : I) :
    ricciVar d g H (fun i j => h i j + h' i j) half i j =
      ricciVar d g H h half i j + ricciVar d g H h' half i j := by
  have s : symbolVar d g H (fun i j => h i j + h' i j) half =
      fun a i j => symbolVar d g H h half a i j + symbolVar d g H h' half a i j := by
    funext a i j
    simp only [symbolVar, inverseVar_add, hd.add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [ricciVar, s, ricci, curvatureVar, hd.add, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

omit [DecidableEq I] in
/-- The variation of scalar curvature is additive in the perturbation. -/
theorem scalarVar_add (hd : Partial d) (g H h h' : I → I → A) (half : A) :
    scalarVar d g H (fun i j => h i j + h' i j) half =
      scalarVar d g H h half + scalarVar d g H h' half := by
  simp only [scalarVar, trace, ricciVar_add hd, inverseVar, mul_add, add_mul, neg_add,
    Finset.sum_add_distrib]
  ring

omit [DecidableEq I] in
/-- Superposition: adding a solution of the linearized equation does not
change whether a perturbation is a solution. -/
theorem superpose (hd : Partial d) {Λ Λ₁ Λ₂ κ κ₁ κ₂ : A} {S S₁ S₂ : I → I → A}
    (e : LinearizedField d g H h' half Λ Λ₂ κ κ₂ S S₂) :
    LinearizedField d g H h half Λ Λ₁ κ κ₁ S S₁ ↔
      LinearizedField d g H (fun i j => h i j + h' i j) half Λ (Λ₁ + Λ₂) κ (κ₁ + κ₂) S
        (fun i j => S₁ i j + S₂ i j) := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [ricciVar_add hd, scalarVar_add hd]
  have e := e i j
  constructor
  · intro f
    linear_combination e + f
  · intro f
    linear_combination f - e

omit [DecidableEq I] in
/-- The zero perturbation solves the homogeneous equation. -/
theorem linearizedField_zero (hd : Partial d) (g H S : I → I → A) (half Λ κ : A) :
    LinearizedField d g H (fun _ _ => 0) half Λ 0 κ 0 S (fun _ _ => 0) := by
  intro i j
  have r := ricciVar_add hd g H (fun _ _ => 0) (fun _ _ => 0) half i j
  have s := scalarVar_add hd g H (fun _ _ => 0) (fun _ _ => 0) half
  simp only [add_zero, left_eq_add] at r s
  rw [r, s]
  ring

/-- The inverse of a metric is unique. -/
theorem inverse_unique {H' : I → I → A} (m : Metric g H) (m' : Metric g H') : H' = H := by
  funext i j
  have e := raise_lower m (fun k => H' k j) i
  simp only [m'.inv] at e
  simpa using e.symm

/-- The Lie derivative of a solution along any vector field solves the
linearized equation, with the Lie derivatives of the constants and the
source. -/
theorem lie_solves (hd : Partial d) (ξ : I → A) (m : Metric g H) (two : half + half = 1)
    {Λ κ : A} {S : I → I → A} (e : GR.Field g H (ricciOf d g H half) S half Λ κ) :
    LinearizedField d g H (lie d ξ g) half Λ (lieScalar d ξ Λ) κ (lieScalar d ξ κ)
      S (lie d ξ S) := by
  have base := (field_pair Λ 0 κ 0 S (fun _ _ => 0)).mpr ⟨e, linearizedField_zero hd g H S half Λ κ⟩
  have mp := metric_pair (h := fun _ _ => 0) m (fun _ _ => rfl)
  have two' : (inl half : A[ε]) + inl half = 1 := TrivSqZeroExt.ext two (add_zero _)
  have ch := flow_chart hd ξ
  have moved := field_covariance ch (prolong_partial hd) mp two' base
  have mm := metric_chart ch mp
  have hh : flow hd ξ (inl half) = inl half := TrivSqZeroExt.ext rfl (by
    change 0 + lieScalar d ξ half = 0
    simp [lieScalar, hd.half two])
  rw [hh, pull_flow, pull_flow, flow_dual, flow_dual] at moved
  rw [pull_flow] at mm
  obtain ⟨H', m', -, -, l⟩ := (dual_field_iff ..).mp ⟨_, mm, moved⟩
  rw [inverse_unique m m'] at l
  simpa only [zero_add] using l

/-- At a solution, first-order changes of coordinates act on the solutions
of the linearized equation. -/
theorem gauge_field (hd : Partial d) (ξ : I → A) (m : Metric g H) (two : half + half = 1)
    {Λ Λ' κ κ' : A} {S S' : I → I → A}
    (e : GR.Field g H (ricciOf d g H half) S half Λ κ) :
    LinearizedField d g H h half Λ Λ' κ κ' S S' ↔
      LinearizedField d g H (fun i j => h i j + lie d ξ g i j) half Λ (Λ' + lieScalar d ξ Λ)
        κ (κ' + lieScalar d ξ κ) S (fun i j => S' i j + lie d ξ S i j) :=
  superpose hd (lie_solves hd ξ m two e)

/-- In vacuum, with Λ constant along ξ, the homogeneous linearized equation
is unchanged by adding the Lie derivative of the metric. -/
theorem gauge_vacuum (hd : Partial d) (ξ : I → A) (m : Metric g H) (two : half + half = 1)
    {Λ : A} (flat : lieScalar d ξ Λ = 0)
    (e : ∀ i j, einstein g H (ricciOf d g H half) half Λ i j = 0) :
    LinearizedField d g H h half Λ 0 0 0 (fun _ _ => 0) (fun _ _ => 0) ↔
      LinearizedField d g H (fun i j => h i j + lie d ξ g i j) half Λ 0 0 0
        (fun _ _ => 0) (fun _ _ => 0) := by
  have f : GR.Field g H (ricciOf d g H half) (fun _ _ => 0) half Λ 0 := fun i j => by
    rw [e, mul_zero]
  have z : lie d ξ (fun _ _ => (0 : A)) = fun _ _ => 0 := by
    funext i j
    simp [lie, hd.zero]
  have k : lieScalar d ξ 0 = 0 := by simp [lieScalar, hd.zero]
  simpa only [flat, k, z, add_zero] using
    gauge_field (h := h) (Λ' := 0) (κ' := 0) (S' := fun _ _ => 0) hd ξ m two f

end ToposProof.Gravity.Linear

#print axioms ToposProof.Gravity.Linear.pull_flow
#print axioms ToposProof.Gravity.Linear.flow_chart
#print axioms ToposProof.Gravity.Linear.lie_solves
#print axioms ToposProof.Gravity.Linear.gauge_field
#print axioms ToposProof.Gravity.Linear.gauge_vacuum
