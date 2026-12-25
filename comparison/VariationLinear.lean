import GR.InfinitesimalVariation

/-! The first variation of the Einstein equation, written out in ordinary
coordinates. The formulas below mention only a commutative ring with
partial derivatives, a background metric g with inverse H and a
perturbation h. The main theorem says that a pair (g, h), read as a metric
over the dual numbers, solves the Einstein equation exactly when g solves
it and h solves the explicit linearized equation. -/

namespace ToposProof.Gravity.Linear
open GR GR.Variation TrivSqZeroExt
open scoped DualNumber

variable {A I : Type*} [CommRing A] [Fintype I]

section Formulas
variable (d : I → A → A) (g H h : I → I → A) (half : A)

/-- The variation of the inverse metric, minus the sandwich product. -/
def inverseVar (H h : I → I → A) (i j : I) : A := -∑ a, ∑ b, H i a * h a b * H b j

/-- The variation of the Christoffel symbols. -/
def symbolVar (a i j : I) : A :=
  ∑ k, (inverseVar H h a k * (half * (d i (g j k) + d j (g i k) - d k (g i j))) +
    H a k * (half * (d i (h j k) + d j (h i k) - d k (h i j))))

/-- The variation of curvature under a variation C of the connection Γ. -/
def curvatureVar (Γ C : I → I → I → A) (a b i j : I) : A :=
  d i (C a j b) - d j (C a i b) +
    ∑ c, (C a i c * Γ c j b + Γ a i c * C c j b - (C a j c * Γ c i b + Γ a j c * C c i b))

/-- The Ricci tensor of the Levi-Civita connection. -/
def ricciOf : I → I → A := ricci (curvature d (christoffel d g H half))

/-- The variation of the Ricci tensor. -/
def ricciVar : I → I → A :=
  ricci (curvatureVar d (christoffel d g H half) (symbolVar d g H h half))

/-- The variation of scalar curvature. -/
def scalarVar : A :=
  trace (inverseVar H h) (ricciOf d g H half) + trace H (ricciVar d g H h half)

/-- The linearized Einstein equation with varying constants and source. -/
def LinearizedField (Λ Λ' κ κ' : A) (S S' : I → I → A) : Prop :=
  ∀ i j, ricciVar d g H h half i j + (Λ - half * trace H (ricciOf d g H half)) * h i j +
    (Λ' - half * scalarVar d g H h half) * g i j = κ * S' i j + κ' * S i j

end Formulas

variable {d : I → A → A} {g H h : I → I → A} {half : A}

/-- The dual number a + bε. -/
def dual (a b : A) : A[ε] := (a, b)

omit [CommRing A] in
theorem fst_dual (a b : A) : (dual a b).fst = a := rfl
omit [CommRing A] in
theorem snd_dual (a b : A) : (dual a b).snd = b := rfl

private theorem fst_product (x y : A[ε]) : (x * y).fst = x.fst * y.fst := rfl
private theorem snd_product (x y : A[ε]) :
    (x * y).snd = x.snd * y.fst + x.fst * y.snd := by
  change x.fst * y.snd + x.snd * y.fst = _
  ring
omit [CommRing A] [Fintype I] in
private theorem fst_prolong (i : I) (x : A[ε]) : (prolong d i x).fst = d i x.fst := rfl
omit [CommRing A] [Fintype I] in
private theorem snd_prolong (i : I) (x : A[ε]) : (prolong d i x).snd = d i x.snd := rfl
private theorem fst_total {J : Type*} [Fintype J] (f : J → A[ε]) :
    (∑ j, f j).fst = ∑ j, (f j).fst := fst_sum _ _
private theorem snd_total {J : Type*} [Fintype J] (f : J → A[ε]) :
    (∑ j, f j).snd = ∑ j, (f j).snd := snd_sum _ _

/-- The Christoffel symbols of a pair are the symbols and their variation. -/
theorem christoffel_pair :
    christoffel (prolong d) (fun i j => dual (g i j) (h i j))
      (fun i j => dual (H i j) (inverseVar H h i j)) (inl half) =
    fun a i j => dual (christoffel d g H half a i j) (symbolVar d g H h half a i j) := by
  funext a i j
  apply TrivSqZeroExt.ext
  · simp only [christoffel, fst_total, fst_product, fst_sub, fst_add, fst_prolong, fst_dual,
      fst_inl]
  · simp only [christoffel, symbolVar, snd_total, snd_product, fst_product, snd_sub, snd_add,
      fst_sub, fst_add, fst_prolong, snd_prolong, fst_dual, snd_dual, fst_inl, snd_inl, zero_mul,
      zero_add]

/-- The curvature of a pair of connection coefficients. -/
theorem curvature_pair (Γ C : I → I → I → A) :
    curvature (prolong d) (fun a i j => dual (Γ a i j) (C a i j)) =
    fun a b i j => dual (curvature d Γ a b i j) (curvatureVar d Γ C a b i j) := by
  funext a b i j
  apply TrivSqZeroExt.ext
  · simp only [curvature, fst_total, fst_product, fst_sub, fst_add, fst_prolong, fst_dual]
  · simp only [curvature, curvatureVar, snd_total, snd_product, snd_sub, snd_add, snd_prolong,
      fst_dual, snd_dual]

/-- The Ricci tensor of a pair is the Ricci tensor and its variation. -/
theorem ricci_pair :
    ricci (curvature (prolong d) (christoffel (prolong d) (fun i j => dual (g i j) (h i j))
      (fun i j => dual (H i j) (inverseVar H h i j)) (inl half))) =
    fun i j => dual (ricciOf d g H half i j) (ricciVar d g H h half i j) := by
  rw [christoffel_pair, curvature_pair]
  funext i j
  apply TrivSqZeroExt.ext
  · simp only [ricciOf, ricci, fst_total, fst_dual]
  · simp only [ricciVar, ricci, snd_total, snd_dual]

/-- The Einstein expression of a pair is the expression and its variation. -/
theorem einstein_pair (Λ Λ' : A) (i j : I) :
    einstein (fun i j => dual (g i j) (h i j))
      (fun i j => dual (H i j) (inverseVar H h i j))
      (ricci (curvature (prolong d) (christoffel (prolong d) (fun i j => dual (g i j) (h i j))
        (fun i j => dual (H i j) (inverseVar H h i j)) (inl half))))
      (inl half) (dual Λ Λ') i j =
    dual (einstein g H (ricciOf d g H half) half Λ i j)
      (ricciVar d g H h half i j + (Λ - half * trace H (ricciOf d g H half)) * h i j +
        (Λ' - half * scalarVar d g H h half) * g i j) := by
  rw [ricci_pair]
  apply TrivSqZeroExt.ext
  · simp only [einstein, trace, fst_total, fst_product, fst_sub, fst_add, fst_dual, fst_inl]
  · simp only [einstein, scalarVar, trace, snd_total, fst_total, snd_product, fst_product,
      snd_sub, snd_add, fst_sub, fst_dual, snd_dual, fst_inl, snd_inl, zero_mul, zero_add,
      Finset.sum_add_distrib]
    ring

/-- The field equation of a pair splits into the background equation and
the linearized one. -/
theorem field_pair (Λ Λ' κ κ' : A) (S S' : I → I → A) :
    GR.Field (fun i j => dual (g i j) (h i j))
      (fun i j => dual (H i j) (inverseVar H h i j))
      (ricci (curvature (prolong d) (christoffel (prolong d) (fun i j => dual (g i j) (h i j))
        (fun i j => dual (H i j) (inverseVar H h i j)) (inl half))))
      (fun i j => dual (S i j) (S' i j)) (inl half) (dual Λ Λ') (dual κ κ') ↔
    GR.Field g H (ricciOf d g H half) S half Λ κ ∧
      LinearizedField d g H h half Λ Λ' κ κ' S S' := by
  unfold GR.Field LinearizedField
  simp only [einstein_pair]
  constructor
  · intro e
    refine ⟨fun i j => congrArg TrivSqZeroExt.fst (e i j), fun i j => ?_⟩
    have s := congrArg TrivSqZeroExt.snd (e i j)
    rw [snd_product] at s
    simp only [fst_dual, snd_dual] at s
    rw [s]
    ring
  · rintro ⟨a, b⟩ i j
    apply TrivSqZeroExt.ext
    · exact a i j
    · rw [snd_product]
      simp only [fst_dual, snd_dual]
      rw [b i j]
      ring

variable [DecidableEq I]

/-- Contracting the variation of the inverse with a lowered vector. -/
theorem inverseVar_lower (m : Metric g H) (u : I → A) (a : I) :
    ∑ k, inverseVar H h a k * (∑ e, g k e * u e) = -∑ p, H a p * ∑ e, h p e * u e := by
  simp only [inverseVar, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← raise_lower m u q, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The varied inverse cancels the varied metric. -/
theorem metric_inverseVar (m : Metric g H) (i j : I) :
    ∑ k, (g i k * inverseVar H h k j + h i k * H k j) = 0 := by
  have e := lower_raise m (fun a => ∑ b, h a b * H b j) i
  rw [Finset.sum_add_distrib, ← e, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [inverseVar, mul_neg, neg_add_eq_zero]
  simp only [Finset.mul_sum, mul_assoc]

/-- A symmetric perturbation of a metric is a metric over the dual numbers. -/
theorem metric_pair (m : Metric g H) (sym : ∀ i j, h i j = h j i) :
    Metric (fun i j => dual (g i j) (h i j))
      (fun i j => dual (H i j) (inverseVar H h i j)) where
  symm i j := TrivSqZeroExt.ext (m.symm i j) (sym i j)
  invSymm i j := TrivSqZeroExt.ext (m.invSymm i j) (by
    simp only [snd_dual, inverseVar]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [m.invSymm i b, m.invSymm a j, sym b a]
    ring)
  inv i j := by
    apply TrivSqZeroExt.ext
    · simp only [fst_total, fst_product, fst_dual, m.inv]
      split <;> rfl
    · have z := metric_inverseVar (h := h) m i j
      simp only [snd_total, snd_product, fst_dual, snd_dual]
      rw [show (∑ k, (h i k * H k j + g i k * inverseVar H h k j)) = 0 by
        rw [← z]; exact Finset.sum_congr rfl fun k _ => add_comm _ _]
      split <;> rfl

/-- Every metric over the dual numbers is of this form, and its inverse is
the background inverse together with the explicit variation. -/
theorem metric_dual {K : I → I → A[ε]} (m : Metric (fun i j => dual (g i j) (h i j)) K) :
    Metric g (fun i j => (K i j).fst) ∧ (∀ i j, h i j = h j i) ∧
      K = fun i j => dual ((K i j).fst) (inverseVar (fun i j => (K i j).fst) h i j) := by
  have base : Metric g (fun i j => (K i j).fst) := by
    refine ⟨fun i j => congrArg TrivSqZeroExt.fst (m.symm i j),
      fun i j => congrArg TrivSqZeroExt.fst (m.invSymm i j), fun i j => ?_⟩
    have e := congrArg TrivSqZeroExt.fst (m.inv i j)
    simp only [fst_total, fst_product, fst_dual] at e
    rw [e]
    split <;> rfl
  refine ⟨base, fun i j => congrArg TrivSqZeroExt.snd (m.symm i j), ?_⟩
  funext i j
  refine TrivSqZeroExt.ext rfl ?_
  have low (l : I) : ∑ k, g l k * (K k j).snd =
      ∑ k, g l k * inverseVar (fun i j => (K i j).fst) h k j := by
    have e := congrArg TrivSqZeroExt.snd (m.inv l j)
    have z := metric_inverseVar (h := h) base l j
    rw [show TrivSqZeroExt.snd (if l = j then (1 : A[ε]) else 0) = 0 by split <;> rfl] at e
    simp only [snd_total, snd_product, fst_dual, snd_dual, Finset.sum_add_distrib] at e z
    rw [add_comm] at e
    exact add_right_cancel (e.trans z.symm)
  rw [snd_dual, ← raise_lower base (fun k => (K k j).snd) i]
  simp only [low]
  exact raise_lower base (fun k => inverseVar (fun i j => (K i j).fst) h k j) i

/-- A pair (g, h) solves the Einstein equation over the dual numbers exactly
when g is a solution and h is a symmetric solution of the linearized
equation at g. -/
theorem dual_field_iff (Λ Λ' κ κ' : A) (S S' : I → I → A) :
    (∃ K, Metric (fun i j => dual (g i j) (h i j)) K ∧
      GR.Field (fun i j => dual (g i j) (h i j)) K
        (ricci (curvature (prolong d)
          (christoffel (prolong d) (fun i j => dual (g i j) (h i j)) K (inl half))))
        (fun i j => dual (S i j) (S' i j)) (inl half) (dual Λ Λ') (dual κ κ')) ↔
    ∃ H, Metric g H ∧ (∀ i j, h i j = h j i) ∧
      GR.Field g H (ricciOf d g H half) S half Λ κ ∧
      LinearizedField d g H h half Λ Λ' κ κ' S S' := by
  constructor
  · rintro ⟨K, m, e⟩
    obtain ⟨base, sym, form⟩ := metric_dual m
    rw [form] at e
    exact ⟨_, base, sym, (field_pair ..).mp e⟩
  · rintro ⟨H, m, sym, e⟩
    exact ⟨_, metric_pair m sym, (field_pair ..).mpr e⟩

/-- The same statement with the dual numbers written as pairs. -/
theorem dual_field (Λ Λ' κ κ' : A) (S S' : I → I → A) :
    let G : I → I → A[ε] := fun i j => (g i j, h i j)
    let T : I → I → A[ε] := fun i j => (S i j, S' i j)
    (∃ K : I → I → A[ε], Metric G K ∧
      GR.Field G K (ricci (curvature (prolong d) (christoffel (prolong d) G K (inl half))))
        T (inl half) (Λ, Λ') (κ, κ')) ↔
    ∃ H, Metric g H ∧ (∀ i j, h i j = h j i) ∧
      GR.Field g H (ricciOf d g H half) S half Λ κ ∧
      LinearizedField d g H h half Λ Λ' κ κ' S S' :=
  dual_field_iff (d := d) (g := g) (h := h) (half := half) Λ Λ' κ κ' S S'

/-- The varied Christoffel symbols are the usual combination
½ g⁻¹(∇h + ∇h - ∇h) of covariant derivatives of the perturbation. -/
theorem symbolVar_covariant (m : Metric g H) (two : half + half = 1)
    (sym : ∀ i j, h i j = h j i) (a i j : I) :
    let Γ := christoffel d g H half
    let cov := fun c i j => d c (h i j) - ∑ e, (Γ e c i * h e j + Γ e c j * h i e)
    symbolVar d g H h half a i j =
      ∑ k, H a k * (half * (cov i j k + cov j i k - cov k i j)) := by
  intro Γ cov
  have tf : TorsionFree Γ := christoffel_torsionFree m d half
  have combine (k : I) : half * (cov i j k + cov j i k - cov k i j) =
      half * (d i (h j k) + d j (h i k) - d k (h i j)) - ∑ e, h k e * Γ e i j := by
    have s : (∑ e, (Γ e i j * h e k + Γ e i k * h j e)) +
        (∑ e, (Γ e j i * h e k + Γ e j k * h i e)) -
        (∑ e, (Γ e k i * h e j + Γ e k j * h i e)) =
        (∑ e, h k e * Γ e i j) + ∑ e, h k e * Γ e i j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [tf e j i, tf e k i, tf e k j, sym e k, sym e j]
      ring
    change half * (d i (h j k) - _ + (d j (h i k) - _) - (d k (h i j) - _)) = _
    linear_combination (-half) * s - (∑ e, h k e * Γ e i j) * two
  have first : ∑ k, inverseVar H h a k * (half * (d i (g j k) + d j (g i k) - d k (g i j))) =
      -∑ p, H a p * ∑ e, h p e * Γ e i j := by
    rw [← inverseVar_lower m (fun e => Γ e i j) a]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (inverseVar H h a k * ·) (firstKind_christoffel m d half i j k).symm
  have last : ∑ k, H a k * (half * (d i (h j k) + d j (h i k) - d k (h i j)) -
      ∑ e, h k e * Γ e i j) =
      ∑ k, H a k * (half * (d i (h j k) + d j (h i k) - d k (h i j))) -
        ∑ p, H a p * ∑ e, h p e * Γ e i j := by
    simp only [mul_sub (H a _) (half * _), Finset.sum_sub_distrib]
  rw [symbolVar, Finset.sum_add_distrib, first]
  simp only [combine]
  rw [last]
  ring

end ToposProof.Gravity.Linear

#print axioms ToposProof.Gravity.Linear.dual_field
#print axioms ToposProof.Gravity.Linear.symbolVar_covariant
