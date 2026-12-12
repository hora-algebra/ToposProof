import GR.Variation
import GR.MetricLift
import GR.Bianchi
import GR.Contract
import GR.Skew

/-! Every symmetric inverse metric variation appears at the square-zero stage.
The Euler derivation (x,y) ↦ (0,y) is a genuine derivation of dual numbers.
Using it avoids treating coefficient extraction as an endoderivation. -/

namespace GR.Variation
open TrivSqZeroExt
open scoped DualNumber
variable {A I : Type*} [CommRing A]
variable {d : I → A → A} {g h : I → I → A} {half ρ : A}

/-- Act on the base and the infinitesimal coefficients separately. -/
def prolong (d : I → A → A) (i : I) (z : A[ε]) : A[ε] :=
  (d i z.fst, d i z.snd)

def euler (z : A[ε]) : A[ε] := (0, z.snd)

theorem prolong_partial (hd : Partial d) : Partial (prolong d) where
  add i x y := TrivSqZeroExt.ext (hd.add i _ _) (hd.add i _ _)
  mul i x y := TrivSqZeroExt.ext (hd.mul i _ _) (by
    change d i (x.fst * y.snd + x.snd * y.fst) =
      d i x.fst * y.snd + d i x.snd * y.fst + (x.fst * d i y.snd + x.snd * d i y.fst)
    rw [hd.add, hd.mul, hd.mul]
    ring)
  comm i j z := TrivSqZeroExt.ext (hd.comm i j _) (hd.comm i j _)

theorem euler_variation (hd : Partial d) : Variation (prolong d) euler where
  add x y := TrivSqZeroExt.ext (zero_add _).symm rfl
  mul x y := TrivSqZeroExt.ext (by change (0:A) = 0 * y.fst + x.fst * 0; ring) (by
    change x.fst * y.snd + x.snd * y.fst =
      0 * y.snd + x.snd * y.fst + (x.fst * y.snd + x.snd * 0)
    ring)
  comm i z := TrivSqZeroExt.ext (hd.zero i).symm rfl

private theorem dual_prod (x y : A[ε]) :
    (x*y).snd = x.fst * y.snd + x.snd * y.fst := rfl

private theorem lift_half (two : half + half = 1) :
    (inl half : A[ε]) + inl half = 1 :=
  TrivSqZeroExt.ext two (zero_add _)

private theorem dual_fsum [Fintype I] (f : I → A[ε]) :
    (∑ i, f i).fst = ∑ i, (f i).fst := fst_sum _ _
private theorem dual_ssum [Fintype I] (f : I → A[ε]) :
    (∑ i, f i).snd = ∑ i, (f i).snd := snd_sum _ _
private theorem base_euler (x : A[ε]) : (euler x).fst = 0 := rfl
private theorem tangent_euler (x : A[ε]) : (euler x).snd = x.snd := rfl
omit [CommRing A] in
private theorem base_d (i : I) (x : A[ε]) : (prolong d i x).fst = d i x.fst := rfl

variable [Fintype I] [DecidableEq I]

theorem flux_snd (H : I → I → A[ε]) (L : I → I → I → A[ε]) (z : A[ε]) (a : I) :
    (z * flux euler L H a).snd =
      z.fst * trace (fun i j => (H i j).fst)
        (adjust (fun a i j => (L a i j).snd) a) := by
  rw [flux_formula]
  simp only [dual_prod, snd_sub, dual_fsum, dual_ssum, fst_mul, base_euler,
    tangent_euler, mul_zero, Finset.sum_const_zero, add_zero,
    trace, adjust, contraction, mul_sub, mul_ite, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem dual_first_variation {G H : I → I → A[ε]} {L : I → I → I → A[ε]}
    {z : A[ε]} (hd : Partial d) (m : Metric G H) (ht : TorsionFree L)
    (co : Compatible (prolong d) G L) (two : half + half = 1)
    (det : z^2 = -(Matrix.of G).det) (Λ : A) :
    (hilbert (prolong d) L H (inl Λ) z).snd =
      z.fst * trace (fun i j => (H i j).snd)
        (einstein (fun i j => (G i j).fst) (fun i j => (H i j).fst)
          (ricci (curvature d (fun a i j => (L a i j).fst))) half Λ) +
      ∑ a, d a (z.fst * trace (fun i j => (H i j).fst)
        (adjust (fun a i j => (L a i j).snd) a)) := by
  have hv := first_variation (euler_variation hd) m (prolong_partial hd) ht co
    (lift_half two) (show euler (inl Λ) = 0 by rfl) (density_unit m det) det
  have hs := congrArg TrivSqZeroExt.snd hv
  rw [snd_add, snd_sum] at hs
  refine hs.trans (congrArg₂ (· + ·) ?_ ?_)
  · simp only [dual_prod, trace, dual_ssum, dual_fsum, fst_mul, delta, base_euler, tangent_euler,
      zero_mul, add_zero, zero_add, Finset.sum_const_zero, mul_zero]
    simp only [einstein, trace, ricci, curvature, fst_add, fst_mul, fst_sub,
      dual_fsum, fst_inl, base_d]
  · exact Finset.sum_congr rfl fun a _ => congrArg (d a) (flux_snd H L z a)


theorem lift_formula (hd : Partial d) (two : half + half = 1)
    (Λ : A) (K : I → I → A) (G : I → I → A[ε]) (z : A[ε])
    (e : ∀ i j, (G i j).fst = g i j)
    (m' : Metric G (fun i j => ((h i j, K i j) : A[ε])))
    (ez : z.fst = ρ) (det' : z^2 = -(Matrix.of G).det) :
    let H : I → I → A[ε] := fun i j => (h i j, K i j)
    let L := christoffel (prolong d) G H (inl half)
    (hilbert (prolong d) L H (inl Λ) z).snd =
      ρ * trace K (einstein g h (ricci (curvature d (christoffel d g h half))) half Λ) +
      ∑ a, d a (ρ * trace h (adjust (fun a i j => (L a i j).snd) a)) := by
  intro H L
  have base : (fun a i j => (L a i j).fst) = christoffel d g h half := by
    funext a i j
    simp only [L, christoffel, dual_fsum, fst_mul, fst_add, fst_sub, fst_inl, base_d, e]
    rfl
  have theorem' := dual_first_variation hd m' (christoffel_torsionFree m' (prolong d) _)
    (christoffel_compatible m' (prolong d) (lift_half two)) two det' Λ
  rw [ez, show (fun i j => (G i j).fst) = g from funext fun i => funext (e i), base] at theorem'
  exact theorem'

/-- Every symmetric inverse-metric perturbation K lifts to a metric and a
density over the dual numbers. The coefficient of ε in their Hilbert
Lagrangian equals the pairing with the unperturbed Einstein tensor plus
the divergence of the explicit boundary current. -/
theorem arbitrary_variation (m : Metric g h) (hd : Partial d)
    (two : half + half = 1) (det : ρ^2 = -(Matrix.of g).det)
    (Λ : A) (K : I → I → A) (sym : ∀ i j, K i j = K j i) :
    let H : I → I → A[ε] := fun i j => ((h i j, K i j) : A[ε])
    ∃ (G : I → I → A[ε]) (z : A[ε]),
      (∀ i j, (G i j).fst = g i j) ∧ Metric G H ∧ z.fst = ρ ∧
      z^2 = -(Matrix.of G).det ∧
      let L := christoffel (prolong d) G H (inl half)
      (hilbert (prolong d) L H (inl Λ) z).snd =
        ρ * trace K (einstein g h (ricci (curvature d (christoffel d g h half))) half Λ) +
        ∑ a, d a (ρ * trace h (adjust (fun a i j => (L a i j).snd) a)) := by
  intro H
  obtain ⟨G, e, m'⟩ := metric_lift m K sym
  obtain ⟨z, ez, det'⟩ := density_lift m half ρ two det e
  refine ⟨G, z, e, m', ez, det', ?_⟩
  exact lift_formula hd two Λ K G z e m' ez det'

/-- A local equality with specified source and boundary current. This
definition is pointwise and involves no quotient by total divergences. -/
def VariationalLaw (d : I → A → A) (g h t : I → I → A) (half Λ κ ρ : A) : Prop :=
  ∀ (K : I → I → A), (∀ i j, K i j = K j i) →
    let H : I → I → A[ε] := fun i j => (h i j, K i j)
    ∀ (G : I → I → A[ε]) (z : A[ε]),
      (∀ i j, (G i j).fst = g i j) → Metric G H → z.fst = ρ →
      z^2 = -(Matrix.of G).det →
      let L := christoffel (prolong d) G H (inl half)
      (hilbert (prolong d) L H (inl Λ) z).snd =
        ρ * trace K (fun i j => κ * t i j) +
        ∑ a, d a (ρ * trace h (adjust (fun a i j => (L a i j).snd) a))

/-- Symmetric probes separate symmetric tensors over any ring with 2 invertible. -/
theorem symmetric_probes (two : half + half = 1) (X Y : I → I → A)
    (sx : ∀ i j, X i j = X j i) (sy : ∀ i j, Y i j = Y j i)
    (test : ∀ K : I → I → A, (∀ i j, K i j = K j i) → trace K X = trace K Y) :
    X = Y := by
  funext i j
  let E := fun i j a b : I => if a = i then if b = j then (1 : A) else 0 else 0
  let K := fun a b => E i j a b + E j i a b
  have probe (Z : I → I → A) : trace K Z = Z i j + Z j i := by
    simp [trace, K, E, add_mul, ite_mul, Finset.sum_add_distrib]
  have sym : ∀ a b, K a b = K b a := by
    intro a b
    unfold K E
    rw [add_comm]
    split_ifs <;> rfl
  have e := test K sym
  rw [probe, probe, sx i j, sy i j] at e
  calc
    _ = half * (X j i + X j i) := by rw [sx i j, mul_add, ← add_mul, two, one_mul]
    _ = _ := by rw [e, mul_add, ← add_mul, two, one_mul, sy i j]

/-- The prescribed-source local variational law for all symmetric inverse
metric perturbations is equivalent to the field equation. -/
theorem field_iff_variation (m : Metric g h) (hd : Partial d)
    (two : half + half = 1) (det : ρ^2 = -(Matrix.of g).det)
    (Λ κ : A) (t : I → I → A) (sym : ∀ i j, t i j = t j i) :
    Field g h (ricci (curvature d (christoffel d g h half))) t half Λ κ ↔
    VariationalLaw d g h t half Λ κ ρ := by
  let Γ := christoffel d g h half
  let E := einstein g h (ricci (curvature d Γ)) half Λ
  constructor
  · intro hf K _ H G z e m' ez det'
    have eq : E = (fun i j => κ * t i j) := funext fun i => funext (hf i)
    rw [← eq]
    exact lift_formula hd two Λ K G z e m' ez det'
  · intro law
    have esym : ∀ i j, E i j = E j i := by
      intro i j
      have rs := ricci_symmetric m two (curvature d Γ)
        (first_bianchi d Γ (christoffel_torsionFree m d half)) (curvature_skew d Γ)
        (curvature_metric_skew m.symm hd (christoffel_compatible m d two)) i j
      unfold E einstein
      rw [rs, m.symm i j]
    have eq : E = (fun i j => κ * t i j) := by
      apply symmetric_probes two _ _ esym (fun i j => congrArg (κ * ·) (sym i j))
      intro K sk
      obtain ⟨G, z, e, m', ez, det', formula⟩ := arbitrary_variation m hd two det Λ K sk
      have prescribed := law K sk G z e m' ez det'
      exact (density_unit m det).mul_left_cancel (add_right_cancel (formula.symm.trans prescribed))
    intro i j
    exact congrFun (congrFun eq i) j

end GR.Variation
