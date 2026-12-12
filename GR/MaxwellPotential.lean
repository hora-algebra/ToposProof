import GR.MaxwellParts
import GR.ElectromagneticAction

/-!
# The Maxwell action along the exact direction dB

The parameterization B = g(v,−) is onto all covectors. Both
coefficients are computed in the dual-number ring.
-/
namespace GR.Variation
open GR.PerfectPairing TrivSqZeroExt
open scoped DualNumber
variable {I A : Type*} [Fintype I] [CommRing A] {d : I → A → A}
  {Γ : I → I → I → A} {g h : I → I → A} {κ half ρ : A}

theorem kinetic_field_base (h F C : I → I → A) :
    (kinetic (constantField h) (raised F C)).fst = kinetic h F := by
  have f (x : I → A[ε]) : (∑ i, x i).fst = ∑ i, (x i).fst := fst_sum _ _
  have r (i j : I) : (raised F C i j).fst = F i j := rfl
  simp only [kinetic,trace,maxwellSq,cotangentPair,f,constantField,fst_mul,r,fst_inl]

def potentialCost (d : I → A → A) (h F : I → I → A) (half κ ρ : A) (B : I → A) : A[ε] :=
  electromagneticCost (constantField h) (raised F (curl d B)) (inl half) (inl κ) (inl ρ)

theorem potential_base (d : I → A → A) (h F : I → I → A) (half κ ρ : A) (B : I → A) :
    (potentialCost d h F half κ ρ B).fst = electromagneticCost h F half κ ρ := by
  simp only [potentialCost,electromagneticCost,fst_mul,kinetic_field_base,fst_inl]

omit [Fintype I] in
theorem closed_curl (hd : Partial d) (B : I → A) (i j k : I) :
    d i (curl d B j k) + d j (curl d B k i) + d k (curl d B i j) = 0 := by
  simp only [curl,hd.sub]
  rw [hd.comm i j, hd.comm i k, hd.comm j k]
  ring

omit [Fintype I] in
theorem closed_variation (hd : Partial d) (F : I → I → A)
    (closed : ∀ i j k, d i (F j k) + d j (F k i) + d k (F i j) = 0) (B : I → A) (i j k : I) :
    let Φ := raised F (curl d B)
    prolong d i (Φ j k) + prolong d j (Φ k i) + prolong d k (Φ i j) = 0 :=
  TrivSqZeroExt.ext (closed i j k) (closed_curl hd B i j k)

variable [DecidableEq I]

theorem potential_first (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (two : half + half = 1) (F : I → I → A)
    (alt : ∀ i j, F i j = -F j i) (κ ρ : A) (v : I → A) :
    (potentialCost d h F half κ ρ (lower g v)).snd = (κ+κ) * ρ * work d Γ h F v := by
  simp only [potentialCost,electromagneticCost,DualNumber.snd_mul,fst_mul,fst_inl,snd_inl,
    kinetic_field m,work_curl m hd co tf F alt v,mul_zero,zero_mul,zero_add]
  calc
    _ = (half+half) * ((κ+κ) * ρ * work d Γ h F v) := by ring
    _ = _ := by rw [two,one_mul]

theorem potential_parts (m : Metric g h) (hd : Partial d) (co : Compatible d g Γ)
    (tf : TorsionFree Γ) (two : half + half = 1) (det : ρ^2 = -(Matrix.of g).det)
    (ck : ∀ i, d i κ = 0) (F : I → I → A) (alt : ∀ i j, F i j = -F j i)
    (v : I → A) :
    (potentialCost d h F half κ ρ (lower g v)).snd =
      (∑ i, d i (potentialFlux h F κ ρ v i)) -
        (κ+κ) * ρ * form (div d Γ h F) v :=
  (potential_first m hd co tf two F alt κ ρ v).trans (by_parts m hd co tf two det ck F v)

end GR.Variation
