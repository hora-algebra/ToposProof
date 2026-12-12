import GR.EinsteinMaxwellAction
import GR.MaxwellPotential

/-!
# Potential variation of the same integrated action

For fixed metric vary F by the exact form dB. With B the metric dual
of v the surface term is the flux of a contraction of F with v. Fixing
B on the faces kills this term without fixing its first derivatives.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth GR.Variation GR.PerfectPairing TrivSqZeroExt
open scoped DualNumber
variable {n : ℕ} {U : Domain (Fin (n+1))}

def fieldAction (w : Window U) (g h F : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ ρ : Functions U) (B : Fin (n+1) → Functions U) : ℝ[ε] :=
  inl (action w g h half Λ ρ) - w.integrateDual (potentialCost Synthetic.diff h F half κ ρ B)

theorem field_base (w : Window U) (g h F : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ ρ : Functions U) (B : Fin (n+1) → Functions U) :
    (fieldAction w g h F half Λ κ ρ B).fst = combined w g h F half Λ κ ρ := by
  rw [fieldAction,fst_sub,fst_inl]
  exact congrArg (_ - ·) (congrArg w.integrate (potential_base _ _ _ _ _ _ _))

def FixedBoundary (w : Window U) (B : Fin (n+1) → Functions U) : Prop :=
  ∀ x : Point U, w.OnBoundary x → ∀ i, sample x (B i) = 0

theorem FixedBoundary.lower {w : Window U} {B : Fin (n+1) → Functions U}
    (hb : FixedBoundary w B) (g : Fin (n+1) → Fin (n+1) → Functions U) :
    FixedBoundary w (PerfectPairing.lower g B) := by
  intro x hx i
  simp only [PerfectPairing.lower,map_sum,map_mul,hb x hx,mul_zero,Finset.sum_const_zero]

abbrev fieldCurrent (g h F : Fin (n+1) → Fin (n+1) → Functions U) (half : Functions U) :=
  div Synthetic.diff (christoffel Synthetic.diff g h half) h F

variable {g h : Fin (n+1) → Fin (n+1) → Functions U} {half κ ρ : Functions U}

theorem field_first (w : Window U) (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (ck : ∀ i, Synthetic.diff i κ = 0)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (alt : ∀ i j, F i j = -F j i)
    (Λ : Functions U) (v : Fin (n+1) → Functions U) :
    (fieldAction w g h F half Λ κ ρ (lower g v)).snd =
      w.integrate ((κ+κ) * ρ * form (fieldCurrent g h F half) v) -
        w.surface (potentialFlux h F κ ρ v) := by
  have e := potential_parts m diff_partial (christoffel_compatible m _ two)
    (christoffel_torsionFree m _ _) two det ck F alt v
  rw [fieldAction,snd_sub,snd_inl,zero_sub,← w.integrate_divergence]
  change -w.integrate (potentialCost _ _ _ _ _ _ _).snd = _
  rw [e,map_sub,neg_sub]
  rfl

theorem field_fixed (w : Window U) (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (ck : ∀ i, Synthetic.diff i κ = 0)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (alt : ∀ i j, F i j = -F j i)
    (Λ : Functions U) (v : Fin (n+1) → Functions U) (fixed : FixedBoundary w v) :
    (fieldAction w g h F half Λ κ ρ (lower g v)).snd =
      w.integrate ((κ+κ) * ρ * form (fieldCurrent g h F half) v) := by
  have no : w.surface (potentialFlux h F κ ρ v) = 0 := by
    apply w.no_flux
    intro x hx i
    rw [potentialFlux,map_mul,((fixed.lower F).lower h) x hx,mul_zero]
  rw [field_first w m two det ck F alt,no,sub_zero]

end GR.Synthetic.Cubical
