import GR.ElectromagneticAction
import GR.Stationary

/-!
# Einstein–Maxwell metric stationarity

In the convention without an overall gravitational factor the density
is ρ(R−2Λ−κ F²/2). Variation of this single integrated functional in
the inverse metric yields the Einstein equation with Maxwell stress.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth GR.Variation TrivSqZeroExt
open scoped DualNumber
variable {n : ℕ} {U : Domain (Fin (n+1))} {g h K : Fin (n+1) → Fin (n+1) → Functions U}
  {half ρ : Functions U}

def combined (w : Window U) (g h F : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ ρ : Functions U) : ℝ :=
  action w g h half Λ ρ - w.integrate (electromagneticCost h F half κ ρ)

def metricAction (w : Window U) (l : Lift g h ρ K) (F : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ : Functions U) : ℝ[ε] :=
  dualAction w l half Λ - w.integrateDual
    (electromagneticCost (raised h K) (constantField F) (inl half) (inl κ) l.z)

theorem metric_base (w : Window U) (l : Lift g h ρ K)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (half Λ κ : Functions U) :
    (metricAction w l F half Λ κ).fst = combined w g h F half Λ κ ρ := by
  rw [metricAction,fst_sub,action_base]
  exact congrArg (_ - ·) (congrArg w.integrate (cost_base l F half κ))

theorem metric_first (w : Window U) (l : Lift g h ρ K) (two : half + half = 1)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (alt : ∀ i j, F i j = -F j i)
    (Λ κ : Functions U) :
    (metricAction w l F half Λ κ).snd = (dualAction w l half Λ).snd -
      w.integrate (ρ * trace K (fun i j => κ * maxwellStress g h F half i j)) := by
  rw [metricAction,snd_sub]
  exact congrArg (_ - ·) (congrArg w.integrate (cost_metric l two F alt κ))

def MetricStationary (g h F : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ ρ : Functions U) : Prop :=
  ∀ (w : Window U) (K : Fin (n+1) → Fin (n+1) → Functions U),
    (∀ i j, K i j = K j i) → FixedJet w K → ∀ l : Lift g h ρ K,
    (metricAction w l F half Λ κ).snd = 0

theorem maxwell_metric_iff (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det)
    (F : Fin (n+1) → Fin (n+1) → Functions U) (alt : ∀ i j, F i j = -F j i)
    (Λ κ : Functions U) :
    Field g h (metricRicci g h half) (maxwellStress g h F half) half Λ κ ↔
      MetricStationary g h F half Λ κ ρ := by
  rw [field_iff_stationary m two det Λ κ _ (maxwellStress_symm m F half)]
  unfold MetricStationary Stationary
  simp only [metric_first _ _ two F alt,sub_eq_zero]

end GR.Synthetic.Cubical
