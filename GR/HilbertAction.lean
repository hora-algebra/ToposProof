import GR.ActionBoundary
import GR.WindowTests

/-!
# The integrated Einstein–Hilbert action

The dual action integrates both coefficients over the same region.
Its first variation is the Einstein pairing plus the signed face
integrals of an explicit differential form. Testing the integrated
law on all boxes recovers the field equation for a symmetric source.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth GR.Variation TrivSqZeroExt
open scoped DualNumber
variable {n : ℕ} {U : Domain (Fin (n+1))}
  {g h K : Fin (n+1) → Fin (n+1) → Functions U} {half ρ : Functions U}

def Window.integrateDual (w : Window U) : (Functions U)[ε] →+ ℝ[ε] where
  toFun f := (w.integrate f.fst,w.integrate f.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_add' _ _ := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)

def action (w : Window U) (g h : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ ρ : Functions U) : ℝ :=
  w.integrate (hilbert Synthetic.diff (christoffel Synthetic.diff g h half) h Λ ρ)

def dualAction (w : Window U) (l : Lift g h ρ K) (half Λ : Functions U) : ℝ[ε] :=
  w.integrateDual (l.lagrangian Synthetic.diff half Λ)

theorem action_base (w : Window U) (l : Lift g h ρ K) (half Λ : Functions U) :
    (dualAction w l half Λ).fst = action w g h half Λ ρ :=
  congrArg w.integrate (l.lagrangian_base Synthetic.diff half Λ)

abbrev metricRicci (g h : Fin (n+1) → Fin (n+1) → Functions U) (half : Functions U) :=
  ricci (curvature Synthetic.diff (christoffel Synthetic.diff g h half))

theorem action_variation (w : Window U) (l : Lift g h ρ K) (two : half + half = 1)
    (Λ : Functions U) :
    (dualAction w l half Λ).snd =
      w.integrate (ρ * trace K (einstein g h (metricRicci g h half) half Λ)) +
      w.surface (l.current Synthetic.diff half) := by
  change w.integrate (l.lagrangian Synthetic.diff half Λ).snd = _
  rw [l.first _ _ _ diff_partial two,map_add,← w.integrate_divergence]
  rfl

/-- The first jet of the inverse metric perturbation is fixed on all faces. -/
def FixedJet (w : Window U) (K : Fin (n+1) → Fin (n+1) → Functions U) : Prop :=
  ∀ x : Point U, w.OnBoundary x →
    (∀ i j, sample x (K i j) = 0) ∧ (∀ a i j, sample x (Synthetic.diff a (K i j)) = 0)

theorem action_fixed (w : Window U) (l : Lift g h ρ K) (m : Metric g h)
    (two : half + half = 1) (Λ : Functions U) (fixed : FixedJet w K) :
    (dualAction w l half Λ).snd =
      w.integrate (ρ * trace K (einstein g h (metricRicci g h half) half Λ)) := by
  rw [action_variation w l two, w.no_flux _ (fun x hx =>
    l.current_zero m diff_partial (sample x) (fixed x hx).1 (fixed x hx).2 half),add_zero]

def WithBoundary (g h T : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ ρ : Functions U) : Prop :=
  ∀ (w : Window U) (K : Fin (n+1) → Fin (n+1) → Functions U),
    (∀ i j, K i j = K j i) → ∀ l : Lift g h ρ K,
    (dualAction w l half Λ).snd =
      w.integrate (ρ * trace K (fun i j => κ * T i j)) +
      w.surface (l.current Synthetic.diff half)

theorem field_iff_boundary (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (Λ κ : Functions U)
    (T : Fin (n+1) → Fin (n+1) → Functions U) (sym : ∀ i j, T i j = T j i) :
    Field g h (metricRicci g h half) T half Λ κ ↔ WithBoundary g h T half Λ κ ρ := by
  rw [field_iff_variation m diff_partial two det Λ κ T sym]
  constructor
  · intro law w K sk l
    change w.integrate (l.lagrangian Synthetic.diff half Λ).snd = _
    have e := law K sk l.G l.z l.base l.metric l.density l.square
    exact (congrArg w.integrate e).trans
      ((map_add _ _ _).trans (congrArg (_ + ·) (w.integrate_divergence _)))
  · intro law K sk H G z e m' ez det'
    let l : Lift g h ρ K := ⟨G,z,e,m',ez,det'⟩
    apply Window.separate
    intro w
    rw [map_add]
    exact (law w K sk l).trans
      (congrArg (_ + ·) (w.integrate_divergence (l.current Synthetic.diff half)).symm)

end GR.Synthetic.Cubical
