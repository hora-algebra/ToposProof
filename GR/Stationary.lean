import GR.BoundaryTests

/-!
# An integrated variational characterization of the field equation

The variations fix the first jet on each face. The source enters as
prescribed virtual work. In vacuum this is stationarity of the
Einstein–Hilbert action itself.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth GR.Variation
variable {n : ℕ} {U : Domain (Fin (n+1))}

def Stationary (g h T : Fin (n+1) → Fin (n+1) → Functions U)
    (half Λ κ ρ : Functions U) : Prop :=
  ∀ (w : Window U) (K : Fin (n+1) → Fin (n+1) → Functions U),
    (∀ i j, K i j = K j i) → FixedJet w K → ∀ l : Lift g h ρ K,
    (dualAction w l half Λ).snd = w.integrate (ρ * trace K (fun i j => κ * T i j))

variable {g h T : Fin (n+1) → Fin (n+1) → Functions U} {half ρ Λ κ : Functions U}

theorem Stationary.test_pairing (s : Stationary g h T half Λ κ ρ)
    (m : Metric g h) (two : half + half = 1) (det : ρ^2 = -(Matrix.of g).det)
    (H : Fin (n+1) → Fin (n+1) → Functions U) (sh : ∀ i j, H i j = H j i) :
    ρ * trace H (einstein g h (metricRicci g h half) half Λ) =
      ρ * trace H (fun i j => κ * T i j) := by
  let E := einstein g h (metricRicci g h half) half Λ
  let S := fun i j => κ * T i j
  let r := ρ * trace H E - ρ * trace H S
  apply sub_eq_zero.mp
  apply Window.test_separates
  intro w
  let K := fun i j => w.test r * H i j
  have sk (i j) : K i j = K j i := congrArg (w.test r * ·) (sh i j)
  obtain ⟨l⟩ := exists_lift m two det sk
  have e : w.integrate (ρ * trace K E) = w.integrate (ρ * trace K S) :=
    (action_fixed w l m two Λ (w.fixed_test r H)).symm.trans (s w K sk (w.fixed_test r H) l)
  have scale (P : Fin (n+1) → Fin (n+1) → Functions U) :
      ρ * trace K P = w.test r * (ρ * trace H P) := by
    rw [mul_left_comm (w.test r)]
    simp only [trace,K,Finset.mul_sum,mul_assoc]
  change w.integrate (w.test r * (ρ * trace H E - ρ * trace H S)) = 0
  rw [mul_sub,← scale,← scale,map_sub,e,sub_self]

theorem field_iff_stationary (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (Λ κ : Functions U)
    (T : Fin (n+1) → Fin (n+1) → Functions U) (sym : ∀ i j, T i j = T j i) :
    Field g h (metricRicci g h half) T half Λ κ ↔ Stationary g h T half Λ κ ρ := by
  constructor
  · intro f w K _ fixed l
    rw [action_fixed w l m two Λ fixed,show einstein g h (metricRicci g h half) half Λ =
      (fun i j => κ * T i j) from funext fun i => funext (f i)]
  · intro s
    apply (field_iff_boundary m two det Λ κ T sym).mpr
    intro w K sk l
    rw [action_variation w l two, s.test_pairing m two det K sk]

theorem vacuum_iff_stationary (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (Λ : Functions U) :
    (∀ i j, einstein g h (metricRicci g h half) half Λ i j = 0) ↔
      ∀ (w : Window U) (K : Fin (n+1) → Fin (n+1) → Functions U),
        (∀ i j, K i j = K j i) → FixedJet w K → ∀ l : Lift g h ρ K,
        (dualAction w l half Λ).snd = 0 := by
  simpa only [Field,Stationary,trace,mul_zero,Finset.sum_const_zero,map_zero] using
    field_iff_stationary m two det Λ 1 (fun _ _ => 0) (fun _ _ => rfl)

end GR.Synthetic.Cubical
