import GR.ChartDefs

/-! Levi-Civita coefficients under differential changes of chart.
Pull back the connection, check torsion and metric compatibility,
and apply uniqueness. -/

namespace GR

variable {A : Type*} {B : Type*} {I : Type*} [CommRing A] [CommRing B] [Fintype I]
variable {d : I → A → A} {D : I → B → B} {f : A →+* B} {J K : I → I → B}
variable {g h : I → I → A} {Γ : I → I → I → A} {Γ' : I → I → I → B} {half : A}

private theorem rot3 (F : I → I → I → B) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

private theorem swap13 (F : I → I → I → B) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  rw [rot3, Finset.sum_comm]

private theorem swap14 (F : I → I → I → I → B) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ e, ∑ b, ∑ c, ∑ a, F a b c e := by
  calc
    _ = ∑ b, ∑ c, ∑ e, ∑ a, F a b c e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [rot3]
    _ = _ := by rw [← rot3]

private theorem metric_grad (f : A →+* B) (J : I → I → B) (co : Compatible d g Γ) (i j k : I) :
    ∑ a, ∑ b, J a j * J b k * (∑ c, J c i * f (d c (g a b))) =
    ∑ a, ∑ b, ((∑ c, ∑ r, J c i * J r j * f (Γ a c r)) * J b k +
             J a j * (∑ c, ∑ r, J c i * J r k * f (Γ b c r))) * f (g a b) := by
  unfold Compatible at co
  simp only [co, map_sum, map_add, map_mul, Finset.mul_sum, add_mul, mul_add, Finset.sum_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [swap14]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro r _
    ring
  · apply Finset.sum_congr rfl
    intro a _
    rw [swap13]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro r _
    ring

private theorem metric_change (f : A →+* B) (J : I → I → B)
    (g : I → I → A) (Γ' : I → I → I → B) (i j k : I) :
    ∑ l, (Γ' l i j * pull f J g l k + Γ' l i k * pull f J g j l) =
    ∑ a, ∑ b, ((∑ l, J a l * Γ' l i j) * J b k + J a j * (∑ l, J b l * Γ' l i k)) * f (g a b) := by
  simp only [pull, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  rw [rot3]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro l _
  ring

variable [DecidableEq I]

theorem Transforms.compatible (tr : Transforms D f J Γ Γ')
    (ch : Chart d D f J K) (hd : Partial D) (co : Compatible d g Γ) :
    Compatible D (pull f J g) Γ' := by
  intro i j k
  rw [metric_change]
  unfold Transforms at tr
  simp only [pull, hd.sum, hd.mul, ch.chain, tr]
  have aux (a b : I) :
      ((D i (J a j) + ∑ c, ∑ r, J c i * J r j * f (Γ a c r)) * J b k +
      J a j * (D i (J b k) + ∑ c, ∑ r, J c i * J r k * f (Γ b c r))) * f (g a b) =
      (D i (J a j) * J b k + J a j * D i (J b k)) * f (g a b) +
      ((∑ c, ∑ r, J c i * J r j * f (Γ a c r)) * J b k +
        J a j * (∑ c, ∑ r, J c i * J r k * f (Γ b c r))) * f (g a b) := by ring
  simp only [aux, Finset.sum_add_distrib]
  rw [metric_grad f J co]

/-- Coordinate-change formula including the inhomogeneous derivative term. -/
def pullConnection (D : I → B → B) (f : A →+* B) (J K : I → I → B)
    (Γ : I → I → I → A) (l i j : I) : B :=
  ∑ a, K l a * (D i (J a j) + ∑ b, ∑ c, J b i * J c j * f (Γ a b c))

theorem pullConnection_transforms (ch : Chart d D f J K) (Γ : I → I → I → A) :
    Transforms D f J Γ (pullConnection D f J K Γ) := by
  intro a i j
  let u (p : I) := D i (J p j) + ∑ b, ∑ c, J b i * J c j * f (Γ p b c)
  change ∑ l, J a l * (∑ p, K l p * u p) = u a
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ch.jk]
  simp

theorem pullConnection_torsionFree (ch : Chart d D f J K) (tf : TorsionFree Γ) :
    TorsionFree (pullConnection D f J K Γ) := by
  intro l i j
  unfold pullConnection
  apply Finset.sum_congr rfl
  intro a _
  rw [ch.mixed a i j, Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [tf a c b, mul_comm (J c i)]

theorem christoffel_chart (ch : Chart d D f J K) (hd : Partial D)
    (m : Metric g h) (mp : Metric (pull f J g) (pullInv f K h))
    (two : half + half = 1) :
    Transforms D f J (christoffel d g h half) (christoffel D (pull f J g) (pullInv f K h) (f half)) := by
  have tr := pullConnection_transforms ch (christoffel d g h half)
  have tf := pullConnection_torsionFree ch (christoffel_torsionFree m d half)
  have co := tr.compatible ch hd (christoffel_compatible m d two)
  have two' : f half + f half = 1 := by rw [← map_add, two, map_one]
  rw [← christoffel_unique mp two' tf co]
  exact tr

end GR
