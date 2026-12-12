import GR.Chart
import GR.CurvatureChart
import GR.FieldChart

/-! Covariance of the metric Einstein equation, including local detection
by a family of charts. Each side computes its own Levi-Civita connection. -/

namespace GR

variable {A B I : Type*} [CommRing A] [CommRing B] [Fintype I] [DecidableEq I]
variable {d : I → A → A} {D : I → B → B} {f : A →+* B} {J K : I → I → B}
variable {g h t : I → I → A} {half Λ κ : A}

theorem ricci_covariance (ch : Chart d D f J K) (hd : Partial D)
    (m : Metric g h) (two : half + half = 1) :
    ricci (curvature D (christoffel D (pull f J g) (pullInv f K h) (f half))) =
    pull f J (ricci (curvature d (christoffel d g h half))) :=
  ricci_chart ch (curvature_chart ch hd (christoffel_chart ch hd m (metric_chart ch m) two))

theorem einstein_covariance (ch : Chart d D f J K) (hd : Partial D)
    (m : Metric g h) (two : half + half = 1) (Λ : A) :
    einstein (pull f J g) (pullInv f K h)
      (ricci (curvature D (christoffel D (pull f J g) (pullInv f K h) (f half)))) (f half) (f Λ) =
    pull f J (einstein g h (ricci (curvature d (christoffel d g h half))) half Λ) := by
  rw [ricci_covariance ch hd m two, einstein_chart ch]

theorem field_covariance (ch : Chart d D f J K) (hd : Partial D)
    (m : Metric g h) (two : half + half = 1)
    (hf : Field g h (ricci (curvature d (christoffel d g h half))) t half Λ κ) :
    Field (pull f J g) (pullInv f K h)
      (ricci (curvature D (christoffel D (pull f J g) (pullInv f K h) (f half))))
      (pull f J t) (f half) (f Λ) (f κ) := by
  rw [ricci_covariance ch hd m two]
  exact field_chart ch hf

theorem field_covariance_iff (ch : Chart d D f J K) (hd : Partial D)
    (m : Metric g h) (two : half + half = 1) (inj : Function.Injective f) :
    Field g h (ricci (curvature d (christoffel d g h half))) t half Λ κ ↔
    Field (pull f J g) (pullInv f K h)
      (ricci (curvature D (christoffel D (pull f J g) (pullInv f K h) (f half))))
      (pull f J t) (f half) (f Λ) (f κ) := by
  refine ⟨field_covariance ch hd m two, ?_⟩
  intro hf i j
  rw [ricci_covariance ch hd m two] at hf
  exact inj (field_reflect ch hf i j)

/-- An equation for global data can be checked after jointly faithful
restriction. No inverse ring maps or gluing axiom are assumed. -/
theorem field_covariance_joint {U : Type*} {R : U → Type*} [∀ u, CommRing (R u)]
    {δ : (u : U) → I → R u → R u} {p : (u : U) → A →+* R u}
    {M N : (u : U) → I → I → R u}
    (ch : ∀ u, Chart d (δ u) (p u) (M u) (N u)) (hd : ∀ u, Partial (δ u))
    (m : Metric g h) (two : half + half = 1)
    (sep : ∀ x y : A, (∀ u, p u x = p u y) → x = y) :
    Field g h (ricci (curvature d (christoffel d g h half))) t half Λ κ ↔
    ∀ u, Field (pull (p u) (M u) g) (pullInv (p u) (N u) h)
      (ricci (curvature (δ u) (christoffel (δ u) (pull (p u) (M u) g)
        (pullInv (p u) (N u) h) (p u half))))
      (pull (p u) (M u) t) (p u half) (p u Λ) (p u κ) := by
  refine ⟨fun hf u ↦ field_covariance (ch u) (hd u) m two hf, ?_⟩
  intro hf i j
  apply sep
  intro u
  have hu := hf u
  rw [ricci_covariance (ch u) (hd u) m two] at hu
  exact field_reflect (ch u) hu i j

end GR
