import comparison.Flat
import comparison.FrameDescent
import gravity.Mixed

/-! A conformal, spacetime-constant family over the first-order disk.
All frame identities hold in the ring of a plot before reduction. -/
namespace ToposProof.Gravity.Dilation
open GR.Synthetic GR.Synthetic.Formal Base Model Four Koszul Coordinates Lorentz
noncomputable section
section Algebra
variable {A : Type*} [CommRing A]

def diagonal (a : A) : Lorentz.Array A :=
  fun i j => if i = j then a * Lorentz.sign A i else 0

def scaled (b : A) : Lorentz.Array A := fun i j => if i = j then b else 0

theorem symmetric (a : A) (i j : K) : diagonal a i j = diagonal a j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [diagonal, ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem inverse (a b : A) (h : a * b = 1) : GR.Metric (diagonal a) (diagonal b) where
  symm := symmetric a
  invSymm := symmetric b
  inv i j := by
    simp only [diagonal, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split
    · rw [mul_mul_mul_comm, h, sign_sq, one_mul]
    · exact mul_zero _

theorem orthonormal (a b : A) (h : a * b * b = 1) : Frame (diagonal a) (scaled b) := by
  intro i j
  simp only [GR.PerfectPairing.gram, scaled, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, diagonal]
  split
  · subst j
    rw [show b * b * (a * sign A i) = (a * b * b) * sign A i by ring, h, one_mul]
  · rfl

theorem unit_factor (d : A) (nil : d * d = 0) : (1 + d) * (1 - d) = 1 := by
  rw [show (1 + d) * (1 - d) = 1 - d * d by ring, nil, sub_zero]

theorem rescale (d h : A) (nil : d * d = 0) (two : h + h = 1) :
    (1 + d) * (1 - h * d) * (1 - h * d) = 1 := by
  rw [mul_assoc, show (1 - h*d) * (1 - h*d) = 1 - (h+h)*d + h*h*(d*d) by ring,
    nil, two, mul_zero, one_mul, add_zero]
  exact unit_factor d nil

end Algebra

variable {X Y : Sheaf} {A : Stage}

def diag (a : Hom X line) : Hom X Four.Matrix :=
  tabulate fun i => tabulate fun j =>
    if i = j then if i = 0 then negate.comp a else a else zero.comp (E.bang X)

def basisAt (a : Hom X line) (i : K) : Hom X V :=
  tabulate fun j => if i = j then a else zero.comp (E.bang X)

theorem coefficients (a : Hom X line) (x : X.space.obj A) :
    entries (diag a) x = diagonal (a.app x) := by
  funext i j
  simp only [entries, entry₂, diag, entry, diagonal, sign]
  split
  · split
    · rw [mul_neg, mul_one]
      rfl
    · rw [mul_one]
  · rfl

theorem basis (a : Hom X line) (x : X.space.obj A) :
    values (basisAt a) x = scaled (a.app x) := by
  funext i j
  simp only [values, components, basisAt, entry, scaled]
  split <;> rfl

variable (d : Hom X delta)

def up : Hom X line := plus.comp (E.pair (unit.comp (E.bang X)) (inc.comp d))
def down : Hom X line :=
  plus.comp (E.pair (unit.comp (E.bang X)) (negate.comp (inc.comp d)))

def stretch : Hom X line :=
  plus.comp (E.pair (unit.comp (E.bang X))
    (negate.comp (times.comp (E.pair (half.comp (E.bang X)) (inc.comp d)))))

abbrev metric := diag (up d)
abbrev axesAt := basisAt (stretch d)
abbrev velocity := axesAt d 0

theorem up_at (x : X.space.obj A) : (up d).app x = 1 + inc.app (d.app x) := rfl

theorem down_at (x : X.space.obj A) : (down d).app x = 1 - inc.app (d.app x) := by
  rw [sub_eq_add_neg]
  rfl

theorem stretch_at (x : X.space.obj A) : (stretch d).app x =
    1 - half.app ((E.bang X).app x) * inc.app (d.app x) := by
  rw [sub_eq_add_neg]
  rfl

theorem metric_law (x : X.space.obj A) :
    GR.Metric (entries (metric d) x) (entries (diag (down d)) x) := by
  rw [metric, coefficients, coefficients, up_at, down_at]
  exact inverse _ _ (unit_factor _ (square (d.app x)))

theorem frame_law (x : X.space.obj A) :
    Frame (entries (metric d) x) (values (axesAt d) x) := by
  rw [metric, axesAt, coefficients, basis, up_at, stretch_at]
  exact orthonormal _ _ (rescale _ _ (square (d.app x)) (real_halves ((E.bang X).app x)))

theorem lorentz : Signature (metric d) := by
  have m := from_metric (fun _ x => metric_law d x)
  refine (signature_iff _).mpr ⟨(perfect_iff _).mpr ⟨m.1, _, m.2⟩, ?_⟩
  exact has_frame ((at_stages _ (axesAt d)).mpr (fun _ x => frame_law d x))

theorem unit_observer (x : X.space.obj A) :
    (apply₂ (form (metric d)) (velocity d) (velocity d)).app x = -1 := by
  rw [form_gram]
  exact (frame_law d x 0 0).trans (by simp [sign])

theorem timelike : Order.Strict (apply₂ (form (metric d)) (velocity d) (velocity d)) := by
  apply (Order.reductions _).mpr
  intro B x T φ p
  rw [unit_observer, map_neg, map_one]
  exact neg_one_lt_zero

#print axioms lorentz
#print axioms timelike
end
end ToposProof.Gravity.Dilation
