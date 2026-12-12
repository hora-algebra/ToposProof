import GR.EdgeMetric

/-!
# Levi-Civita as a problem about infinitesimal arrows

A datum is a matrix on each generic axis edge, reducing to the identity.
Its columns transport endpoint vectors back. The conditions are stated as
equalities of infinitesimal points and pairings, with no connection
coefficients in either condition. Coefficients are recovered by projection.
-/

namespace GR
open TrivSqZeroExt
open scoped DualNumber

variable {A I : Type*} [CommRing A] [DecidableEq I]

structure MicroConnection (I A : Type*) [CommRing A] [DecidableEq I] where
  mat : I → I → I → A[ε]
  unit : ∀ i a b, (mat i a b).fst = axis b a

namespace MicroConnection
variable (P : MicroConnection I A)

def coeff (a i b : I) : A := (P.mat i a b).snd

def ofCoeff (Γ : I → I → I → A) : MicroConnection I A where
  mat i a b := (axis b a, Γ a i b)
  unit _ _ _ := rfl

theorem recover : ofCoeff P.coeff = P := by
  cases P with
  | mk M h =>
    unfold ofCoeff
    congr 1
    funext i a b
    apply TrivSqZeroExt.ext
    · exact (h i a b).symm
    · rfl

theorem coeff_of (Γ : I → I → I → A) : (ofCoeff Γ).coeff = Γ := rfl

/-- Evaluate a transported column at an edge of length t. -/
def column (t : A[ε][ε]) (i a b : I) : A[ε][ε] :=
  inl (inl (P.mat i a b).fst) + t * inl (inl (P.mat i a b).snd)

/-- Move by t along i, then u along the forward transport of the j-axis. -/
def corner (t u : A[ε][ε]) (i j a : I) : A[ε][ε] :=
  t * inl (inl (axis i a)) + u * P.column (-t) i a j

def Closes : Prop :=
  ∀ i j a, P.corner (Curve.side₁ A) (Curve.side₂ A) i j a =
    P.corner (Curve.side₂ A) (Curve.side₁ A) j i a

private theorem corner_eq (t u : A[ε][ε]) (i j a : I) :
    P.corner t u i j a =
      t * inl (inl (axis i a)) + u * inl (inl (axis j a)) -
      t * u * inl (inl (P.coeff a i j)) := by
  rw [corner, column, P.unit]
  unfold coeff
  ring

theorem closes_iff : P.Closes ↔ TorsionFree P.coeff := by
  unfold Closes
  simp only [corner_eq]
  constructor
  · intro h a i j
    have e := h i j a
    rw [add_comm, mul_comm (Curve.side₂ A) (Curve.side₁ A), sub_right_inj] at e
    have he := congrArg (fun x : A[ε][ε] => x.snd.snd) e
    simp only [Curve.mixed_coeff, fst_inl] at he
    exact he
  · intro h i j a
    rw [h a i j, mul_comm (Curve.side₂ A) (Curve.side₁ A), add_comm]

variable [Fintype I] {d : I → A → A} {g h : I → I → A}

def gram (g : I → I → A) (i j k : I) : A[ε] :=
  ∑ a, ∑ b, (P.mat i a j * P.mat i b k) * inl (g a b)

def Isometric (d : I → A → A) (g : I → I → A) : Prop :=
  ∀ i j k, P.gram g i j k = (g j k, d i (g j k))

theorem gram_fst (i j k : I) : (P.gram g i j k).fst = g j k := by
  simp [gram, fst_sum, unit, axis, ite_mul, mul_ite]

theorem gram_snd (i j k : I) :
    (P.gram g i j k).snd = ∑ a, (P.coeff a i j * g a k + P.coeff a i k * g j a) := by
  simp only [gram, snd_sum, DualNumber.snd_mul, fst_inl, snd_inl, mul_zero, zero_add,
    P.unit, axis, add_mul, ite_mul, mul_ite, mul_one, one_mul, zero_mul, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [coeff, add_comm]

theorem isometric_iff : P.Isometric d g ↔ Compatible d g P.coeff := by
  constructor
  · intro H i j k
    have e := congrArg TrivSqZeroExt.snd (H i j k)
    rw [gram_snd] at e
    exact e.symm
  · intro H i j k
    apply TrivSqZeroExt.ext
    · exact P.gram_fst i j k
    · rw [P.gram_snd]
      exact (H i j k).symm

theorem unique (m : Metric g h) (d : I → A → A) {half : A} (two : half + half = 1) :
    ∃! Q : MicroConnection I A, Q.Closes ∧ Q.Isometric d g := by
  obtain ⟨Γ, ⟨tf, co⟩, uniq⟩ := leviCivita m d two
  refine ⟨ofCoeff Γ, ⟨(closes_iff _).mpr tf, (isometric_iff _).mpr co⟩, ?_⟩
  intro Q good
  rw [← Q.recover, uniq _ ⟨Q.closes_iff.mp good.1, Q.isometric_iff.mp good.2⟩]

/-- Reading each matrix as a transport along the generic coordinate curve
recovers exactly the input matrix. -/
theorem mat_edge (hd : Partial d) (i a b : I) :
    (coordCurve hd i).extend.edge P.coeff ε (axis b) a = P.mat i a b := by
  have e : (coordCurve hd i).extend.coeff P.coeff a b = inl (P.coeff a i b) := by
    simp [Curve.coeff, Curve.extend, coordCurve, axis, apply_ite TrivSqZeroExt.inl]
  have base : (axis b a : A[ε]) = inl (axis b a : A) := by
    unfold axis
    split <;> rfl
  rw [Curve.edge, show (∑ k, (coordCurve hd i).extend.coeff P.coeff a k * axis b k) =
    (coordCurve hd i).extend.coeff P.coeff a b by simp [axis], e, base, ← P.unit i]
  apply TrivSqZeroExt.ext <;> simp [coeff]

end MicroConnection
end GR
