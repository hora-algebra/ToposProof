import GR.OpenLorentz

/-! Lorentz frames over a commutative ring. A square frame satisfying the
sixteen inner products already has the reconstruction property, even
over a ring with nilpotents. -/
namespace ToposProof.Gravity.Lorentz
open GR.Synthetic GR.PerfectPairing GR.Smooth
noncomputable section
variable {A B : Type*} [CommRing A] [CommRing B]

abbrev Array (A : Type*) := Four → Four → A

def sign (A : Type*) [CommRing A] (i : Four) : A := if i = 0 then -1 else 1

theorem sign_sq (i : Four) : sign A i * sign A i = 1 := by
  unfold sign
  split <;> simp

def Frame (g e : Array A) : Prop :=
  ∀ i j : Four, gram g (e i) (e j) = if i = j then sign A i else 0

def map (f : A →+* B) (g : Array A) : Array B := fun i j => f (g i j)

theorem map_gram (f : A →+* B) (g : Array A) (v w : Four → A) :
    f (gram g v w) = gram (map f g) (f ∘ v) (f ∘ w) := by
  simp only [gram, map_sum, map_mul, map, Function.comp_apply]

theorem Frame.map {g e : Array A} (h : Frame g e) (f : A →+* B) :
    Frame (map f g) (map f e) := by
  intro i j
  change gram (Lorentz.map f g) (f ∘ e i) (f ∘ e j) = _
  rw [← map_gram, h]
  split
  · unfold sign
    split <;> simp
  · exact map_zero f

theorem reconstruction {g e : Array A} (h : Frame g e) (v : Four → A) (k : Four) :
    v k = ∑ i, (sign A i * gram g (e i) v) * e i k := by
  let S : Matrix Four Four A := Matrix.of fun i j => e j i
  let T : Matrix Four Four A := Matrix.of fun i j => sign A i * ∑ a, e i a * g a j
  have col (w : Four → A) (i : Four) :
      T.mulVec w i = sign A i * gram g (e i) w := by
    simp only [Matrix.mulVec, dotProduct, T, Matrix.of_apply, gram,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have inverse : T * S = 1 := by
    ext i j
    change T.mulVec (e j) i = _
    rw [col, h, Matrix.one_apply]
    split
    · exact sign_sq i
    · simp
  have back : S.mulVec (T.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp inverse, Matrix.one_mulVec]
  refine (congrFun back.symm k).trans ?_
  change (∑ i, e i k * T.mulVec v i) = _
  exact Finset.sum_congr rfl fun i _ => by rw [col, mul_comm (e i k)]

private theorem left (g e : Array ℝ) (v w : Four → ℝ) :
    gram g (columns e v) w = ∑ i, v i * gram g (e i) w := by
  simp only [gram, columns_apply, Finset.sum_mul, Finset.mul_sum]
  conv =>
    rhs
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv =>
    rhs
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem right (g e : Array ℝ) (v w : Four → ℝ) :
    gram g v (columns e w) = ∑ i, w i * gram g v (e i) := by
  simp only [gram, columns_apply, Finset.sum_mul, Finset.mul_sum]
  conv =>
    rhs
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv =>
    rhs
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem signature (g : Array ℝ) :
    Signature (fun z => g z.1 z.2) ↔ ∃ e, Frame g e := by
  constructor
  · rintro ⟨L,eq⟩
    refine ⟨fun i => L (dir i), ?_⟩
    intro i j
    change (∑ a : Four, ∑ b : Four, L (dir i) a * L (dir j) b * g a b) = _
    rw [eq, Cubical.diagonal_value, Cubical.lorentzDiagonal, Matrix.diagonal_apply]
    rfl
  · rintro ⟨e,h⟩
    apply Patch.signature_of_map _ (columns e)
    intro v w
    rw [left]
    unfold Frame at h
    simp [right, h, mul_ite]
    rw [Fin.sum_univ_four]
    norm_num [sign, minkowski]

#print axioms reconstruction
#print axioms signature
end
end ToposProof.Gravity.Lorentz
