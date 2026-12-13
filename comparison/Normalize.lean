import comparison.Orthogonal
import GR.OpenScalars
import GR.ScalarDescent

/-! Strict positivity on an ordinary open neighbourhood suffices to
normalize the four orthogonal vectors in its smooth function ring.
The resulting frame equations hold on every generalized point. -/
namespace ToposProof.Gravity.Lorentz
open GR.Synthetic GR.PerfectPairing GR.Smooth GR.Synthetic.Cubical
noncomputable section
variable {U V : Domain Four} {g e : Array (Functions U)}

theorem sample_cut (i : V.carrier ⊆ U.carrier) (x : Point V) (r : Functions U) :
    sample x (cutScalar i r) = sample (U := U) ⟨x.val, i x.property⟩ r := by
  obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective r
  rw [cut_smooth, Patch.sample_smooth, Patch.sample_smooth, restr_apply]

theorem positive_near (a : Four → Functions U) (x : Point U)
    (h : ∀ i, 0 < sample x (a i)) :
    ∃ (V : Domain Four) (sub : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
      ∀ (y : Point V) (i : Four), 0 < sample y (cutScalar sub (a i)) := by
  let W := fun i => U.carrier ∩ readout (a i) ⁻¹' Set.Ioi 0
  have op (i : Four) : IsOpen (W i) :=
    (readout_smooth _).continuousOn.isOpen_inter_preimage U.isOpen isOpen_Ioi
  let V : Domain Four := ⟨⋂ i, W i, isOpen_iInter_of_finite op⟩
  have sub : V.carrier ⊆ U.carrier := fun _ m => (Set.mem_iInter.mp m 0).1
  refine ⟨V,sub,Set.mem_iInter.mpr fun i => ⟨x.property, ?_⟩, ?_⟩
  · change 0 < readout (a i) x.val
    rw [readout_at]
    exact h i
  · intro y i
    rw [sample_cut, ← readout_at]
    exact (Set.mem_iInter.mp y.property i).2

theorem scale_exists (a : Functions U) (h : ∀ x : Point U, 0 < sample x a) :
    ∃ t : Functions U, (t * t) * a = 1 := by
  let r := smoothEquiv U (mk U (fun x => √(readout a x))
    ((readout_smooth a).sqrt (fun x hx =>
      (readout_at _ ⟨x,hx⟩).trans_ne (h ⟨x,hx⟩).ne')))
  have value (x : Point U) : sample x r = √(sample x a) := by
    unfold r
    rw [Patch.sample_smooth, ← readout_at]
    rfl
  have sq : r * r = a := by
    apply sample_ext
    intro x
    rw [map_mul, value, Real.mul_self_sqrt (h x).le]
  have nz (x : Point U) : sample x r ≠ 0 := (value x).trans_ne (Real.sqrt_pos_of_pos (h x)).ne'
  let t := Patch.recip r nz
  have inv : r * t = 1 := Patch.mul_recip _ _
  exact ⟨t, calc
    _ = (r * t) * (r * t) := by rw [← sq]; ring
    _ = 1 := by rw [inv, one_mul]⟩

def weight (g e : Array (Functions U)) (i : Four) :=
  sign (Functions U) i * gram g (e i) (e i)

theorem normalize (orth : ∀ i j, i ≠ j → gram g (e i) (e j) = 0)
    (h : ∀ (i : Four) (x : Point U), 0 < sample x (weight g e i)) :
    ∃ u, Frame g u := by
  choose t ht using fun i => scale_exists _ (h i)
  let u : Array (Functions U) := fun i k => t i * e i k
  have pair (i j : Four) : gram g (u i) (u j) = t i * t j * gram g (e i) (e j) := by
    simp only [gram, u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  refine ⟨u,fun i j => ?_⟩
  rw [pair]
  split
  · subst j
    calc
      _ = sign (Functions U) i * sign (Functions U) i * (t i * t i * gram g (e i) (e i)) := by
        rw [sign_sq, one_mul]
      _ = sign (Functions U) i * (t i * t i * weight g e i) := by unfold weight; ring
      _ = _ := by rw [ht i, mul_one]
  · rename_i ne
    rw [orth i j ne, mul_zero]

theorem map_sign {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (i : Four) :
    f (sign A i) = sign B i := by
  unfold sign
  split <;> simp

theorem frame_near (symm : ∀ i j, g i j = g j i) (x : Point U)
    (h : Signature (fun ij => sample x (g ij.1 ij.2))) :
    ∃ (V : Domain Four) (sub : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
      ∃ u, Frame (map (cutScalar sub) g) u := by
  obtain ⟨v,hv⟩ := (signature (map (sample x) g)).mp h
  let v' := map (Patch.real U) v
  have init : map (sample x) v' = v :=
    funext fun i => funext fun j => Patch.sample_real x (v i j)
  have frame : Frame (map (sample x) g) (map (sample x) v') := init.symm ▸ hv
  obtain ⟨e,orth,he⟩ := orthogonal symm frame
  have pos (i : Four) : 0 < sample x (weight g e i) := by
    rw [weight, map_mul, map_sign, map_gram]
    change 0 < sign ℝ i * gram (map (sample x) g) (map (sample x) e i) (map (sample x) e i)
    rw [he, init, hv, ite_eq_left rfl, sign_sq]
    exact zero_lt_one
  obtain ⟨V, sub, hx, m⟩ := positive_near _ x pos
  let r : Functions U →+* Functions V := cutScalar sub
  refine ⟨V, sub, hx, normalize (e := map r e) ?_ ?_⟩
  · intro i j ne
    exact (map_gram r g (e i) (e j)).symm.trans
      ((congrArg r (orth i j ne)).trans (map_zero r))
  · intro i y
    have p : r (weight g e i) = weight (map r g) (map r e) i := by
      rw [weight, map_mul, map_sign, map_gram]
      rfl
    rw [← p]
    exact m y i

def LocallyFramed (g : Array (Functions U)) : Prop :=
  ∀ x : Point U, ∃ (V : Domain Four) (sub : V.carrier ⊆ U.carrier),
    x.val ∈ V.carrier ∧ ∃ u, Frame (map (cutScalar sub) g) u

theorem classic_iff (symm : ∀ i j, g i j = g j i) :
    LorentzChart g ↔ LocallyFramed g := by
  refine ⟨fun h x => frame_near symm x (h x), ?_⟩
  intro h x
  obtain ⟨V,sub,hx,e,frame⟩ := h x
  let y : Point V := ⟨x.val,hx⟩
  have same : map (sample y) (map (cutScalar sub) g) = map (sample x) g :=
    funext fun i => funext fun j => sample_cut sub y (g i j)
  apply (signature (map (sample x) g)).mpr
  rw [← same]
  exact ⟨_, frame.map _⟩

#print axioms classic_iff
end
end ToposProof.Gravity.Lorentz
