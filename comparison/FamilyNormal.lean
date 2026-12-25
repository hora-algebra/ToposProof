import comparison.FamilyPlain
import comparison.Normalize

/-! A Lorentz matrix of smooth functions has a smooth orthonormal frame near
each point. The functions may depend on any finite number of coordinates. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Smooth Lorentz
open ToposProof.Gravity.Four (K)
open scoped ContDiff
noncomputable section
variable {L : Type} [Fintype L] {U V : Domain L}

/-- An ambient function with the values of f on U. -/
def reading (f : Functions U) : (L → ℝ) → ℝ := extFn ((smoothEquiv U).symm f).val

theorem reading_at (f : Functions U) (x : Point U) : reading f x.val = value x f := ext_val _ x

theorem reading_smooth (f : Functions U) : ContDiffOn ℝ ∞ (reading f) U.carrier := smooth _

theorem value_cut (i : V.carrier ⊆ U.carrier) (x : Point V) (r : Functions U) :
    value x (cutScalar i r) = value (U := U) ⟨x.val, i x.property⟩ r := by
  obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective r
  rw [cut_smooth, value_smooth, value_smooth, restr_apply]

/-- The constant functions. -/
def const (U : Domain L) : ℝ →+* Functions U := (smoothEquiv U).toRingHom.comp (C U)

theorem value_const (x : Point U) (r : ℝ) : value x (const U r) = r := value_smooth x (C U r)

theorem positive_near {ι : Type} [Finite ι] (a : ι → Functions U) (x : Point U)
    (h : ∀ i, 0 < value x (a i)) :
    ∃ (V : Domain L) (sub : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
      ∀ (y : Point V) (i : ι), 0 < value y (cutScalar sub (a i)) := by
  have op (i : ι) : IsOpen (U.carrier ∩ reading (a i) ⁻¹' Set.Ioi 0) :=
    (reading_smooth _).continuousOn.isOpen_inter_preimage U.isOpen isOpen_Ioi
  let V : Domain L := ⟨U.carrier ∩ ⋂ i, U.carrier ∩ reading (a i) ⁻¹' Set.Ioi 0,
    U.isOpen.inter (isOpen_iInter_of_finite op)⟩
  have sub : V.carrier ⊆ U.carrier := fun _ m => m.1
  refine ⟨V, sub, ⟨x.property, Set.mem_iInter.mpr fun i => ⟨x.property, ?_⟩⟩, ?_⟩
  · change 0 < reading (a i) x.val
    rw [reading_at]
    exact h i
  · intro y i
    rw [value_cut, ← reading_at]
    exact (Set.mem_iInter.mp y.property.2 i).2

theorem scale_exists (a : Functions U) (h : ∀ x : Point U, 0 < value x a) :
    ∃ t : Functions U, (t * t) * a = 1 := by
  have pos {x : L → ℝ} (hx : x ∈ U.carrier) : 0 < reading a x :=
    (h ⟨x,hx⟩).trans_eq (reading_at a ⟨x,hx⟩).symm
  let t := smoothEquiv U (mk U (fun x => (√(reading a x))⁻¹)
    (((reading_smooth a).sqrt fun _ hx => (pos hx).ne').inv
      fun _ hx => (Real.sqrt_pos_of_pos (pos hx)).ne'))
  have val (x : Point U) : value x t = (√(value x a))⁻¹ := by
    unfold t
    rw [value_smooth, ← reading_at]
    rfl
  refine ⟨t, value_ext fun x => ?_⟩
  rw [map_mul, map_mul, map_one, val, ← mul_inv, Real.mul_self_sqrt (h x).le,
    inv_mul_cancel₀ (h x).ne']

def weight (g e : Matrix₂ U) (i : K) :=
  sign (Functions U) i * GR.PerfectPairing.gram g (e i) (e i)

theorem normalize {g e : Matrix₂ U}
    (orth : ∀ i j, i ≠ j → GR.PerfectPairing.gram g (e i) (e j) = 0)
    (h : ∀ (i : K) (x : Point U), 0 < value x (weight g e i)) : ∃ u, Frame g u := by
  choose t ht using fun i => scale_exists _ (h i)
  let u : Matrix₂ U := fun i k => t i * e i k
  have pair (i j : K) : GR.PerfectPairing.gram g (u i) (u j) =
      t i * t j * GR.PerfectPairing.gram g (e i) (e j) := by
    simp only [GR.PerfectPairing.gram, u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  refine ⟨u, fun i j => ?_⟩
  rw [pair]
  split
  · subst j
    calc
      _ = sign (Functions U) i * sign (Functions U) i *
          (t i * t i * GR.PerfectPairing.gram g (e i) (e i)) := by rw [sign_sq, one_mul]
      _ = sign (Functions U) i * (t i * t i * weight g e i) := by unfold weight; ring
      _ = _ := by rw [ht i, mul_one]
  · rename_i ne
    rw [orth i j ne, mul_zero]

theorem frame_near {g : Matrix₂ U} (symm : ∀ i j, g i j = g j i) (x : Point U)
    (h : GR.Synthetic.Signature fun ij => value x (g ij.1 ij.2)) :
    ∃ (V : Domain L) (sub : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
      ∃ u, Frame (Lorentz.map (cutScalar sub) g) u := by
  obtain ⟨v,hv⟩ := (signature (Lorentz.map (value x) g)).mp h
  have init : Lorentz.map (value x) (Lorentz.map (const U) v) = v :=
    funext fun i => funext fun j => value_const x (v i j)
  have frame : Frame (Lorentz.map (value x) g)
      (Lorentz.map (value x) (Lorentz.map (const U) v)) := init.symm ▸ hv
  obtain ⟨e,orth,he⟩ := orthogonal symm frame
  have pos (i : K) : 0 < value x (weight g e i) := by
    rw [weight, map_mul, map_sign, map_gram]
    change 0 < sign ℝ i * GR.PerfectPairing.gram (Lorentz.map (value x) g)
      (Lorentz.map (value x) e i) (Lorentz.map (value x) e i)
    rw [he, init, hv, ite_eq_left rfl, sign_sq]
    exact zero_lt_one
  obtain ⟨V, sub, hx, m⟩ := positive_near _ x pos
  let r : Functions U →+* Functions V := cutScalar sub
  refine ⟨V, sub, hx, normalize (e := Lorentz.map r e) ?_ ?_⟩
  · intro i j ne
    exact (map_gram r g (e i) (e j)).symm.trans
      ((congrArg r (orth i j ne)).trans (map_zero r))
  · intro i y
    have p : r (weight g e i) = weight (Lorentz.map r g) (Lorentz.map r e) i := by
      rw [weight, map_mul, map_sign, map_gram]
      rfl
    rw [← p]
    exact m y i

/-- An orthonormal frame of smooth functions exists near each point of U. -/
def NearFramed (g : Matrix₂ U) : Prop :=
  ∀ x : Point U, ∃ (V : Domain L) (sub : V.carrier ⊆ U.carrier),
    x.val ∈ V.carrier ∧ ∃ u, Frame (Lorentz.map (cutScalar sub) g) u

theorem near_framed_iff {g : Matrix₂ U} (symm : ∀ i j, g i j = g j i) :
    NearFramed g ↔ ∀ x : Point U, GR.Synthetic.Signature fun ij => value x (g ij.1 ij.2) := by
  refine ⟨fun h x => ?_, fun h x => frame_near symm x (h x)⟩
  obtain ⟨V,sub,hx,e,frame⟩ := h x
  let y : Point V := ⟨x.val,hx⟩
  have same : Lorentz.map (value y) (Lorentz.map (cutScalar sub) g) = Lorentz.map (value x) g :=
    funext fun i => funext fun j => value_cut sub y (g i j)
  apply (signature (Lorentz.map (value x) g)).mpr
  rw [← same]
  exact ⟨_, frame.map _⟩

#print axioms near_framed_iff
end
end ToposProof.Gravity.Families
