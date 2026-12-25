import comparison.FamilyTotal
import comparison.FamilyCovariance

/-! Smooth functions on P × ℝ⁴ are the jointly smooth families of functions on
ℝ⁴. Restriction to the slice at a parameter is a ring map that commutes with
the spacetime derivatives, and the slices are jointly injective. The field
equation on P × ℝ⁴ is therefore the family of the equations on the slices. -/
namespace ToposProof.Gravity.Families
open GR.Smooth GR.Synthetic Four
open scoped ContDiff
noncomputable section

section algebra
variable {A B : Type*} [CommRing A] [CommRing B] {δ : Label → A → A} {ε : Label → B → B}
  (r : A →+* B) (hr : ∀ i a, r (δ i a) = ε i (r a)) (g h : Label → Label → A)
include hr

/-- A ring map commuting with the derivations commutes with the curvature. -/
theorem map_ricci (c : A) (i j : Label) :
    r (GR.ricci (GR.curvature δ (GR.christoffel δ g h c)) i j) =
      GR.ricci (GR.curvature ε (GR.christoffel ε (fun i j => r (g i j)) (fun i j => r (h i j))
        (r c))) i j := by
  simp only [GR.ricci, GR.curvature, GR.christoffel, map_sum, map_add, map_sub, map_mul, hr]

theorem map_einstein (c l : A) (i j : Label) :
    r (GR.einstein g h (GR.ricci (GR.curvature δ (GR.christoffel δ g h c))) c l i j) =
      GR.einstein (fun i j => r (g i j)) (fun i j => r (h i j))
        (GR.ricci (GR.curvature ε (GR.christoffel ε (fun i j => r (g i j))
          (fun i j => r (h i j)) (r c)))) (r c) (r l) i j := by
  simp only [GR.einstein, GR.trace, map_add, map_mul, map_sub, map_sum, map_ricci r hr]
end algebra

theorem map_metric {A B : Type*} [CommRing A] [CommRing B] (r : A →+* B)
    {g h : Label → Label → A} (m : GR.Metric g h) :
    GR.Metric (fun i j => r (g i j)) (fun i j => r (h i j)) where
  symm i j := congrArg r (m.symm i j)
  invSymm i j := congrArg r (m.invSymm i j)
  inv i j := by
    simp only [← map_mul, ← map_sum, m.inv, apply_ite r, map_one, map_zero]

/-- A symmetric matrix whose determinant is a unit has a symmetric inverse. -/
theorem metric_of_unit {A : Type*} [CommRing A] {g : Label → Label → A}
    (symm : ∀ i j, g i j = g j i) {c e : A} (unit : c * e = 1)
    (det : (Matrix.of g).det = e) : ∃ h, GR.Metric g h := by
  subst det
  let G : Matrix Label Label A := Matrix.of g
  have t : G.transpose = G := Matrix.ext fun i j => symm j i
  have r : G * (c • G.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, unit, one_smul]
  refine ⟨fun i j => (c • G.adjugate) i j, symm, fun i j => ?_, fun i j => ?_⟩
  · have e : (c • G.adjugate).transpose = c • G.adjugate := by
      rw [Matrix.transpose_smul, Matrix.adjugate_transpose, t]
    exact congrFun (congrFun e j) i
  · have e := congrFun (congrFun r i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at e

/-- A smooth function without zeros is a unit. -/
theorem unit_of_ne {L : Type} [Fintype L] {U : Domain L} (f : Functions U)
    (ne : ∀ x : Point U, value x f ≠ 0) : ∃ c, c * f = 1 := by
  let F := (smoothEquiv U).symm f
  let c : Fn U := mk U (fun x => (extFn F.val x)⁻¹) ((smooth F).inv fun x hx => by
    rw [ext_val F.val ⟨x, hx⟩]
    exact ne ⟨x, hx⟩)
  refine ⟨smoothEquiv U c, value_ext fun x => ?_⟩
  rw [map_mul, map_one, value_smooth]
  have e : eval x c = (value x f)⁻¹ := congrArg Inv.inv (ext_val F.val x)
  rw [e]
  exact inv_mul_cancel₀ (ne x)

section product
variable {J : Type} [Fintype J] {P : Domain J}

def first (x : Point (total P)) : Point P := ⟨fun j => x.val (.inl j), x.property⟩
def second (x : Point (total P)) : Spacetime := fun k => x.val (.inr k)

theorem at_split (x : Point (total P)) : at_ (first x) (second x) = x :=
  Subtype.ext (Sum.elim_comp_inl_inr x.val)

/-- Two functions on P × ℝ⁴ agree if they agree at every pair of points. -/
theorem total_ext {f g : Functions (total P)}
    (h : ∀ p v, value (at_ p v) f = value (at_ p v) g) : f = g :=
  value_ext fun x => by rw [← at_split x]; exact h _ _

theorem forall_total {Q : Point (total P) → Prop} :
    (∀ x, Q x) ↔ ∀ p v, Q (at_ p v) :=
  ⟨fun h _ _ => h _, fun h x => at_split x ▸ h _ _⟩

variable (P) in
/-- Smooth functions on P × ℝ⁴ are the jointly smooth families. -/
def family : Functions (total P) ≃ {f : Point P → Spacetime → ℝ // JointlySmooth P f} where
  toFun f := ⟨fun p v => value (at_ p v) f, by
    let F := (smoothEquiv (total P)).symm f
    refine ⟨fun z => extFn F.val (Sum.elim z.1 z.2), ?_, fun p v => ext_val F.val (at_ p v)⟩
    refine (smooth F).comp (ContDiff.contDiffOn ?_) fun z hz => hz.1
    refine contDiff_pi.mpr ?_
    rintro (j | k)
    · exact (contDiff_apply ℝ (fun _ => ℝ) j).comp contDiff_fst
    · exact (contDiff_apply ℝ (fun _ => ℝ) k).comp contDiff_snd⟩
  invFun f := smoothEquiv (total P) ⟨fun x => f.val (first x) (second x), by
    obtain ⟨F, hF, e⟩ := f.property
    have s : ContDiff ℝ ∞ fun x : J ⊕ K → ℝ =>
        ((fun j => x (.inl j), fun k => x (.inr k)) : (J → ℝ) × Spacetime) :=
      (contDiff_pi.mpr fun j => contDiff_apply ℝ (fun _ => ℝ) (Sum.inl j)).prodMk
        (contDiff_pi.mpr fun k => contDiff_apply ℝ (fun _ => ℝ) (Sum.inr k))
    refine (hF.comp s.contDiffOn fun x hx => ⟨hx, trivial⟩).congr fun x hx => ?_
    exact (ext_val _ (⟨x, hx⟩ : Point (total P))).trans (e _ _).symm⟩
  left_inv f := total_ext fun p v => value_smooth (at_ p v) _
  right_inv f := Subtype.ext (funext fun p => funext fun v => value_smooth (at_ p v) _)

@[simp] theorem family_val (f : Functions (total P)) (p : Point P) (v : Spacetime) :
    (family P f).val p v = value (at_ p v) f := rfl

/-- The smooth function on P × ℝ⁴ given by a jointly smooth family. -/
def JointlySmooth.function {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f) :
    Functions (total P) := (family P).symm ⟨f, h⟩

@[simp] theorem JointlySmooth.value {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f)
    (p : Point P) (v : Spacetime) : Families.value (at_ p v) h.function = f p v :=
  congrFun (congrFun (congrArg Subtype.val ((family P).apply_symm_apply ⟨f, h⟩)) p) v

theorem jointly_smooth (f : Functions (total P)) :
    JointlySmooth P fun p v => value (at_ p v) f := (family P f).property

/-- The inclusion of ℝ⁴ as the slice at p. -/
def sliceMap (p : Point P) : Map whole (total P) where
  fn v := Sum.elim p.val v
  smooth := by
    refine (contDiff_pi.mpr ?_).contDiffOn
    rintro (j | k)
    · exact contDiff_const
    · exact contDiff_apply ℝ (fun _ => ℝ) k
  into _ _ := p.property

def slice (p : Point P) : Functions (total P) →+* Fn whole :=
  (sliceMap p).pullback.comp (smoothEquiv (total P)).symm.toRingHom

theorem read_slice (p : Point P) (f : Functions (total P)) (v : Spacetime) :
    read (slice p f) v = value (at_ p v) f :=
  (sliceMap p).pull_apply ((smoothEquiv (total P)).symm f) (pt v)

theorem slice_eq (p : Point P) (f : Functions (total P)) :
    read (slice p f) = fun v => value (at_ p v) f := funext (read_slice p f)

/-- A function on P × ℝ⁴ is determined by its slices. -/
theorem slice_ext {f g : Functions (total P)} (h : ∀ p, slice p f = slice p g) : f = g :=
  total_ext fun p v => by rw [← read_slice, ← read_slice, h]

/-- Every slice of a jointly smooth family is smooth. -/
theorem JointlySmooth.at_point {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f)
    (p : Point P) : ContDiff ℝ ∞ (f p) := by
  have e := read_smooth (slice p h.function)
  rwa [slice_eq, show (fun v => Families.value (at_ p v) h.function) = f p from
    funext (h.value p)] at e

variable [DecidableEq J]

theorem slice_push (p : Point P) (v : Spacetime) (i : K) :
    (sliceMap p).push (pt v) (dir i) = dir (Sum.inr i) := by
  have h : HasFDerivAt (sliceMap p).fn (ContinuousLinearMap.pi fun a : J ⊕ K =>
      Sum.casesOn (motive := fun _ => Spacetime →L[ℝ] ℝ) a (fun _ => 0)
        (fun k => ContinuousLinearMap.proj k)) v := by
    refine hasFDerivAt_pi.mpr ?_
    rintro (j | k)
    · exact hasFDerivAt_const (p.val j) v
    · exact hasFDerivAt_apply k v
  change fderiv ℝ (sliceMap p).fn v (dir i) = _
  rw [h.fderiv]
  funext a
  rcases a with j | k
  · simp [dir]
  · simp [dir, Pi.single_apply]

/-- Restriction to a slice commutes with the spacetime derivatives. -/
theorem slice_d (p : Point P) (i : K) (f : Functions (total P)) :
    slice p (D i f) = d i (slice p f) := by
  obtain ⟨F, rfl⟩ := (smoothEquiv (total P)).surjective f
  have e (G : Fn (total P)) : slice p (smoothEquiv (total P) G) = (sliceMap p).pullback G :=
    congrArg (sliceMap p).pullback ((smoothEquiv (total P)).symm_apply_apply G)
  rw [D, diff_eq, e, e]
  refine ext fun v => ?_
  rw [Map.pull_apply, d_apply, d_apply, Map.derivative]
  exact congrArg (fderiv ℝ (extFn F.val) _) (slice_push p v.val i).symm

theorem value_D (p : Point P) (v : Spacetime) (i : K) (f : Functions (total P)) :
    value (at_ p v) (D i f) = partialD i (fun v => value (at_ p v) f) v := by
  rw [← read_slice, slice_d, read_d, slice_eq]

omit [DecidableEq J] in
theorem slice_half (p : Point P) : slice p (half P) = C whole (1/2) :=
  read_injective (funext fun v => read_slice p (half P) v)

/-- A field equation in the total ring holds exactly when it holds on slices. -/
theorem field_slices (g h s : Matrix₂ (total P)) (c Λ κ : Functions (total P)) :
    GR.Field g h (GR.ricci (GR.curvature D (GR.christoffel D g h c))) s c Λ κ ↔
    ∀ p : Point P, GR.Field (fun i j => slice p (g i j)) (fun i j => slice p (h i j))
      (GR.ricci (GR.curvature d (GR.christoffel d (fun i j => slice p (g i j))
        (fun i j => slice p (h i j)) (slice p c))))
      (fun i j => slice p (s i j)) (slice p c) (slice p Λ) (slice p κ) := by
  constructor
  · intro f p i j
    have k := congrArg (slice p) (f i j)
    rw [map_einstein (slice p) (slice_d p), map_mul] at k
    exact k
  · intro f i j
    refine slice_ext fun p => ?_
    rw [map_einstein (slice p) (slice_d p), map_mul]
    exact f p i j

/-- The field equation on P × ℝ⁴ holds exactly when it holds on every slice. -/
theorem fieldLaw_iff (g h s : Matrix₂ (total P)) (Λ κ : Functions (total P)) :
    FieldLaw g h Λ κ s ↔ ∀ p : Point P,
      GR.Field (fun i j => slice p (g i j)) (fun i j => slice p (h i j))
        (GR.ricci (GR.curvature d (GR.christoffel d (fun i j => slice p (g i j))
          (fun i j => slice p (h i j)) (C whole (1/2)))))
        (fun i j => slice p (s i j)) (C whole (1/2)) (slice p Λ) (slice p κ) := by
  have e := field_slices g h s (half P) Λ κ
  simp only [slice_half] at e
  exact e

omit [DecidableEq J] in
/-- The determinant has no zeros, so the inverse metric is jointly smooth. -/
theorem total_metric {g : Matrix₂ (total P)} (symm : ∀ i j, g i j = g j i)
    (sig : ∀ x : Point (total P), Signature fun ij => value x (g ij.1 ij.2)) :
    ∃ h : Matrix₂ (total P), GR.Metric g h := by
  have ne (x : Point (total P)) : value x (Matrix.of g).det ≠ 0 := by
    have e : value x (Matrix.of g).det = (Matrix.of fun i j => value x (g i j)).det :=
      (value x).map_det (Matrix.of g)
    have t : Signature fun ij => (Matrix.of fun i j => value x (g i j)) ij.1 ij.2 := sig x
    have n := Cubical.signature_det _ t
    rw [e]
    exact n.ne
  obtain ⟨c, hc⟩ := unit_of_ne (Matrix.of g).det ne
  exact metric_of_unit symm hc rfl

/-- A family of Einstein solutions is one solution of the equation in the
ring of functions on P × ℝ⁴, with a jointly smooth inverse metric. -/
theorem solves_iff_total (Λ κ : Functions (total P)) (S g : Matrix₂ (total P))
    (u : K → Functions (total P)) :
    (∀ p, Solves (fun v => value (at_ p v) Λ) (fun v => value (at_ p v) κ)
      (fun i j v => value (at_ p v) (S i j)) (fun i j v => value (at_ p v) (g i j))
      (fun i v => value (at_ p v) (u i))) ↔
    (∀ i j, g i j = g j i) ∧
    (∀ x : Point (total P), Signature fun ij => value x (g ij.1 ij.2)) ∧
    (∀ x : Point (total P), value x (∑ i, ∑ j, u i * u j * g i j) < 0) ∧
    ∃ h : Matrix₂ (total P), GR.Metric g h ∧ FieldLaw g h Λ κ S := by
  have pair (p : Point P) (v : Spacetime) : value (at_ p v) (∑ i, ∑ j, u i * u j * g i j) =
      ∑ i, ∑ j, value (at_ p v) (u i) * value (at_ p v) (u j) * value (at_ p v) (g i j) := by
    simp only [map_sum, map_mul]
  constructor
  · intro s
    have symm (i j : K) : g i j = g j i := total_ext fun p v => (s p).symm i j v
    have sig : ∀ x : Point (total P), Signature fun ij => value x (g ij.1 ij.2) :=
      forall_total.mpr fun p v => (s p).lorentz v
    obtain ⟨h, m⟩ := total_metric symm sig
    refine ⟨symm, sig, forall_total.mpr fun p v => ?_, h, m, ?_⟩
    · rw [pair]
      exact (s p).timelike v
    · refine (fieldLaw_iff g h S Λ κ).mpr fun p => ?_
      refine (field_iff (map_metric (slice p) m) _ _ _).mpr ?_
      simp only [slice_eq]
      exact (s p).einstein
  · rintro ⟨symm, sig, t, h, m, e⟩ p
    refine ⟨fun i j v => by rw [symm], fun v => sig _, fun v => ?_, ?_⟩
    · rw [← pair]
      exact t _
    · have k := (field_iff (map_metric (slice p) m) _ _ _).mp ((fieldLaw_iff g h S Λ κ).mp e p)
      simp only [slice_eq] at k
      exact k
end product

#print axioms family
#print axioms slice_d
#print axioms fieldLaw_iff
#print axioms solves_iff_total
end
end ToposProof.Gravity.Families
