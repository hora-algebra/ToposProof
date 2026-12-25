import comparison.FamilyClassical
import GR.OpenLorentz

/-! Einstein solutions on ℝ⁴ are carried to solutions by smooth changes of
coordinates. The smooth functions on ℝ⁴ form a ring with commuting partial
derivatives, and evaluation compares its tensor calculus with the pointwise
one. The covariance of the field equation is then taken from that ring. -/
namespace ToposProof.Gravity.Families
open GR.Smooth
open scoped ContDiff
noncomputable section

/-- All of ℝ⁴ as a coordinate domain. -/
def whole : Domain Label := ⟨Set.univ, isOpen_univ⟩

def pt (v : Spacetime) : Point whole := ⟨v, trivial⟩

/-- A smooth function on the domain is an ordinary function on ℝ⁴. -/
def read : Fn whole →+* (Spacetime → ℝ) where
  toFun f v := f.val (pt v)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem read_ext (f : Fn whole) : extFn f.val = read f :=
  funext fun v => ext_val f.val (pt v)

theorem read_smooth (f : Fn whole) : ContDiff ℝ ∞ (read f) := by
  have h := f.property
  change ContDiffOn ℝ ∞ (extFn f.val) Set.univ at h
  rwa [read_ext, contDiffOn_univ] at h

def lift (f : Spacetime → ℝ) (h : ContDiff ℝ ∞ f) : Fn whole := mk whole f h.contDiffOn

@[simp] theorem read_lift (f : Spacetime → ℝ) (h : ContDiff ℝ ∞ f) : read (lift f h) = f := rfl

theorem read_injective : Function.Injective read :=
  fun _ _ h => ext fun x => congrFun h x.val

@[simp] theorem lift_read (f : Fn whole) : lift (read f) (read_smooth f) = f :=
  read_injective rfl

/-- Smooth functions on ℝ⁴ are the elements of the coordinate ring. -/
def functions : Fn whole ≃ {f : Spacetime → ℝ // ContDiff ℝ ∞ f} where
  toFun f := ⟨read f, read_smooth f⟩
  invFun f := lift f.val f.property
  left_inv f := lift_read f
  right_inv _ := rfl

theorem read_d (i : Label) (f : Fn whole) : read (d i f) = partialD i (read f) := by
  funext v
  rw [← read_ext f]
  rfl

theorem read_half : read (C whole (1/2)) = fun _ => 1/2 := rfl

section tensors
variable (g h : Label → Label → Fn whole)

theorem read_christoffel' (half : Fn whole) (a i j : Label) :
    read (GR.christoffel d g h half a i j) =
      GR.christoffel partialD (fun i j => read (g i j)) (fun i j => read (h i j))
        (read half) a i j := by
  simp only [GR.christoffel, map_sum, map_mul, map_sub, map_add, read_d]

theorem read_curvature (Γ : Label → Label → Label → Fn whole) (a b i j : Label) :
    read (GR.curvature d Γ a b i j) =
      GR.curvature partialD (fun a i j => read (Γ a i j)) a b i j := by
  simp only [GR.curvature, map_sum, map_mul, map_sub, map_add, read_d]

variable {g h}

/-- The inverse in the coordinate ring evaluates to the matrix inverse. -/
theorem read_inverse (m : GR.Metric g h) (i j : Label) :
    read (h i j) = inverse (fun i j => read (g i j)) i j := by
  funext v
  have e : (Matrix.of fun a b => read (g a b) v) * (Matrix.of fun a b => read (h a b) v) = 1 := by
    ext a b
    have k := congrFun (congrArg read (m.inv a b)) v
    rw [map_sum, Finset.sum_apply] at k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Eq.trans ?_ (k.trans ?_)
    · rfl
    · split_ifs <;> rfl
  unfold inverse
  rw [Matrix.inv_eq_right_inv e]
  rfl

theorem read_christoffel (m : GR.Metric g h) (a i j : Label) :
    read (GR.christoffel d g h (C whole (1/2)) a i j) =
      christoffel (fun i j => read (g i j)) a i j := by
  rw [read_christoffel', funext fun i => funext fun j => read_inverse m i j]
  rfl

theorem read_ricci (m : GR.Metric g h) (i j : Label) :
    read (GR.ricci (GR.curvature d (GR.christoffel d g h (C whole (1/2)))) i j) =
      ricci (fun i j => read (g i j)) i j := by
  unfold ricci GR.ricci
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [read_curvature]
  simp only [read_christoffel m]

theorem read_scalar (m : GR.Metric g h) :
    read (GR.trace h (GR.ricci (GR.curvature d (GR.christoffel d g h (C whole (1/2)))))) =
      scalar (fun i j => read (g i j)) := by
  simp only [scalar, GR.trace, map_sum, map_mul, read_ricci m, read_inverse m]

/-- A symmetric matrix of smooth functions with nowhere zero determinant has
a smooth symmetric inverse. -/
theorem metric_exists (symm : ∀ i j, g i j = g j i)
    (ne : ∀ v, (Matrix.of fun i j => read (g i j) v).det ≠ 0) :
    ∃ h, GR.Metric g h := by
  let G : Matrix Label Label (Fn whole) := Matrix.of g
  have value (v : Spacetime) : read G.det v = (Matrix.of fun i j => read (g i j) v).det :=
    (eval (pt v)).map_det G
  let c : Fn whole := lift (fun v => (read G.det v)⁻¹)
    ((read_smooth G.det).inv fun v => (value v).trans_ne (ne v))
  have unit : c * G.det = 1 := read_injective <| funext fun v =>
    inv_mul_cancel₀ ((value v).trans_ne (ne v))
  have t : G.transpose = G := Matrix.ext fun i j => symm j i
  have r : G * (c • G.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, unit, one_smul]
  refine ⟨fun i j => (c • G.adjugate) i j, symm, fun i j => ?_, fun i j => ?_⟩
  · have e : (c • G.adjugate).transpose = c • G.adjugate := by
      rw [Matrix.transpose_smul, Matrix.adjugate_transpose, t]
    exact congrFun (congrFun e j) i
  · have e := congrFun (congrFun r i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at e

theorem metric_of_lorentz (symm : ∀ i j, g i j = g j i)
    (sig : ∀ v, GR.Synthetic.Signature fun ij => read (g ij.1 ij.2) v) :
    ∃ h, GR.Metric g h :=
  metric_exists symm fun v =>
    (GR.Synthetic.Cubical.signature_det (Matrix.of fun i j => read (g i j) v) (sig v)).ne

/-- The pointwise Einstein equation is the field equation in the ring. -/
theorem field_iff (m : GR.Metric g h) (Λ κ : Fn whole) (S : Label → Label → Fn whole) :
    GR.Field g h (GR.ricci (GR.curvature d (GR.christoffel d g h (C whole (1/2))))) S
      (C whole (1/2)) Λ κ ↔
    ∀ i j v, ricci (fun i j => read (g i j)) i j v +
      (read Λ v - 1/2 * scalar (fun i j => read (g i j)) v) * read (g i j) v =
        read κ v * read (S i j) v := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← read_injective.eq_iff, funext_iff]
  refine forall_congr' fun v => ?_
  rw [GR.einstein, map_add, map_mul, map_sub, map_mul, map_mul, read_ricci m, read_scalar m]
  rfl

theorem solves_iff_field (Λ κ : Fn whole) (S g : Label → Label → Fn whole)
    (u : Label → Fn whole) :
    Solves (read Λ) (read κ) (fun i j => read (S i j)) (fun i j => read (g i j))
      (fun i => read (u i)) ↔
    (∀ i j, g i j = g j i) ∧
    (∀ v, GR.Synthetic.Signature fun ij => read (g ij.1 ij.2) v) ∧
    (∀ v, ∑ i, ∑ j, read (u i) v * read (u j) v * read (g i j) v < 0) ∧
    ∃ h, GR.Metric g h ∧
      GR.Field g h (GR.ricci (GR.curvature d (GR.christoffel d g h (C whole (1/2))))) S
        (C whole (1/2)) Λ κ := by
  constructor
  · rintro ⟨s, l, t, e⟩
    have s' (i j : Label) : g i j = g j i := read_injective (funext (s i j))
    obtain ⟨h, m⟩ := metric_of_lorentz s' l
    exact ⟨s', l, t, h, m, (field_iff m Λ κ S).mpr e⟩
  · rintro ⟨s, l, t, h, m, e⟩
    exact ⟨fun i j v => congrArg (read · v) (s i j), l, t, (field_iff m Λ κ S).mp e⟩
end tensors

namespace Change
variable (φ : Change)

def chartMap : Map whole whole where
  fn := φ.fn
  smooth := (contDiff_pi.mpr φ.smooth).contDiffOn
  into _ _ := trivial

theorem fn_left (v : Spacetime) : φ.symm.fn (φ.fn v) = v := funext (φ.left v)

theorem fn_right (v : Spacetime) : φ.fn (φ.symm.fn v) = v := funext (φ.right v)

theorem symm_symm : φ.symm.symm = φ := rfl

theorem map_left (x : Point whole) : φ.symm.chartMap.atPt (φ.chartMap.atPt x) = x :=
  Subtype.ext (φ.fn_left x.val)

theorem map_right (x : Point whole) : φ.chartMap.atPt (φ.symm.chartMap.atPt x) = x :=
  φ.symm.map_left x

/-- The change of coordinates as a differential map of coordinate rings. -/
def restriction : GR.Restriction (asPatch whole) (asPatch whole) where
  f := φ.chartMap.pullback
  J := φ.chartMap.jac
  K i a := φ.chartMap.pullback (φ.symm.chartMap.jac i a)
  chart := φ.chartMap.chart φ.symm.chartMap φ.map_left φ.map_right

theorem read_pull (f : Fn whole) : read (φ.chartMap.pullback f) = φ.onScalar (read f) :=
  funext fun v => φ.chartMap.pull_apply f (pt v)

theorem read_jac (a i : Label) : read (φ.chartMap.jac a i) = partialD i (φ.map a) := by
  rw [Map.jac, read_d, read_pull]
  rfl

theorem read_tensor (g : Label → Label → Fn whole) (i j : Label) :
    read (GR.pull φ.chartMap.pullback φ.chartMap.jac g i j) =
      φ.onTensor (fun i j => read (g i j)) i j := by
  funext v
  simp only [GR.pull, map_sum, map_mul, read_jac, read_pull, Finset.sum_apply, Pi.mul_apply]
  rfl

/-- The pulled back vector field in the coordinate ring. -/
def vec (u : Label → Fn whole) (i : Label) : Fn whole := φ.restriction.vec u i

theorem read_vector (u : Label → Fn whole) (i : Label) :
    read (φ.vec u i) = φ.onVector (fun i => read (u i)) i := by
  funext v
  have e : φ.vec u i = ∑ a, φ.chartMap.pullback (φ.symm.chartMap.jac i a) *
    φ.chartMap.pullback (u a) := rfl
  rw [e]
  simp only [map_sum, map_mul, read_jac, read_pull, Finset.sum_apply, Pi.mul_apply]
  rfl

/-- The two Jacobian matrices are inverse to each other. -/
theorem jacobian (v : Spacetime) (a b : Label) :
    ∑ k, partialD k (φ.map a) v * partialD b (φ.inv k) (φ.fn v) = if a = b then 1 else 0 := by
  have h := congrFun (congrArg read
    ((φ.chartMap.chart φ.symm.chartMap φ.map_left φ.map_right).jk a b)) v
  simp only [map_sum, map_mul, read_jac, read_pull, Finset.sum_apply,
    Pi.mul_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · split_ifs <;> rfl

section smoothness
variable {φ}

theorem smooth_scalar {f : Spacetime → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (φ.onScalar f) := by
  have e := read_smooth (φ.chartMap.pullback (lift f h))
  rwa [read_pull] at e

theorem smooth_tensor {g : Label → Label → Spacetime → ℝ} (h : ∀ i j, ContDiff ℝ ∞ (g i j))
    (i j : Label) : ContDiff ℝ ∞ (φ.onTensor g i j) := by
  have e := read_smooth
    (GR.pull φ.chartMap.pullback φ.chartMap.jac (fun i j => lift (g i j) (h i j)) i j)
  rwa [read_tensor] at e

theorem smooth_vector {u : Label → Spacetime → ℝ} (h : ∀ i, ContDiff ℝ ∞ (u i)) (i : Label) :
    ContDiff ℝ ∞ (φ.onVector u i) := by
  have e := read_smooth (φ.vec (fun i => lift (u i) (h i)) i)
  rwa [read_vector] at e
end smoothness

private theorem exchange (F : Label → Label → Label → Label → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
  have step (G : Label → Label → Label → ℝ) :
      ∑ a, ∑ b, ∑ c, G a b c = ∑ c, ∑ a, ∑ b, G a b c := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [step]
  exact Finset.sum_congr rfl fun c _ => step fun a b e => F a b c e

/-- Pulling back and then pulling back along the inverse changes nothing. -/
@[simp] theorem symm_scalar (f : Spacetime → ℝ) : φ.symm.onScalar (φ.onScalar f) = f :=
  funext fun v => congrArg f (φ.fn_right v)

@[simp] theorem symm_tensor (g : Label → Label → Spacetime → ℝ) :
    φ.symm.onTensor (φ.onTensor g) = g := by
  funext i j v
  have cancel (c i : Label) :
      ∑ a, partialD i (φ.inv a) v * partialD a (φ.map c) (φ.symm.fn v) =
        if c = i then 1 else 0 := by
    have h := φ.jacobian (φ.symm.fn v) c i
    rw [fn_right] at h
    simpa only [mul_comm] using h
  calc
    _ = ∑ c, ∑ e, (∑ a, partialD i (φ.inv a) v * partialD a (φ.map c) (φ.symm.fn v)) *
          (∑ b, partialD j (φ.inv b) v * partialD b (φ.map e) (φ.symm.fn v)) * g c e v := by
      simp only [onTensor, fn_right, Finset.sum_mul, Finset.mul_sum]
      rw [exchange]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      change partialD i (φ.inv a) v * partialD j (φ.inv b) v *
        (partialD a (φ.map c) (φ.symm.fn v) * partialD b (φ.map e) (φ.symm.fn v) * _) = _
      ring
    _ = _ := by simp [cancel]

@[simp] theorem symm_vector (u : Label → Spacetime → ℝ) :
    φ.symm.onVector (φ.onVector u) = u := by
  funext i v
  have h (b : Label) := φ.jacobian (φ.symm.fn v) i b
  simp only [fn_right] at h
  simp only [onVector, fn_right, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  refine (Finset.sum_congr rfl fun b _ => congrArg (· * u b v) (h b)).trans ?_
  simp

@[simp] theorem scalar_symm (f : Spacetime → ℝ) : φ.onScalar (φ.symm.onScalar f) = f :=
  φ.symm.symm_scalar f

@[simp] theorem tensor_symm (g : Label → Label → Spacetime → ℝ) :
    φ.onTensor (φ.symm.onTensor g) = g := φ.symm.symm_tensor g

@[simp] theorem vector_symm (u : Label → Spacetime → ℝ) :
    φ.onVector (φ.symm.onVector u) = u := φ.symm.symm_vector u

/-- The pulled back form on pulled back vectors is the original pairing. -/
theorem read_pair (g : Label → Label → Fn whole) (z w : Label → Fn whole) (v : Spacetime) :
    ∑ i, ∑ j, φ.onVector (fun i => read (z i)) i v * φ.onVector (fun i => read (w i)) j v *
      φ.onTensor (fun i j => read (g i j)) i j v =
    ∑ a, ∑ b, read (z a) (φ.fn v) * read (w b) (φ.fn v) * read (g a b) (φ.fn v) := by
  have p : ∑ i, ∑ j, φ.vec z i * φ.vec w j *
      GR.pull φ.chartMap.pullback φ.chartMap.jac g i j =
        φ.chartMap.pullback (∑ a, ∑ b, z a * w b * g a b) := φ.restriction.pair z g w
  have h := congrFun (congrArg read p) v
  rw [read_pull] at h
  change _ = read (∑ a, ∑ b, z a * w b * g a b) (φ.fn v) at h
  simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, read_vector] at h
  simp only [← read_tensor]
  exact h

theorem signature {g : Label → Label → Fn whole} (v : Spacetime)
    (h : GR.Synthetic.Signature fun ij => read (g ij.1 ij.2) (φ.fn v)) :
    GR.Synthetic.Signature fun ij => φ.onTensor (fun i j => read (g i j)) ij.1 ij.2 v := by
  obtain ⟨E, e⟩ := h
  let K : Matrix Label Label ℝ := Matrix.of fun i a => partialD a (φ.inv i) (φ.fn v)
  refine GR.Synthetic.Patch.signature_of_map _ (K.mulVecLin.comp E.toLinearMap) fun x y => ?_
  exact (φ.read_pair g (fun i => C whole (E x i)) (fun i => C whole (E y i)) v).trans (e x y)
end Change

/-- A change of coordinates carries Einstein solutions to Einstein solutions,
with the prescribed data transported in the same way. -/
theorem Solves.change (φ : Change) {Λ κ : Spacetime → ℝ}
    {S g : Label → Label → Spacetime → ℝ} {u : Label → Spacetime → ℝ}
    (hΛ : ContDiff ℝ ∞ Λ) (hκ : ContDiff ℝ ∞ κ) (hS : ∀ i j, ContDiff ℝ ∞ (S i j))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (h : Solves Λ κ S g u) :
    Solves (φ.onScalar Λ) (φ.onScalar κ) (φ.onTensor S) (φ.onTensor g) (φ.onVector u) := by
  let L := lift Λ hΛ
  let k := lift κ hκ
  let s (i j : Label) := lift (S i j) (hS i j)
  let G (i j : Label) := lift (g i j) (hg i j)
  let z (i : Label) := lift (u i) (hu i)
  obtain ⟨_, l, t, H, m, e⟩ := (solves_iff_field L k s G z).mp h
  have m' := GR.metric_chart φ.restriction.chart m
  have e' := (φ.chartMap.field_iff φ.symm.chartMap φ.map_left φ.map_right m s L k).mp e
  have r := (solves_iff_field (φ.chartMap.pullback L) (φ.chartMap.pullback k)
    (GR.pull φ.chartMap.pullback φ.chartMap.jac s) (GR.pull φ.chartMap.pullback φ.chartMap.jac G)
    (φ.vec z)).mpr ⟨m'.symm, fun v => ?_, fun v => ?_, _, m', e'⟩
  · simp only [Change.read_pull, Change.read_tensor, Change.read_vector] at r
    exact r
  · simp only [Change.read_tensor]
    exact φ.signature v (l _)
  · simp only [Change.read_tensor, Change.read_vector]
    exact (φ.read_pair G z z v).trans_lt (t _)

theorem solves_change_iff (φ : Change) {Λ κ : Spacetime → ℝ}
    {S g : Label → Label → Spacetime → ℝ} {u : Label → Spacetime → ℝ}
    (hΛ : ContDiff ℝ ∞ Λ) (hκ : ContDiff ℝ ∞ κ) (hS : ∀ i j, ContDiff ℝ ∞ (S i j))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    Solves (φ.onScalar Λ) (φ.onScalar κ) (φ.onTensor S) (φ.onTensor g) (φ.onVector u) ↔
      Solves Λ κ S g u := by
  refine ⟨fun h => ?_, Solves.change φ hΛ hκ hS hg hu⟩
  have e := Solves.change φ.symm (Change.smooth_scalar hΛ) (Change.smooth_scalar hκ)
    (Change.smooth_tensor hS) (Change.smooth_tensor hg) (Change.smooth_vector hu) h
  simpa only [Change.symm_scalar, Change.symm_tensor, Change.symm_vector] using e

#print axioms read_inverse
#print axioms read_ricci
#print axioms metric_of_lorentz
#print axioms solves_iff_field
#print axioms Change.symm_tensor
#print axioms Solves.change
#print axioms solves_change_iff
end
end ToposProof.Gravity.Families
