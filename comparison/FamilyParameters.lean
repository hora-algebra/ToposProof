import comparison.FamilySlices

/-! Jointly smooth families under a smooth change of parameters, and under a
change of spacetime coordinates that may itself depend on the parameters. Both
operations are ring maps between functions on products P × ℝ⁴. -/
namespace ToposProof.Gravity.Families
open GR.Smooth GR.Synthetic Four
open scoped ContDiff
noncomputable section

variable {J J' : Type} [Fintype J] [Fintype J'] {P : Domain J} {P' : Domain J'}

section maps
/-- Restriction of functions along a smooth map of open sets. -/
def along {L M : Type} [Fintype L] [Fintype M] {U : Domain L} {V : Domain M} (F : Map U V) :
    Functions V →+* Functions U :=
  ((smoothEquiv U).toRingHom.comp F.pullback).comp (smoothEquiv V).symm.toRingHom

theorem value_along {L M : Type} [Fintype L] [Fintype M] {U : Domain L} {V : Domain M}
    (F : Map U V) (f : Functions V) (x : Point U) :
    value x (along F f) = value (F.atPt x) f :=
  (value_smooth x _).trans (F.pull_apply _ x)

theorem smooth_left : ContDiff ℝ ∞ fun z : J ⊕ K → ℝ => fun j => z (.inl j) :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ (fun _ => ℝ) (Sum.inl j)

theorem smooth_right : ContDiff ℝ ∞ fun z : J ⊕ K → ℝ => fun k => z (.inr k) :=
  contDiff_pi.mpr fun k => contDiff_apply ℝ (fun _ => ℝ) (Sum.inr k)
end maps

section parameters
variable (F : Map P' P)

/-- The map F × id on P' × ℝ⁴. -/
def paramMap : Map (total P') (total P) where
  fn z := Sum.elim (F.fn fun j => z (.inl j)) fun k => z (.inr k)
  smooth := by
    refine contDiffOn_pi.mpr ?_
    rintro (j | k)
    · exact contDiffOn_pi.mp (F.smooth.comp smooth_left.contDiffOn fun _ h => h) j
    · exact (contDiff_apply ℝ (fun _ => ℝ) (Sum.inr k)).contDiffOn
  into _ h := F.into h

def pullParam : Functions (total P) →+* Functions (total P') := along (paramMap F)

@[simp] theorem value_pullParam (p : Point P') (v : Spacetime) (f : Functions (total P)) :
    value (at_ p v) (pullParam F f) = value (at_ (F.atPt p) v) f :=
  value_along (paramMap F) f (at_ p v)

theorem slice_pullParam (p : Point P') (f : Functions (total P)) :
    slice p (pullParam F f) = slice (F.atPt p) f :=
  read_injective <| funext fun v => by rw [read_slice, read_slice, value_pullParam]

theorem pullParam_D [DecidableEq J] [DecidableEq J'] (i : K) (f : Functions (total P)) :
    pullParam F (D i f) = D i (pullParam F f) :=
  slice_ext fun p => by rw [slice_pullParam, slice_d, slice_d, slice_pullParam]

variable {F} in
theorem JointlySmooth.reparam {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f) :
    JointlySmooth P' fun p v => f (F.atPt p) v := by
  have e := jointly_smooth (pullParam F h.function)
  simpa only [value_pullParam, JointlySmooth.value] using e
end parameters

/-- Coordinate changes of ℝ⁴ depending smoothly on a parameter. -/
structure ParamChange (P : Domain J) where
  map : Label → Point P → Spacetime → ℝ
  inv : Label → Point P → Spacetime → ℝ
  smooth : ∀ i, JointlySmooth P (map i)
  smooth_inv : ∀ i, JointlySmooth P (inv i)
  left : ∀ p v i, inv i p (fun a => map a p v) = v i
  right : ∀ p v i, map i p (fun a => inv a p v) = v i

namespace ParamChange
variable (φ : ParamChange P)

/-- The change of coordinates at one parameter. -/
def member (p : Point P) : Change where
  map i := φ.map i p
  inv i := φ.inv i p
  smooth i := (φ.smooth i).at_point p
  smooth_inv i := (φ.smooth_inv i).at_point p
  left := φ.left p
  right := φ.right p

def symm : ParamChange P where
  map := φ.inv
  inv := φ.map
  smooth := φ.smooth_inv
  smooth_inv := φ.smooth
  left := φ.right
  right := φ.left

theorem member_symm (p : Point P) : φ.symm.member p = (φ.member p).symm := rfl

omit φ in
theorem const_smooth {f : Spacetime → ℝ} (h : ContDiff ℝ ∞ f) :
    JointlySmooth P fun _ v => f v :=
  ⟨fun z => f z.2, (h.comp contDiff_snd).contDiffOn, fun _ _ => rfl⟩

omit φ in
variable (P) in
/-- A fixed change of coordinates, used at every parameter. -/
def const (ψ : Change) : ParamChange P where
  map i _ := ψ.map i
  inv i _ := ψ.inv i
  smooth i := const_smooth (ψ.smooth i)
  smooth_inv i := const_smooth (ψ.smooth_inv i)
  left _ := ψ.left
  right _ := ψ.right

omit φ in
@[simp] theorem const_member (ψ : Change) (p : Point P) : (const P ψ).member p = ψ := rfl

/-- The change on P × ℝ⁴ that fixes the parameter. -/
def totalMap : Map (total P) (total P) where
  fn z := Sum.elim (fun j => z (.inl j))
    fun a => extFn ((smoothEquiv (total P)).symm (φ.smooth a).function).val z
  smooth := by
    refine contDiffOn_pi.mpr ?_
    rintro (j | a)
    · exact (contDiff_apply ℝ (fun _ => ℝ) (Sum.inl j)).contDiffOn
    · exact GR.Smooth.smooth ((smoothEquiv (total P)).symm (φ.smooth a).function)
  into _ h := h

theorem total_at (p : Point P) (v : Spacetime) :
    φ.totalMap.atPt (at_ p v) = at_ p ((φ.member p).fn v) := by
  apply Subtype.ext
  funext b
  rcases b with j | a
  · rfl
  · refine (ext_val _ (at_ p v)).trans ?_
    exact (φ.smooth a).value p v

/-- Composition with the change of coordinates in the ring on P × ℝ⁴. -/
def pull : Functions (total P) →+* Functions (total P) := along φ.totalMap

@[simp] theorem value_pull (p : Point P) (v : Spacetime) (f : Functions (total P)) :
    value (at_ p v) (φ.pull f) = value (at_ p ((φ.member p).fn v)) f := by
  rw [pull, value_along, total_at]

theorem smooth_scalar {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f) :
    JointlySmooth P fun p => (φ.member p).onScalar (f p) := by
  have e := jointly_smooth (φ.pull h.function)
  simp only [value_pull, JointlySmooth.value] at e
  exact e

variable [DecidableEq J]

omit φ in
/-- Spacetime derivatives of jointly smooth families are jointly smooth. -/
theorem value_partial {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f) (i : Label)
    (p : Point P) (v : Spacetime) :
    value (at_ p v) (D i h.function) = partialD i (f p) v := by
  rw [value_D]
  exact congrArg (fun u => partialD i u v) (funext (h.value p))

theorem smooth_tensor {g : Label → Label → Point P → Spacetime → ℝ}
    (h : ∀ i j, JointlySmooth P (g i j)) (i j : Label) :
    JointlySmooth P fun p => (φ.member p).onTensor (fun i j => g i j p) i j := by
  have e := jointly_smooth (∑ a, ∑ b, D i (φ.smooth a).function * D j (φ.smooth b).function *
    φ.pull (h a b).function)
  simp only [map_sum, map_mul, value_partial, value_pull, JointlySmooth.value] at e
  exact e

theorem smooth_vector {u : Label → Point P → Spacetime → ℝ}
    (h : ∀ i, JointlySmooth P (u i)) (i : Label) :
    JointlySmooth P fun p => (φ.member p).onVector (fun i => u i p) i := by
  have e := jointly_smooth (∑ a, φ.pull (D a (φ.smooth_inv i).function) *
    φ.pull (h a).function)
  simp only [map_sum, map_mul, value_partial, value_pull, JointlySmooth.value] at e
  exact e
end ParamChange

theorem JointlySmooth.partialD [DecidableEq J] {f : Point P → Spacetime → ℝ}
    (h : JointlySmooth P f) (i : Label) : JointlySmooth P fun p => Families.partialD i (f p) := by
  have e := jointly_smooth (D i h.function)
  simp only [ParamChange.value_partial] at e
  exact e

#print axioms pullParam_D
#print axioms JointlySmooth.reparam
#print axioms ParamChange.smooth_scalar
#print axioms ParamChange.smooth_tensor
#print axioms ParamChange.smooth_vector
end
end ToposProof.Gravity.Families
