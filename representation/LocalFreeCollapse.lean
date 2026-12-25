import representation.MatrixCodes
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The finiteness formula restricted to locally finite free spaces. Such a
space has invertible restrictions. A slice has a terminal object, so over a
stage it is constant, and a primitive one is zero or the constant line.
Hence two codes always suffice and the restricted formula is valid over
every small category. It carries no information about finite type. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {i j : C.Obj}

/-- Every restriction is invertible. -/
def Linear.Rigid (A : Linear K C) : Prop :=
  ∀ {i j} (u : C.Hom i j), Function.Bijective (A.space.res u)

theorem Linear.rigid_constant (V : Type) [AddCommGroup V] [Module K V] :
    (Linear.constant C K V).Rigid := fun _ => Function.bijective_id

theorem Linear.Rigid.of_iso {A B : Linear K C} (h : A.Rigid) (d : A ≅ B) : B.Rigid := by
  have left : ∀ i x, d.inv.app i (d.hom.app i x) = x := fun i x =>
    congrArg (fun f : A ⟶ A => f.app i x) d.hom_inv_id
  have right : ∀ i x, d.hom.app i (d.inv.app i x) = x := fun i x =>
    congrArg (fun f : B ⟶ B => f.app i x) d.inv_hom_id
  intro i j u
  have e : B.space.res u = d.hom.app i ∘ A.space.res u ∘ d.inv.app j := funext fun x =>
    (congrArg (B.space.res u) (right j x)).symm.trans (d.hom.natural u _).symm
  rw [e]
  exact (Function.bijective_iff_has_inverse.mpr ⟨_, left i, right i⟩).comp
    ((h u).comp (Function.bijective_iff_has_inverse.mpr ⟨_, right j, left j⟩))

/-- Over a slice a rigid space is constant with value its fibre at the terminal object. -/
def Linear.Rigid.constantIso {A : Linear K (slice C i)} (h : A.Rigid) {V : Type}
    [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] A.space.obj ⟨i, C.id i⟩) :
    Linear.constant (slice C i) K V ≅ A :=
  let top (x : (slice C i).Obj) : (slice C i).Hom x ⟨i, C.id i⟩ := ⟨x.2, C.comp_id _⟩
  let f (x) : V ≃ₗ[K] A.space.obj x := e.trans (.ofBijective (A.res (top x)) (h (top x)))
  have natural : ∀ {x y} (v : (slice C i).Hom x y) (z : V), f x z = A.space.res v (f y z) := by
    intro x y v z
    have t : (slice C i).comp v (top y) = top x := Subtype.ext v.2
    change A.space.res (top x) (e z) = _
    rw [← t]
    exact A.space.compose v (top y) (e z)
  { hom := ⟨fun x => (f x).toLinearMap, natural⟩
    inv := ⟨fun x => (f x).symm.toLinearMap, fun {x y} v z => by
      apply (f x).injective
      refine ((f x).apply_symm_apply _).trans ?_
      refine (congrArg (A.space.res v) ((f y).apply_symm_apply z)).symm.trans ?_
      exact (natural v _).symm⟩
    hom_inv_id := Linear.Hom.ext fun x z => (f x).symm_apply_apply z
    inv_hom_id := Linear.Hom.ext fun x z => (f x).apply_symm_apply z }

/-- Over a stage a primitive rigid space is zero or the constant line. -/
theorem rigid_primitive {A : Linear K (slice C i)} (h : A.Rigid) (p : Primitive A) :
    Nonempty (A ≅ Linear.constant _ K PUnit) ∨ Nonempty (A ≅ Linear.constant _ K K) := by
  let V := A.space.obj ⟨i, C.id i⟩
  by_cases zero : ∀ x : V, x = 0
  · have : Subsingleton V := ⟨fun x y => (zero x).trans (zero y).symm⟩
    exact .inl ⟨(h.constantIso (LinearEquiv.ofSubsingleton PUnit V)).symm⟩
  · right
    obtain ⟨v, hv⟩ := not_forall.mp zero
    obtain ⟨t, ht⟩ := Module.Projective.exists_dual_eq_one K hv
    let line := h.constantIso (LinearEquiv.refl K V)
    -- The projection onto the line of `v`, carried to the whole space.
    let e : Linear.constant (slice C i) K V ⟶ Linear.constant (slice C i) K V :=
      ⟨fun _ => t.smulRight v, fun _ _ => rfl⟩
    have idem : e ≫ e = e := Linear.Hom.ext fun _ x => by
      change t (t x • v) • v = t x • v
      rw [map_smul, ht, smul_eq_mul, mul_one]
    have triv : (Linear.constant (slice C i) K V).TrivialIdempotents :=
      (p i (C.id i)).of_iso (pullPostId A ≪≫ line.symm)
    have all : ∀ x : V, t x • v = x := (triv e idem).elim
      (fun z => absurd ((one_smul K v).symm.trans
        ((congrArg (· • v) ht).symm.trans (z ⟨i, C.id i⟩ v))) hv)
      (fun o x => o ⟨i, C.id i⟩ x)
    refine ⟨(h.constantIso
      (LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton K V v) t ?_ ?_)).symm⟩
    · exact LinearMap.ext all
    · ext
      change t ((1 : K) • v) = 1
      rw [one_smul, ht]

/-- The codes whose restrictions are invertible. They name the locally finite free spaces. -/
def rigidCodes (K : Type) [Field K] (C : Small.{0}) : CodeFamily K C where
  codes := {
    obj := fun i => {c : MatrixCode K C i // c.decode.Rigid}
    res := fun u c => ⟨c.1.restrict u, fun v => c.2 ((post u).hom v)⟩
    identity := fun i c => Subtype.ext ((matrixCodes K C).codes.identity i c.1)
    compose := fun u v c => Subtype.ext ((matrixCodes K C).codes.compose u v c.1) }
  decode c := c.1.decode
  natural u c := (matrixCodes K C).natural u c.1

/-- Every rigid space of finite dimension has a code in the smaller family. -/
theorem rigidCodes_complete {A : Linear K (slice C i)}
    (fin : ∀ x, Module.Finite K (A.space.obj x)) (h : A.Rigid) :
    ∃ c : (rigidCodes K C).codes.obj i, Nonempty ((rigidCodes K C).decode c ≅ A) :=
  let ⟨c, ⟨d⟩⟩ := matrixCodes_complete A fin
  ⟨⟨c, h.of_iso d.symm⟩, ⟨d⟩⟩

/-- For every small category two classes of primitive locally free codes suffice. -/
theorem rigidCodes_atMost (K : Type) [Field K] (C : Small.{0}) : (rigidCodes K C).AtMost 2 := by
  rw [CodeFamily.atMost_iff]
  intro i
  obtain ⟨a, ⟨d⟩⟩ := rigidCodes_complete (K := K) (i := i)
    (fun _ => inferInstanceAs (Module.Finite K PUnit)) (Linear.rigid_constant PUnit)
  obtain ⟨b, ⟨e⟩⟩ := rigidCodes_complete (K := K) (i := i)
    (fun _ => inferInstanceAs (Module.Finite K K)) (Linear.rigid_constant K)
  refine ⟨![a, b], fun j u c p => (rigid_primitive c.2 p).elim ?_ ?_⟩
  · exact fun ⟨f⟩ => ⟨0, ⟨f ≪≫ ((Linear.pullFunctor (post u)).mapIso d).symm⟩⟩
  · exact fun ⟨f⟩ => ⟨1, ⟨f ≪≫ ((Linear.pullFunctor (post u)).mapIso e).symm⟩⟩

theorem primitive_zero : Primitive (Linear.constant (slice C i) K PUnit) :=
  fun _ _ _ _ => .inl fun _ _ => rfl

theorem primitive_line : Primitive (Linear.constant (slice C i) K K) := by
  intro j u e he
  change Linear.constant (slice C j) K K ⟶ Linear.constant (slice C j) K K at e
  let f (x : (slice C j).Obj) : K →ₗ[K] K := e.app x
  let t : K := f ⟨j, C.id j⟩ 1
  have at_one : ∀ x, f x 1 = t := fun x =>
    e.natural (i := x) (j := ⟨j, C.id j⟩) ⟨x.2, C.comp_id _⟩ (1 : K)
  have value : ∀ x (z : K), f x z = z * t := fun x z =>
    (congrArg (f x) (mul_one z).symm).trans
      (((f x).map_smul z 1).trans (congrArg (z * ·) (at_one x)))
  have idem : t * t = t := (value _ t).symm.trans
    (congrArg (fun f : Linear.constant (slice C j) K K ⟶ Linear.constant (slice C j) K K =>
      f.app ⟨j, C.id j⟩ (1 : K)) he)
  by_cases z : t = 0
  · exact .inl fun x (y : K) => (value x y).trans
      ((congrArg (y * ·) z).trans (mul_zero y))
  · exact .inr fun x (y : K) => (value x y).trans
      ((congrArg (y * ·) (mul_left_cancel₀ z (idem.trans (mul_one t).symm))).trans (mul_one y))

/-- The bound is exact as soon as there is a stage. -/
theorem rigidCodes_not_one (i : C.Obj) : ¬ (rigidCodes K C).AtMost 1 := by
  rw [CodeFamily.atMost_iff]
  intro h
  obtain ⟨a, ⟨d⟩⟩ := rigidCodes_complete (K := K) (i := i)
    (fun _ => inferInstanceAs (Module.Finite K PUnit)) (Linear.rigid_constant PUnit)
  obtain ⟨b, ⟨e⟩⟩ := rigidCodes_complete (K := K) (i := i)
    (fun _ => inferInstanceAs (Module.Finite K K)) (Linear.rigid_constant K)
  obtain ⟨c, h⟩ := h i
  obtain ⟨k, ⟨f⟩⟩ := h i (C.id i) a (primitive_zero.of_iso d.symm)
  obtain ⟨l, ⟨g⟩⟩ := h i (C.id i) b (primitive_line.of_iso e.symm)
  obtain rfl : k = l := Subsingleton.elim k l
  let s : Linear.constant (slice C i) K K ≅ Linear.constant (slice C i) K PUnit :=
    e.symm ≪≫ g ≪≫ f.symm ≪≫ d
  have one := congrArg (fun t : Linear.constant (slice C i) K K ⟶ Linear.constant _ K K =>
    t.app ⟨i, C.id i⟩ (1 : K)) s.hom_inv_id
  exact zero_ne_one (α := K) ((map_zero (s.inv.app ⟨i, C.id i⟩)).symm.trans one)

#print axioms rigid_primitive
#print axioms rigidCodes_not_one
#print axioms rigidCodes_complete
#print axioms rigidCodes_atMost
end
end ToposProof.Representations
