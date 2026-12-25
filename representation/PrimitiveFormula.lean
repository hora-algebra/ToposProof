import representation.FreeFormula
import representation.CodeFamily
import representation.Standard

/-! The meaning of the formulas `nonzero`, `primitive` and `indecomposable`
in a presheaf topos. An element of the exponential `V^V` over `i` that is
linear is an endomorphism of the space on the slice over `i`. So `primitive`
says that on every slice the only idempotent endomorphisms are zero and the
identity, or that no slice carries a decomposition into two nonzero summands.

An idempotent `e` splits by the certificate behind `Linear.Hom.splitting`.
The two summands are given by the equations `e x = 0` and `e x = x`, and the
two components of `x` are `x - e x` and `e x`. Neither a choice of a basis or
of a complement nor excluded middle enters that derivation. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model
open FiniteSyntax (finiteFree primitive nonzero indecomposable linear idempotent isZero isIdentity
  plusV smulV zeroV app₂)
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {i j : C.Obj}

namespace Linear
variable (A : Linear K C)

/-! ## Coherent families as endomorphisms -/

/-- Additivity and homogeneity of an element of the exponential, at all arrows into the stage. -/
def FamilyLinear (f : (expo A.space A.space).obj i) : Prop :=
  (∀ j (u : C.Hom j i) (x y : A.space.obj j), f.run u (x + y) = f.run u x + f.run u y) ∧
    ∀ j (u : C.Hom j i) (a : K) (x : A.space.obj j), f.run u (a • x) = a • f.run u x

/-- Linear elements of `V^V` over `i` are the endomorphisms on the slice over `i`. -/
def familyEnd (i : C.Obj) :
    { f : (expo A.space A.space).obj i // A.FamilyLinear f } ≃ (A.over i ⟶ A.over i) where
  toFun f := {
    app := fun x => ⟨⟨f.1.run x.2, f.2.1 x.1 x.2⟩, f.2.2 x.1 x.2⟩
    natural := fun {x y} u a => by
      obtain ⟨u, hu⟩ := u
      exact (congrArg (fun w => f.1.run w (A.space.res u a)) hu).symm.trans
        (f.1.natural y.2 u a).symm }
  invFun e := ⟨{
      run := fun {j} u x => e.app ⟨j, u⟩ x
      natural := fun {j k} u v x =>
        (e.natural (i := ⟨k, C.comp v u⟩) (j := ⟨j, u⟩) ⟨v, rfl⟩ x).symm },
    fun j u => map_add (e.app ⟨j, u⟩), fun j u => map_smul (e.app ⟨j, u⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## The formulas at a stage -/

/-- The context of the theory with one more variable, an element of the exponential. -/
abbrev with_ (f : (expo A.space A.space).obj i) :
    At A.symbols.model (.arr FiniteSyntax.V FiniteSyntax.V :: VectorSyntax.ctx) i :=
  (A.at_ i).cons (a := .arr FiniteSyntax.V FiniteSyntax.V) f

theorem at_get (u : C.Hom j i) {a : Ty} (w : Var VectorSyntax.ctx a) :
    ((A.at_ i).res u).get w = (A.at_ j).get w := by rw [at_res]

variable {A}

theorem value_family {g : Ctx} {ρ : At A.symbols.model g j} (f : (expo A.space A.space).obj i)
    (u : C.Hom j i) (w : Var g (.arr FiniteSyntax.V FiniteSyntax.V))
    (h : ρ.get w = (expo A.space A.space).res u f) (t : Tm g FiniteSyntax.V) :
    value (.bin .app (.var w) t) ρ = f.run u (value t ρ) := by
  rw [value_app, value_var, h]
  exact congrArg (fun v => f.run v (value t ρ)) (C.id_comp u)

theorem linear_forced (f : (expo A.space A.space).obj i) :
    Forced linear (A.with_ f) ↔ A.FamilyLinear f := by
  rw [linear, forced_and, forced_all_all, forced_all_all]
  refine and_congr (forall_congr' fun j => forall_congr' fun u => forall_congr' fun x =>
    forall_congr' fun y => ?_) (forall_congr' fun j => forall_congr' fun u =>
    forall_congr' fun a => forall_congr' fun y => ?_)
  · rw [forced_eq, value_family f u _ (by rfl),
      value_plus ((value_var _ _).trans (by exact A.at_get u plusV)),
      value_plus ((value_var _ _).trans (by exact A.at_get u plusV)),
      value_family f u _ (by rfl), value_family f u _ (by rfl)]
    simp only [value_var]
    rfl
  · rw [forced_eq, value_family f u _ (by rfl),
      value_smul ((value_var _ _).trans (by exact A.at_get u smulV)),
      value_smul ((value_var _ _).trans (by exact A.at_get u smulV)),
      value_family f u _ (by rfl)]
    simp only [value_var]
    rfl

theorem idempotent_forced (f : (expo A.space A.space).obj i) :
    Forced idempotent (A.with_ f) ↔
      ∀ j (u : C.Hom j i) (x : A.space.obj j), f.run u (f.run u x) = f.run u x := by
  rw [idempotent, forced_all]
  refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun x => ?_
  rw [forced_eq, value_family f u _ (by rfl), value_family f u _ (by rfl), value_var]
  rfl

theorem isZero_forced (f : (expo A.space A.space).obj i) :
    Forced isZero (A.with_ f) ↔
      ∀ j (u : C.Hom j i) (x : A.space.obj j), f.run u x = 0 := by
  rw [isZero, forced_all]
  refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun x => ?_
  rw [forced_eq, value_family f u _ (by rfl), value_var, value_var]
  exact Eq.congr rfl (A.at_get u zeroV)

theorem isIdentity_forced (f : (expo A.space A.space).obj i) :
    Forced isIdentity (A.with_ f) ↔
      ∀ j (u : C.Hom j i) (x : A.space.obj j), f.run u x = x := by
  rw [isIdentity, forced_all]
  refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun x => ?_
  rw [forced_eq, value_family f u _ (by rfl), value_var]
  rfl

variable (A)

/-- `primitive` at a stage tests the idempotents on the slices over all arrows into it. -/
theorem primitive_forced (i : C.Obj) :
    Forced primitive (A.at_ i) ↔ ∀ j (_ : C.Hom j i), (A.over j).TrivialIdempotents := by
  rw [primitive, forced_all_imp]
  refine forall_congr' fun j => forall_congr' fun u => ?_
  rw [at_res]
  have key (f : (expo A.space A.space).obj j) :
      (Forced (.bin .conj linear idempotent) (A.with_ f) →
        Forced (.bin .disj isZero isIdentity) (A.with_ f)) ↔
      (A.FamilyLinear f → (∀ k (v : C.Hom k j) x, f.run v (f.run v x) = f.run v x) →
        (∀ k (v : C.Hom k j) x, f.run v x = 0) ∨ ∀ k (v : C.Hom k j) x, f.run v x = x) := by
    rw [forced_and, forced_or, linear_forced, idempotent_forced, isZero_forced,
      isIdentity_forced, and_imp]
  constructor
  · intro h e he
    let f := (A.familyEnd j).symm e
    refine ((key f.1).mp (h f.1) f.2 fun k v x => ?_).imp (fun z x => z x.1 x.2)
      (fun o x => o x.1 x.2)
    exact congrArg (fun t : A.over j ⟶ A.over j => t.app ⟨k, v⟩ x) he
  · intro h f
    refine (key f).mpr fun hf he => ?_
    refine (h (A.familyEnd j ⟨f, hf⟩) (Hom.ext fun x => he x.1 x.2)).imp
      (fun z k v => z ⟨k, v⟩) (fun o k v => o ⟨k, v⟩)

/-- Validity of `primitive`: on every slice an idempotent is zero or the identity. -/
theorem primitive_iff :
    Holds (eval primitive A.symbols.ops) ↔ ∀ i, (A.over i).TrivialIdempotents := by
  rw [holds_forced]
  exact ⟨fun h i => (A.primitive_forced i).mp (h i) i (C.id i),
    fun h i => (A.primitive_forced i).mpr fun j _ => h j⟩

/-- `nonzero` at a stage is a double negation: every arrow into the stage can
be prolonged to one over which the fibre has a nonzero element. -/
theorem nonzero_forced (i : C.Obj) :
    Forced nonzero (A.at_ i) ↔
      ∀ j (_ : C.Hom j i), ∃ k, ∃ _ : C.Hom k j, ∃ x : A.space.obj k, x ≠ 0 := by
  rw [nonzero, forced_imp]
  refine forall_congr' fun j => forall_congr' fun u => ?_
  rw [at_res, forced_all]
  have key : (∀ k (v : C.Hom k j) (x : (A.symbols.model.obj FiniteSyntax.V : Presheaf C).obj k),
      Forced (.bin .eq (.var .z) (.var (.s zeroV))) (((A.at_ j).res v).cons x)) ↔
      ∀ k (_ : C.Hom k j) (x : A.space.obj k), x = 0 := by
    refine forall_congr' fun k => forall_congr' fun v => forall_congr' fun x => ?_
    rw [forced_eq, value_var, value_var]
    exact Eq.congr rfl (A.at_get v zeroV)
  rw [key]
  constructor
  · intro h
    by_contra no
    push Not at no
    exact forced_bot _ (h no)
  · rintro ⟨k, v, x, hx⟩ h
    exact absurd (h k v x) hx

theorem nonzero_iff :
    Holds (eval nonzero A.symbols.ops) ↔
      ∀ i, ∃ j, ∃ _ : C.Hom j i, ∃ x : A.space.obj j, x ≠ 0 := by
  rw [holds_forced]
  exact ⟨fun h i => (A.nonzero_forced i).mp (h i) i (C.id i),
    fun h i => (A.nonzero_forced i).mpr fun j _ => h j⟩

theorem indecomposable_forced (i : C.Obj) :
    Forced indecomposable (A.at_ i) ↔ Forced nonzero (A.at_ i) ∧ Forced primitive (A.at_ i) :=
  forced_and _ _ _

/-! ## Spaces over a slice -/

variable {A}

/-- Idempotents are detected by restriction along a functor surjective on objects. -/
theorem TrivialIdempotents.of_pull {D : Small.{0}} (F : SiteMap D C)
    (hF : Function.Surjective F.obj) (h : (A.pull F).TrivialIdempotents) :
    A.TrivialIdempotents := by
  intro e he
  let e' : A.pull F ⟶ A.pull F := Hom.pull F e
  have he' : e' ≫ e' = e' := congrArg (Hom.pull F) he
  refine (h e' he').imp (fun z i => ?_) (fun o i => ?_)
  · obtain ⟨k, rfl⟩ := hF i
    exact z k
  · obtain ⟨k, rfl⟩ := hF i
    exact o k

end Linear

/-- An iterated slice is a slice: an arrow into `x` over `i` is an arrow into its domain. -/
def flatten (x : (slice C i).Obj) : SiteMap (slice (slice C i) x) (slice C x.1) where
  obj y := ⟨y.1.1, y.2.1⟩
  hom u := ⟨u.1.1, congrArg Subtype.val u.2⟩
  id _ := rfl
  comp _ _ := rfl

def unflatten (x : (slice C i).Obj) : SiteMap (slice C x.1) (slice (slice C i) x) where
  obj y := ⟨⟨y.1, C.comp y.2 x.2⟩, ⟨y.2, rfl⟩⟩
  hom {y z} u := ⟨⟨u.1, by rw [← C.assoc, u.2]⟩, Subtype.ext u.2⟩
  id _ := rfl
  comp _ _ := rfl

theorem flatten_surjective (x : (slice C i).Obj) : Function.Surjective (flatten x).obj :=
  fun y => ⟨(unflatten x).obj y, rfl⟩

theorem unflatten_surjective (x : (slice C i).Obj) : Function.Surjective (unflatten x).obj := by
  obtain ⟨j, u⟩ := x
  rintro ⟨⟨k, w⟩, ⟨v, hv⟩⟩
  change C.Hom k j at v
  change C.comp v u = w at hv
  subst hv
  exact ⟨⟨k, v⟩, rfl⟩

/-- For a space over the slice at `i`, validity of the formula in the topos
over `i` is the predicate used for codes. -/
theorem primitive_slice (A : Linear K (slice C i)) :
    Holds (eval primitive A.symbols.ops) ↔ Primitive A := by
  rw [Linear.primitive_iff]
  constructor
  · intro h j u
    let x : (slice C i).Obj := ⟨j, u⟩
    let t : Linear.SiteIso (forget (slice C i) x) ((flatten x).then (post u)) := {
      go := fun y => ⟨C.id _, (C.id_comp _).trans y.2.2⟩
      back := fun y => ⟨C.id _, (C.id_comp _).trans y.2.2.symm⟩
      go_back := fun _ => Subtype.ext (C.id_comp _)
      back_go := fun _ => Subtype.ext (C.id_comp _)
      natural := fun _ => Subtype.ext ((C.comp_id _).trans (C.id_comp _).symm) }
    have h' : ((A.pull (post u)).pull (flatten x)).TrivialIdempotents :=
      (h x).of_iso (Linear.pullIso t A)
    exact h'.of_pull (flatten x) (flatten_surjective x)
  · rintro h ⟨j, u⟩
    exact Linear.TrivialIdempotents.of_pull (unflatten ⟨j, u⟩) (unflatten_surjective _) (h j u)

/-! ## Decompositions -/

namespace Linear
variable {A B D : Linear K C}

/-- All fibres are zero. -/
def IsNull (A : Linear K C) : Prop := ∀ i (x : A.space.obj i), x = 0

/-- The direct sum, formed on each fibre. -/
def direct (A B : Linear K C) : Linear K C where
  space := prod A.space B.space
  group i := inferInstanceAs (AddCommGroup (A.space.obj i × B.space.obj i))
  action i := inferInstanceAs (Module K (A.space.obj i × B.space.obj i))
  add u x y := Prod.ext (A.add u x.1 y.1) (B.add u x.2 y.2)
  scale u a x := Prod.ext (A.scale u a x.1) (B.scale u a x.2)

/-- The first projection of a direct sum, as an idempotent. -/
def keep (A B : Linear K C) : A.direct B ⟶ A.direct B where
  app i := (LinearMap.inl K (A.space.obj i) (B.space.obj i)).comp (LinearMap.fst K _ _)
  natural u _ := Prod.ext rfl (map_zero (B.res u)).symm

/-- The subspace on which two endomorphisms agree. -/
def agree (e f : A ⟶ A) : Linear K C where
  space := {
    obj := fun i => (e.app i).eqLocus (f.app i)
    res := fun u x => ⟨A.space.res u x.1, by
      change e.app _ (A.space.res u x.1) = f.app _ (A.space.res u x.1)
      rw [e.natural, f.natural, LinearMap.mem_eqLocus.mp x.2]⟩
    identity := fun i x => Subtype.ext (A.space.identity i x.1)
    compose := fun u v x => Subtype.ext (A.space.compose u v x.1) }
  group i := (inferInstance : AddCommGroup ((e.app i).eqLocus (f.app i)))
  action i := (inferInstance : Module K ((e.app i).eqLocus (f.app i)))
  add u x y := Subtype.ext (A.add u x.1 y.1)
  scale u a x := Subtype.ext (A.scale u a x.1)

/-- The zero endomorphism. -/
def null (A : Linear K C) : A ⟶ A := ⟨fun _ => 0, fun u _ => (map_zero (A.res u)).symm⟩

/-- The sum of the kernel and the fixed part of an endomorphism. -/
def sumParts (e : A ⟶ A) : (agree e A.null).direct (agree e (𝟙 A)) ⟶ A where
  app i := ((e.app i).eqLocus (A.null.app i)).subtype.coprod
    ((e.app i).eqLocus ((𝟙 A : A ⟶ A).app i)).subtype
  natural u x := (A.add u x.1.1 x.2.1).symm

/-- An idempotent splits. The inverse of the sum map is the one constructed by the certificate. -/
theorem split_idempotent (e : A ⟶ A) (he : e ≫ e = e) :
    Nonempty (A ≅ (agree e A.null).direct (agree e (𝟙 A))) := by
  obtain ⟨s, _, _, h, k⟩ :=
    Hom.splitting e fun i x => congrArg (fun t : A ⟶ A => t.app i x) he
  refine ⟨(isoOfBijective (sumParts e) fun i =>
    Function.bijective_iff_has_inverse.mpr ⟨fun x => s.app (i := i) x, ?_, ?_⟩).symm⟩
  · exact fun y => congrArg (fun t => t.app (i := i) y) k
  · exact fun x => congrArg (fun t => t.app (i := i) x) h

/-- Idempotents are trivial exactly when there is no decomposition into two nonzero parts. -/
theorem trivialIdempotents_iff : A.TrivialIdempotents ↔
    ∀ Y Z : Linear K C, Nonempty (A ≅ Y.direct Z) → Y.IsNull ∨ Z.IsNull := by
  constructor
  · rintro h Y Z ⟨d⟩
    have h' : (Y.direct Z).TrivialIdempotents := h.of_iso d
    refine (h' (keep Y Z) (Hom.ext fun _ _ => rfl)).imp (fun z i y => ?_) (fun o i z => ?_)
    · exact congrArg Prod.fst (z i ((y, 0) : Y.space.obj i × Z.space.obj i))
    · exact (congrArg Prod.snd (o i ((0, z) : Y.space.obj i × Z.space.obj i))).symm
  · intro h e he
    refine (h _ _ (split_idempotent e he)).symm.imp (fun z i x => ?_) (fun z i x => ?_)
    · exact congrArg Subtype.val (z i ⟨e.app i x, congrArg (fun t : A ⟶ A => t.app i x) he⟩)
    · have hx : e.app i (x - e.app i x) = 0 := by
        have h' : e.app i (e.app i x) = e.app i x := congrArg (fun t : A ⟶ A => t.app i x) he
        rw [map_sub, h', sub_self]
      exact (sub_eq_zero.mp (congrArg Subtype.val (z i ⟨x - e.app i x, hx⟩))).symm

variable (A)

/-- Validity of `primitive` excludes, on every slice, a decomposition into two nonzero parts,
and nothing else. -/
theorem primitive_iff_direct : Holds (eval primitive A.symbols.ops) ↔
    ∀ i (Y Z : Linear K (slice C i)), Nonempty (A.over i ≅ Y.direct Z) → Y.IsNull ∨ Z.IsNull :=
  A.primitive_iff.trans (forall_congr' fun _ => trivialIdempotents_iff)

/-- At a stage where `primitive` holds, no decomposition over it has two nonzero parts. -/
theorem primitive_forced_direct (h : Forced primitive (A.at_ i)) (Y Z : Linear K (slice C i))
    (d : A.over i ≅ Y.direct Z) : Y.IsNull ∨ Z.IsNull :=
  trivialIdempotents_iff.mp ((A.primitive_forced i).mp h i (C.id i)) Y Z ⟨d⟩

/-! ## Locally free spaces -/

/-- On a slice a constant space has the endomorphisms of its fibre. -/
theorem constant_trivial (V : Type) [AddCommGroup V] [Module K V] (i : C.Obj) :
    ((constant C K V).over i).TrivialIdempotents ↔
      ∀ e : V →ₗ[K] V, (∀ x, e (e x) = e x) → (∀ x, e x = 0) ∨ ∀ x, e x = x := by
  constructor
  · intro h e he
    let t : (constant C K V).over i ⟶ (constant C K V).over i := ⟨fun _ => e, fun _ _ => rfl⟩
    exact (h t (Hom.ext fun _ => he)).imp (fun z => z ⟨i, C.id i⟩) (fun o => o ⟨i, C.id i⟩)
  · intro h t ht
    let top : (slice C i).Obj := ⟨i, C.id i⟩
    have same (x : (slice C i).Obj) (y : V) : t.app x y = t.app top y :=
      t.natural (i := x) (j := top) ⟨x.2, C.comp_id _⟩ y
    refine (h (t.app top) fun x => congrArg (fun s : _ ⟶ _ => Hom.app s top x) ht).imp
      (fun z x y => (same x y).trans (z y)) (fun o x y => (same x y).trans (o y))

theorem coordinate_space_trivial (n : ℕ) :
    (∀ e : (Fin n → K) →ₗ[K] (Fin n → K), (∀ x, e (e x) = e x) →
      (∀ x, e x = 0) ∨ ∀ x, e x = x) ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have ab : b ≠ a := fun h => absurd (congrArg Fin.val h) one_ne_zero
    let e : (Fin n → K) →ₗ[K] (Fin n → K) := (LinearMap.single K _ a).comp (LinearMap.proj a)
    have he (x) : e x = Pi.single a (x a) := rfl
    rcases h e (fun x => by simp [he]) with z | o
    · have := congrFun (z (Pi.single a 1)) a
      simp [he] at this
    · have := congrFun (o (Pi.single b 1)) b
      simp [he, ab] at this
  · intro hn e he
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact .inl fun x => Subsingleton.elim _ _
    · let c := LinearEquiv.funUnique (Fin 1) K K
      let u : K →ₗ[K] K := c.toLinearMap.comp (e.comp c.symm.toLinearMap)
      have hu (x) : u (c x) = c (e x) := congrArg (fun y => c (e y)) (c.symm_apply_apply x)
      refine (Parallel.idem_scalar u fun x => ?_).imp (fun z x => ?_) (fun o x => ?_)
      · obtain ⟨x, rfl⟩ := c.surjective x
        rw [hu, hu, he]
      · exact c.injective ((hu x).symm.trans ((z _).trans (map_zero c).symm))
      · exact c.injective ((hu x).symm.trans (o _))

/-- At a stage where the space is free of rank `n`, indecomposability means `n = 1`. -/
theorem free_indecomposable_forced (n : ℕ) (i : C.Obj) (h : Forced (finiteFree n) (A.at_ i)) :
    Forced indecomposable (A.at_ i) ↔ n = 1 := by
  have free {j} (u : C.Hom j i) : Forced (finiteFree n) (A.at_ j) := by
    have := forced_res h u
    rwa [at_res] at this
  have rank {j} (u : C.Hom j i) := ((A.finiteFree_forced_rank n j).mp (free u)).1
  have hz : Forced nonzero (A.at_ i) ↔ n ≠ 0 := by
    rw [nonzero_forced]
    constructor
    · rintro h' rfl
      obtain ⟨k, v, x, hx⟩ := h' i (C.id i)
      have := (rank v).1
      have := Module.finrank_zero_iff.mp (rank v).2
      exact hx (Subsingleton.elim _ _)
    · intro hn j u
      have : 0 < Module.finrank K (A.space.obj j) := by rw [(rank u).2]; omega
      have := Module.nontrivial_of_finrank_pos this
      exact ⟨j, C.id j, exists_ne 0⟩
  have hp : Forced primitive (A.at_ i) ↔ n ≤ 1 := by
    have test {j} (u : C.Hom j i) : (A.over j).TrivialIdempotents ↔ n ≤ 1 := by
      obtain ⟨d⟩ := (A.finiteFree_forced_constant n j).mp (free u)
      rw [← coordinate_space_trivial (K := K) n, ← constant_trivial _ j]
      exact ⟨fun t => t.of_iso d, fun t => t.of_iso d.symm⟩
    rw [primitive_forced]
    exact ⟨fun t => (test (C.id i)).mp (t i (C.id i)), fun t j u => (test u).mpr t⟩
  rw [indecomposable_forced, hz, hp]
  omega

/-- A locally free space of rank `n` is internally indecomposable exactly when `n = 1`. -/
theorem free_indecomposable [Nonempty C.Obj] (n : ℕ)
    (h : Holds (eval (finiteFree n) A.symbols.ops)) :
    Holds (eval indecomposable A.symbols.ops) ↔ n = 1 := by
  rw [holds_forced] at h ⊢
  obtain ⟨i⟩ := ‹Nonempty C.Obj›
  exact ⟨fun t => (A.free_indecomposable_forced n i (h i)).mp (t i),
    fun t j => (A.free_indecomposable_forced n j (h j)).mpr t⟩

end Linear

#print axioms Linear.familyEnd
#print axioms Linear.primitive_iff
#print axioms Linear.nonzero_iff
#print axioms primitive_slice
#print axioms Linear.primitive_iff_direct
#print axioms Linear.free_indecomposable
end
end ToposProof.Representations
