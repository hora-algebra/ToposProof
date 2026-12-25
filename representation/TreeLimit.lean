import representation.LocalGlobal
import Mathlib.Basic.Finite.Sigma

/-! The limit of the criterion. A star with four edges, each with any
orientation, is a finite tree, so every internally finite free space on it is
constant. It has infinitely many classes of indecomposable diagrams over every
field. The criterion is therefore weaker than finite representation type for
finite connected quivers in general.

The diagrams are four subspaces of `W × W`: the two axes, the diagonal and the
graph of an endomorphism `T` of `W`. An edge out of the centre acts as the
inclusion of a subspace and an edge into the centre as the quotient by it. A map between
two such diagrams is one linear map commuting with the endomorphisms. For
`W = K` the scalar `T` is an isomorphism invariant. For the nilpotent shift on
`Kⁿ⁺¹` the diagram is indecomposable and `n` is an invariant. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits Relation Parallel
open OppRep (zero_iff indecomposable_iff)
noncomputable section

/-- A centre `none` and four leaves. For `o i = true` the edge runs from the
centre to the leaf `i`, otherwise from the leaf to the centre. -/
def Star (_o : Fin 4 → Bool) : Type := Option (Fin 4)

namespace Star
variable {o : Fin 4 → Bool}

def Edge (o : Fin 4 → Bool) : Option (Fin 4) → Option (Fin 4) → Type
  | none, some i => PLift (o i = true)
  | some i, none => PLift (o i = false)
  | _, _ => Empty

instance quiver (o : Fin 4 → Bool) : Quiver.{0} (Star o) := ⟨Edge o⟩

def centre : Star o := none
def leaf (i : Fin 4) : Star o := some i

instance : Finite (Star o) := inferInstanceAs (Finite (Option (Fin 4)))

instance (i j : Star o) : Finite (i ⟶ j) :=
  match i, j with
  | none, some _ => inferInstanceAs (Finite (PLift _))
  | some _, none => inferInstanceAs (Finite (PLift _))
  | none, none => inferInstanceAs (Finite Empty)
  | some _, some _ => inferInstanceAs (Finite Empty)

/-- Data on all edges from data on those out of and into the centre. -/
def edges {P : ∀ i j : Star o, (i ⟶ j) → Sort*}
    (out : ∀ i (h : o i = true), P centre (leaf i) ⟨h⟩)
    (back : ∀ i (h : o i = false), P (leaf i) centre ⟨h⟩) : ∀ i j a, P i j a
  | none, some i, ⟨h⟩ => out i h
  | some i, none, ⟨h⟩ => back i h
  | none, none, a => a.elim
  | some _, some _, a => a.elim

theorem joined (i : Star o) : EqvGen (fun i j : Star o => Nonempty (i ⟶ j)) centre i :=
  match i with
  | none => .refl _
  | some i => by
    cases h : o i
    · exact (EqvGen.rel (leaf i) centre ⟨⟨h⟩⟩).symm _ _
    · exact .rel centre (leaf i) ⟨⟨h⟩⟩

theorem connected (i j : Star o) : EqvGen (fun i j : Star o => Nonempty (i ⟶ j)) i j :=
  ((joined i).symm _ _).trans _ _ _ (joined j)

variable {K : Type} [Field K]

/-- Transport coordinates from the centre to the leaves. -/
theorem trivial {V : Type} [AddCommGroup V] [Module K V] (R : OppRep K (Star o))
    (e : R.V centre ≃ₗ[K] V) (h : ∀ {i j : Star o} (a : i ⟶ j), Function.Bijective (R.arrow a)) :
    R.Trivial V := by
  have leg (i : Fin 4) : ∃ t : R.V (leaf i) ≃ₗ[K] V,
      (∀ (h : o i = true) x, e (R.arrow (i := centre) (j := leaf i) ⟨h⟩ x) = t x) ∧
      ∀ (h : o i = false) x, t (R.arrow (i := leaf i) (j := centre) ⟨h⟩ x) = e x := by
    rcases Bool.eq_false_or_eq_true (o i) with k | k
    · let t := LinearEquiv.ofBijective _ (h (i := centre) (j := leaf i) ⟨k⟩)
      exact ⟨t.trans e, fun _ _ => rfl, fun n => (Bool.false_ne_true (n.symm.trans k)).elim⟩
    · let t := LinearEquiv.ofBijective _ (h (i := leaf i) (j := centre) ⟨k⟩)
      exact ⟨t.symm.trans e, fun n => (Bool.false_ne_true (k.symm.trans n)).elim,
        fun _ x => congrArg e (t.symm_apply_apply x)⟩
  choose t out back using leg
  let c : ∀ i : Star o, R.V i ≃ₗ[K] V
    | none => e
    | some i => t i
  exact ⟨c, @fun i j => edges (P := fun i j a => ∀ x, c i (R.arrow a x) = c j x) out back i j⟩

theorem localToGlobal (K : Type) [Field K] (o : Fin 4 → Bool) : LocalToGlobal K (Star o) :=
  localToGlobal_iff_constant.mpr fun _ A h => (h.frame centre).elim fun e =>
    (constant_iff A _).mpr (trivial (onEdges A) e fun a => h.bijective (Quiver.Hom.toPath a))

/-! ## Four subspaces -/

variable {W U : Type} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- The inclusions of the two axes, the diagonal and the graph of `T`. -/
def inclusion (T : W →ₗ[K] W) : Fin 4 → W →ₗ[K] W × W :=
  ![LinearMap.inl K W W, LinearMap.inr K W W, LinearMap.id.prod LinearMap.id, LinearMap.id.prod T]

/-- Linear maps onto `W` with these subspaces as kernels. -/
def quotient (T : W →ₗ[K] W) : Fin 4 → W × W →ₗ[K] W :=
  ![LinearMap.snd K W W, LinearMap.fst K W W, LinearMap.snd K W W - LinearMap.fst K W W,
    LinearMap.snd K W W - T.comp (LinearMap.fst K W W)]

variable (T : W →ₗ[K] W)

theorem quotient_inclusion (i : Fin 4) (x : W) : quotient T i (inclusion T i x) = 0 := by
  fin_cases i <;> simp [quotient, inclusion]

theorem mem_inclusion (i : Fin 4) (p : W × W) (h : quotient T i p = 0) :
    ∃ x, p = inclusion T i x := by
  obtain ⟨x, y⟩ := p
  fin_cases i
  · exact ⟨x, Prod.ext rfl h⟩
  · exact ⟨y, Prod.ext h rfl⟩
  · exact ⟨x, Prod.ext rfl (sub_eq_zero.mp h)⟩
  · exact ⟨x, Prod.ext rfl (sub_eq_zero.mp h)⟩

theorem inclusion_injective (i : Fin 4) : Function.Injective (inclusion T i) := by
  intro x y h
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h
  · exact congrArg Prod.fst h

theorem quotient_surjective (i : Fin 4) : Function.Surjective (quotient T i) := by
  intro y
  fin_cases i
  · exact ⟨(0, y), rfl⟩
  · exact ⟨(y, 0), rfl⟩
  · exact ⟨(0, y), sub_zero y⟩
  · exact ⟨(0, y), by simp [quotient]⟩

def Space (W : Type) : Star o → Type
  | none => W × W
  | some _ => W

@[instance_reducible] def group : (i : Star o) → AddCommGroup (Space W i)
  | none => inferInstanceAs (AddCommGroup (W × W))
  | some _ => inferInstanceAs (AddCommGroup W)

instance (i : Star o) : AddCommGroup (Space W i) := group i

@[instance_reducible] def action (K : Type) [Field K] {W : Type} [AddCommGroup W] [Module K W] :
    (i : Star o) → Module K (Space W i)
  | none => inferInstanceAs (Module K (W × W))
  | some _ => inferInstanceAs (Module K W)

instance (i : Star o) : Module K (Space W i) := action K i

/-- An edge acts as an inclusion or as a quotient, according to its direction. -/
def arrow (T : W →ₗ[K] W) : ∀ (i j : Star o), (i ⟶ j) → (Space W j →ₗ[K] Space W i) :=
  edges (P := fun i j _ => Space W j →ₗ[K] Space W i) (fun i _ => inclusion T i)
    fun i _ => quotient T i

/-- The diagram of the four subspaces of `W × W` given by `T`. -/
def four (o : Fin 4 → Bool) (T : W →ₗ[K] W) : OppRep K (Star o) where
  V := Space W
  arrow {i j} a := arrow T i j a

theorem four_finite [Module.Finite K W] : VertexFinite (four o T)
  | none => inferInstanceAs (Module.Finite K (W × W))
  | some _ => inferInstanceAs (Module.Finite K W)

variable {T} {S : U →ₗ[K] U}

/-- A map of diagrams is one linear map which commutes with the endomorphisms. -/
theorem four_hom (f : four o T ⟶ four o S) : ∃ a : W →ₗ[K] U,
    (∀ x, a (T x) = S (a x)) ∧ (∀ p : W × W, f.app centre p = (a p.1, a p.2)) ∧
      ∀ i (x : W), f.app (leaf i) x = a x := by
  let M : W × W →ₗ[K] U × U := f.app centre
  have keeps (i : Fin 4) (x : W) : ∃ y, M (inclusion T i x) = inclusion S i y := by
    cases h : o i
    · apply mem_inclusion
      refine (f.commute (i := leaf i) (j := centre) ⟨h⟩ (inclusion T i x)).symm.trans ?_
      exact (congrArg (f.app (leaf i)) (quotient_inclusion T i x)).trans (map_zero _)
    · exact ⟨f.app (leaf i) x, f.commute (i := centre) (j := leaf i) ⟨h⟩ x⟩
  let a : W →ₗ[K] U := (LinearMap.fst K U U).comp (M.comp (LinearMap.inl K W W))
  let b : W →ₗ[K] U := (LinearMap.snd K U U).comp (M.comp (LinearMap.inr K W W))
  have first (x : W) : M (x, 0) = (a x, 0) := by
    obtain ⟨y, h⟩ := keeps 0 x
    change M (x, 0) = (y, 0) at h
    exact Prod.ext rfl (congrArg Prod.snd h :)
  have second (x : W) : M (0, x) = (0, b x) := by
    obtain ⟨y, h⟩ := keeps 1 x
    change M (0, x) = (0, y) at h
    exact Prod.ext (congrArg Prod.fst h :) rfl
  have both (x y : W) : M (x, y) = (a x, b y) := by
    have h : ((x, y) : W × W) = (x, 0) + (0, y) := by simp
    rw [h, map_add, first, second]
    simp
  have same (x : W) : b x = a x := by
    obtain ⟨y, h⟩ := keeps 2 x
    have e : (a x, b x) = (y, y) := (both x x).symm.trans h
    exact (congrArg Prod.snd e).trans (congrArg Prod.fst e).symm
  have full (p : W × W) : M p = (a p.1, a p.2) := by rw [← same p.2]; exact both p.1 p.2
  have comm (x : W) : a (T x) = S (a x) := by
    obtain ⟨y, h⟩ := keeps 3 x
    have e : (a x, a (T x)) = (y, S y) := (full (x, T x)).symm.trans h
    exact (congrArg Prod.snd e).trans (congrArg (fun p => S p.1) e).symm
  refine ⟨a, comm, full, fun i x => ?_⟩
  cases h : o i
  · obtain ⟨p, rfl⟩ := quotient_surjective T i x
    refine (f.commute (i := leaf i) (j := centre) ⟨h⟩ p).trans ?_
    refine (congrArg (quotient S i) (full p)).trans ?_
    fin_cases i <;> simp [quotient, comm]
  · apply inclusion_injective S i
    refine (f.commute (i := centre) (j := leaf i) ⟨h⟩ x).symm.trans ?_
    refine (full (inclusion T i x)).trans ?_
    fin_cases i <;> simp [inclusion, comm]

theorem four_indec [Nontrivial W]
    (h : ∀ a : W →ₗ[K] W, (∀ x, a (a x) = a x) → (∀ x, a (T x) = T (a x)) →
      (∀ x, a x = 0) ∨ ∀ x, a x = x) : Indecomposable (four o T) := by
  refine indecomposable_iff.mpr ⟨fun z => ?_, fun f e => ?_⟩
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact hw ((zero_iff _).mp z (leaf 0) w)
  · obtain ⟨a, comm, hc, hl⟩ := four_hom f
    have idem (x : W) : a (a x) = a x := by
      have := OppRep.Hom.at_eq e (leaf 0) x
      change f.app (leaf 0) (f.app (leaf 0) x) = f.app (leaf 0) x at this
      rwa [hl, hl] at this
    rcases h a idem comm with z | z
    · refine .inl (OppRep.Hom.ext ?_)
      rintro (_ | i) x
      · exact (hc x).trans (Prod.ext (z _) (z _))
      · exact (hl i x).trans (z x)
    · refine .inr (OppRep.Hom.ext ?_)
      rintro (_ | i) x
      · exact (hc x).trans (Prod.ext (z _) (z _))
      · exact (hl i x).trans (z x)

/-- Isomorphic diagrams have conjugate endomorphisms. -/
theorem four_iso (d : four o T ≅ four o S) : ∃ e : W ≃ₗ[K] U, ∀ x, e (T x) = S (e x) := by
  obtain ⟨a, comm, -, ha⟩ := four_hom d.hom
  obtain ⟨b, -, -, hb⟩ := four_hom d.inv
  refine ⟨LinearEquiv.ofLinearMap a b (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_), comm⟩
  · have := OppRep.Hom.at_eq d.inv_hom_id (leaf 0) x
    exact (congrArg a (hb 0 x)).symm.trans ((ha 0 _).symm.trans this)
  · have := OppRep.Hom.at_eq d.hom_inv_id (leaf 0) x
    exact (congrArg b (ha 0 x)).symm.trans ((hb 0 _).symm.trans this)

/-! ## A family with a parameter in the field -/

/-- Four lines in the plane, spanned by `(1,0)`, `(0,1)`, `(1,1)` and `(1,c)`. -/
def lines (o : Fin 4 → Bool) (c : K) : OppRep K (Star o) := four o (c • LinearMap.id : K →ₗ[K] K)

theorem lines_dimension (c : K) : Module.finrank K ((lines o c).V centre) = 2 ∧
    ∀ i, Module.finrank K ((lines o c).V (leaf i)) = 1 :=
  ⟨(Module.finrank_prod (R := K) (M := K) (M' := K)).trans
    (by rw [Module.finrank_self]), fun _ => Module.finrank_self K⟩

theorem lines_indec (c : K) : Indecomposable (lines o c) := by
  refine four_indec fun a idem _ => ?_
  have scalar (x : K) : a x = x * a 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h : a 1 * a 1 = a 1 := (scalar (a 1)).symm.trans (idem 1)
  by_cases z : a 1 = 0
  · exact .inl fun x => by rw [scalar, z, mul_zero]
  · exact .inr fun x => by rw [scalar, mul_right_cancel₀ z (h.trans (one_mul _).symm), mul_one]

theorem lines_iso {c d : K} : Nonempty (lines o c ≅ lines o d) ↔ c = d := by
  refine ⟨fun ⟨u⟩ => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  obtain ⟨e, h⟩ := four_iso u
  have k : c • e 1 = d • e 1 := (map_smul e c 1).symm.trans (h 1)
  exact smul_left_injective K (e.map_ne_zero_iff.mpr one_ne_zero) k

def linesClass (o : Fin 4 → Bool) (c : K) : Classes K (Star o) :=
  Quotient.mk _ (realizeFinite (lines o c) (four_finite _) (lines_indec c))

/-- Different parameters give different classes with the same dimensions. -/
theorem linesClass_injective : Function.Injective (linesClass (K := K) o) := by
  intro c d h
  obtain ⟨k⟩ := (diagram_iso _ _).mp (Quotient.exact h)
  exact lines_iso.mp ⟨((quiverEquivalence K _).counitIso.app _).symm ≪≫ k⟩

/-! ## Infinitely many classes over every field -/

theorem shift_indec (n : ℕ) : Indecomposable (four o (Marked.shift K n)) :=
  four_indec fun _ idem comm => Marked.idem_shift idem comm

theorem infinite (K : Type) [Field K] (o : Fin 4 → Bool) : Infinite (Classes K (Star o)) := by
  let c (n : ℕ) : Classes K (Star o) :=
    Quotient.mk _ (realizeFinite (four o (Marked.shift K n)) (four_finite _) (shift_indec n))
  refine Infinite.of_injective c fun m n h => ?_
  obtain ⟨k⟩ := (diagram_iso _ _).mp (Quotient.exact h)
  obtain ⟨e, -⟩ := four_iso (((quiverEquivalence K _).counitIso.app _).symm ≪≫ k)
  simpa using e.finrank_eq

end Star

/-- The star with four edges satisfies the criterion and has infinite
representation type, for all orientations and over every field. -/
theorem star_limit (K : Type) [Field K] (o : Fin 4 → Bool) :
    LocalToGlobal K (Star o) ∧ ¬ Finite (Classes K (Star o)) :=
  ⟨Star.localToGlobal K o, (Star.infinite K o).not_finite⟩

/-- The criterion does not imply finite representation type for all finite
connected quivers. -/
theorem criterion_limit (K : Type) [Field K] :
    ¬ ∀ (Q : Type) [Quiver.{0} Q], Finite Q → Finite (Σ i j : Q, i ⟶ j) →
      (∀ i j : Q, EqvGen (fun i j => Nonempty (i ⟶ j)) i j) →
      LocalToGlobal K Q → Finite (Classes K Q) := fun h =>
  (star_limit K fun _ => true).2
    (h _ inferInstance inferInstance Star.connected (star_limit K _).1)

#print axioms Star.linesClass_injective
#print axioms star_limit
#print axioms criterion_limit
end
end ToposProof.Representations
