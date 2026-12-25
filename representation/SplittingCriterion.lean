import representation.LocalGlobal
import representation.RigidFinite
import representation.SplittingFormula
import representation.TreeLimit

/-! Finite representation type in the topos of a quiver. It says that every exact
sequence `0 → X → Y → X → 0` of internal vector spaces with `X` indecomposable has a
global witness of the formula "s is a linear section of p". Exactness is a formula as
well. Indecomposability and the finite dimension of the fibres of `X` are conditions
from outside.

The simplest case is the constant line. Its self-extensions always split internally,
and they split globally exactly when every space with an internal basis is constant,
which is to say that the underlying graph is a forest.

Internal splitting does not suffice. On the star with four edges out of the centre every
self-extension of an indecomposable space splits internally, while there are infinitely
many classes. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits Relation Presheaf Base Model FiniteSyntax
open Parallel (VertexFinite Classes of_iso)
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q]

namespace Internal
variable {C : Small.{0}} {X Y : Internal K C}

/-- The formula `shortExact` for maps of internal vector spaces. -/
def Exact (ι : X ⟶ Y) (p : Y ⟶ X) : Prop :=
  Holds (eval shortExact (exactEnv (Hom.fibres ι) (Hom.fibres p)))

/-- The formula `splits` for a map of internal vector spaces. -/
def SplitsLocally (p : Y ⟶ X) : Prop := Holds (eval splits (splitEnv (Hom.fibres p)))

/-- The formula `sectionOf` has a global witness. -/
def SplitsGlobally (p : Y ⟶ X) : Prop := GlobalWitness (Hom.fibres p)

theorem splitsGlobally_iff (p : Y ⟶ X) : SplitsGlobally p ↔ ∃ s : X ⟶ Y, s ≫ p = 𝟙 X := by
  let F := (internalEquivalence K C).functor
  refine (globalWitness_iff _).trans ⟨fun ⟨s, e⟩ => ?_,
    fun ⟨s, e⟩ => ⟨F.map s, (F.map_comp s p).symm.trans ((congrArg F.map e).trans (F.map_id X))⟩⟩
  let t : F.obj X ⟶ F.obj Y := s
  exact ⟨F.preimage t, F.map_injective ((F.map_comp _ _).trans
    ((congrArg (· ≫ F.map p) (F.map_preimage t)).trans (Eq.trans e (F.map_id X).symm)))⟩

end Internal

section Quiver
variable {X Y : Internal K (pathSite Q)}

theorem exact_read (ι : X ⟶ Y) (p : Y ⟶ X) : Internal.Exact ι p ↔
    ShortExact ((quiverEquivalence K Q).functor.map ι) ((quiverEquivalence K Q).functor.map p) :=
  (shortExact_formula _ _).trans
    ⟨fun h => ⟨h.injective, h.surjective, h.exact⟩, fun h => ⟨h.injective, h.surjective, h.exact⟩⟩

/-- A space has no self-extensions exactly when each of its self-extensions in the
topos has a global witness of the splitting formula. -/
theorem rigid_iff_splits (X : Internal K (pathSite Q)) : Rigid (readDiagram X) ↔
    ∀ (Y : Internal K (pathSite Q)) (ι : X ⟶ Y) (p : Y ⟶ X),
      Internal.Exact ι p → Internal.SplitsGlobally p := by
  let F := (quiverEquivalence K Q).functor
  constructor
  · intro r Y ι p x
    obtain ⟨s, e⟩ := r.section ((exact_read ι p).mp x)
    refine (Internal.splitsGlobally_iff p).mpr ⟨F.preimage s, F.map_injective ?_⟩
    rw [F.map_comp, F.map_preimage, F.map_id]
    exact e
  · intro h
    refine noExt_iff_splits.mpr fun E ι p x => ?_
    let d : F.obj (realize E) ≅ E := (quiverEquivalence K Q).counitIso.app E
    have hd := (isIso_iff d.hom).mp inferInstance
    have id₁ (i) (y : E.V i) : d.hom.app i (d.inv.app i y) = y := OppRep.Hom.at_eq d.inv_hom_id i y
    have id₂ (i) (y) : d.inv.app i (d.hom.app i y) = y := OppRep.Hom.at_eq d.hom_inv_id i y
    have x' : ShortExact (F.map (F.preimage (ι ≫ d.inv))) (F.map (F.preimage (d.hom ≫ p))) := by
      rw [F.map_preimage, F.map_preimage]
      refine ⟨fun i a b e => x.injective i ((id₁ i _).symm.trans
          ((congrArg (d.hom.app i) e).trans (id₁ i _))),
        fun i => (x.surjective i).comp (hd i).2, fun i => ?_⟩
      ext y
      have m : (∃ a, ι.app i a = d.hom.app i y) ↔ p.app i (d.hom.app i y) = 0 :=
        SetLike.ext_iff.mp (x.exact i) (d.hom.app i y)
      refine Iff.trans ⟨?_, ?_⟩ m
      · rintro ⟨a, rfl⟩
        exact ⟨a, (id₁ i _).symm⟩
      · rintro ⟨a, e⟩
        exact ⟨a, (congrArg (d.inv.app i) e).trans (id₂ i y)⟩
    obtain ⟨s, e⟩ := (Internal.splitsGlobally_iff _).mp (h _ _ _ ((exact_read _ _).mpr x'))
    refine ⟨F.map s ≫ d.hom, ?_⟩
    have e := congrArg F.map e
    rw [F.map_comp, F.map_preimage, F.map_id] at e
    rw [Category.assoc]
    exact e

end Quiver

/-- Finite representation type is the global splitting of all self-extensions of
indecomposable spaces in the topos, for every field and every quiver with finitely
many vertices. -/
theorem finite_iff_internal_splits (K Q : Type) [Field K] [Quiver.{0} Q] [Finite Q] :
    Finite (Classes K Q) ↔
      ∀ X : Internal K (pathSite Q), VertexFinite (readDiagram X) → Indecomposable X →
        ∀ (Y : Internal K (pathSite Q)) (ι : X ⟶ Y) (p : Y ⟶ X),
          Internal.Exact ι p → Internal.SplitsGlobally p := by
  rw [finite_iff_rigid]
  constructor
  · intro h X hX iX
    exact (rigid_iff_splits X).mp (h _ hX ((read_indec X).mp iX))
  · intro h V hV iV
    let R := Parallel.realizeFinite V hV iV
    exact (rigid_iso ((quiverEquivalence K Q).counitIso.app V)).mp
      ((rigid_iff_splits R.val).mpr (h R.val R.property.1 R.property.2))

/-- It is enough to test the bricks. -/
theorem finite_iff_bricks (K Q : Type) [Field K] [Quiver.{0} Q] [Finite Q] :
    Finite (Classes K Q) ↔ ∀ B : OppRep K Q, VertexFinite B → Brick B → Rigid B := by
  refine ⟨fun h B f b => finite_implies_rigid h B f b.indecomposable, fun h => ?_⟩
  refine rigid_implies_finite fun V hV iV => ?_
  by_contra r
  obtain ⟨B, hB, b, rB⟩ := nonrigid_brick hV iV fun k => r k.2
  exact rB (h B hB b)

/-! ## The constant line -/

/-- The constant line as an internal vector space. -/
abbrev constantLine (K Q : Type) [Field K] [Quiver.{0} Q] : Internal K (pathSite Q) :=
  (Linear.constant (pathSite Q) K K).internal

/-- Every self-extension of the constant line splits internally. -/
theorem line_splits_locally {Y : Internal K (pathSite Q)} {ι : constantLine K Q ⟶ Y}
    {p : Y ⟶ constantLine K Q} (x : Internal.Exact ι p) : Internal.SplitsLocally p :=
  splits_of_bijective _ ((shortExact_formula _ _).mp x).surjective fun _ => Function.bijective_id

/-- The diagram of the constant line. -/
abbrev lineDiagram (K Q : Type) [Field K] [Quiver.{0} Q] : OppRep K Q where
  V _ := K
  arrow _ := LinearMap.id

def readLine (K Q : Type) [Field K] [Quiver.{0} Q] :
    readDiagram (constantLine K Q) ≅ lineDiagram K Q where
  hom := ⟨fun _ => ⟨⟨fun x => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  inv := ⟨fun _ => ⟨⟨fun x => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  hom_inv_id := OppRep.Hom.ext fun _ _ => rfl
  inv_hom_id := OppRep.Hom.ext fun _ _ => rfl

/-- Any two vertices are joined by edges, in either direction. -/
def Joined (Q : Type) [Quiver.{0} Q] : Prop :=
  Nonempty Q ∧ ∀ i j : Q, EqvGen (fun k l => Nonempty (k ⟶ l)) i j

theorem line_indecomposable (h : Joined Q) : Indecomposable (constantLine K Q) := by
  obtain ⟨⟨r⟩, h⟩ := h
  refine (read_indec _).mpr (of_iso (readLine K Q).symm
    (OppRep.indecomposable_iff.mpr ⟨fun z => ?_, fun f e => ?_⟩))
  · exact one_ne_zero (α := K) ((OppRep.zero_iff _).mp z r (1 : K))
  · let c (i : Q) : K := f.app i (1 : K)
    have same {i j : Q} (q : EqvGen (fun k l => Nonempty (k ⟶ l)) i j) : c i = c j := by
      induction q with
      | rel i j a =>
        obtain ⟨a⟩ := a
        exact f.commute a (1 : K)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have val (i : Q) (x : K) : f.app i x = x * c r := by
      rw [← same (h i r)]
      exact (congrArg (f.app i) (mul_one x).symm).trans (map_smul (f.app i) x (1 : K))
    have sq : c r * c r = c r := (val r (c r)).symm.trans (OppRep.Hom.at_eq e r (1 : K))
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp sq with z | o
    · exact .inl (OppRep.Hom.ext fun i (x : K) => (val i x).trans (z ▸ mul_zero x))
    · exact .inr (OppRep.Hom.ext fun i (x : K) => (val i x).trans (o ▸ mul_one x))

/-- The line has no self-extension exactly when every function on the edges is the
difference of a function on the vertices. -/
theorem line_rigid_iff : Rigid (readDiagram (constantLine K Q)) ↔
    ∀ g : Arrows Q → K, ∃ t : Q → K, ∀ {i j : Q} (a : i ⟶ j), t j - t i = g ⟨i, j, a⟩ := by
  rw [rigid_iso (readLine K Q), Rigid, noExt_iff]
  constructor
  · intro h g
    obtain ⟨t, e⟩ := h fun b => LinearMap.toSpanSingleton K K (g b)
    exact ⟨fun i => t i (1 : K), fun a => (e a (1 : K)).trans (one_smul K _)⟩
  · intro h c
    obtain ⟨t, e⟩ := h fun b => c b (1 : K)
    refine ⟨fun i => LinearMap.toSpanSingleton K K (t i), fun {i j} a (x : K) => ?_⟩
    change x • t j - x • t i = c ⟨i, j, a⟩ x
    rw [← smul_sub, e, ← map_smul, smul_eq_mul, mul_one]

/-- An edge whose ends remain joined after its removal carries a nontrivial class. -/
theorem line_forest (h : Rigid (readDiagram (constantLine K Q))) : Forest Q := by
  classical
  intro i j a q
  obtain ⟨t, e⟩ := line_rigid_iff.mp h fun b => if b = ⟨i, j, a⟩ then 1 else 0
  have same {k l : Q} (q : EqvGen (fun k l => ∃ b : k ⟶ l,
      (⟨k, l, b⟩ : Σ k l : Q, k ⟶ l) ≠ ⟨i, j, a⟩) k l) : t k = t l := by
    induction q with
    | rel k l b =>
      obtain ⟨b, n⟩ := b
      exact (sub_eq_zero.mp ((e b).trans (ite_eq_right n))).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have k := (e a).trans (ite_eq_left rfl)
  rw [same q, sub_self] at k
  exact zero_ne_one k

/-- If spaces with an internal basis are constant, extensions of the line split. -/
theorem LocalToGlobal.line_rigid (h : LocalToGlobal K Q) :
    Rigid (readDiagram (constantLine K Q)) := by
  refine line_rigid_iff.mpr fun g => ?_
  let R : OppRep K Q := {
    V := fun _ => K × K
    arrow := fun {i j} a =>
      (LinearMap.fst K K K + g ⟨i, j, a⟩ • LinearMap.snd K K K).prod (LinearMap.snd K K K) }
  have hR : R.object.LocallyConstant 2 := OppRep.object_locallyConstant
    (fun _ => ⟨(LinearEquiv.finTwoArrow K K).symm⟩) fun {i j} a =>
      Function.bijective_iff_has_inverse.mpr
        ⟨fun x : K × K => (x.1 - g ⟨i, j, a⟩ * x.2, x.2),
          fun x => Prod.ext (add_sub_cancel_right _ _) rfl,
          fun x => Prod.ext (sub_add_cancel _ _) rfl⟩
  obtain ⟨e, edge⟩ : ∃ e : Q → (K × K) ≃ₗ[K] (Fin 2 → K), ∀ {i j : Q} (a : i ⟶ j) (x y : K),
      e i (x + g ⟨i, j, a⟩ * y, y) = e j (x, y) := by
    obtain ⟨e, he⟩ := (constant_iff _ _).mp (localToGlobal_iff_constant.mp h 2 _ hR)
    exact ⟨e, fun {i j} a x y =>
      (congrArg (e i) (oneEdge K Q R a (x, y)).symm).trans (he a (x, y))⟩
  -- A functional chosen from the image of the first basis vector alone.
  have dual (u : Fin 2 → K) : ∃ f : (Fin 2 → K) →ₗ[K] K, u ≠ 0 → f u = 1 := by
    by_cases z : u = 0
    · exact ⟨0, fun n => (n z).elim⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp z
      exact ⟨(u k)⁻¹ • LinearMap.proj k, fun _ => inv_mul_cancel₀ hk⟩
  choose f hf using dual
  refine ⟨fun i => f (e i (1, 0)) (e i (0, 1)), fun {i j} a => ?_⟩
  have first : e i (1, 0) = e j (1, 0) := by
    rw [← edge a, mul_zero, add_zero]
  have second : e j (0, 1) =
      g ⟨i, j, a⟩ • e i (1, 0) + e i (0, 1) := by
    rw [← edge a, ← map_smul, ← map_add]
    exact congrArg (e i) (Prod.ext (by simp) (by simp))
  have nz : e i (1, 0) ≠ 0 := fun z =>
    one_ne_zero (α := K) (congrArg Prod.fst ((e i).map_eq_zero_iff.mp z))
  change f (e j (1, 0)) (e j (0, 1)) - _ = _
  rw [← first, second, map_add, map_smul, hf _ nz, smul_eq_mul, mul_one]
  exact add_sub_cancel_right _ _

/-- For the constant line the splitting criterion is the passage from internal to global
freeness, and both say that the underlying graph is a forest. -/
theorem line_splits_iff (K : Type) [Field K] [Finite (Σ i j : Q, i ⟶ j)] :
    (∀ (Y : Internal K (pathSite Q)) (ι : constantLine K Q ⟶ Y) (p : Y ⟶ constantLine K Q),
      Internal.Exact ι p → Internal.SplitsGlobally p) ↔ LocalToGlobal K Q :=
  (rigid_iff_splits _).symm.trans
    ⟨fun h => Forest.localToGlobal (line_forest h), LocalToGlobal.line_rigid⟩

/-! ## Internal splitting is not enough -/

/-- Sections at the vertices, compatible with the edges that lead to `r`, give a section
over the slice over `r`. -/
theorem section_over {A E : Linear K (pathSite Q)} (p : E ⟶ A) (r : Q)
    (t : ∀ i : Q, A.space.obj i →ₗ[K] E.space.obj i) (sec : ∀ i x, p.app i (t i x) = x)
    (nat : ∀ {i j : Q} (a : i ⟶ j), Nonempty (Quiver.Path j r) → ∀ x,
      t i ((onEdges A).arrow a x) = (onEdges E).arrow a (t j x)) :
    ∃ s : A.over r ⟶ E.over r, s ≫ overMap p r = 𝟙 (A.over r) := by
  have all {i j : Q} (q : Quiver.Path i j) (h : Nonempty (Quiver.Path j r)) (x : A.space.obj j) :
      t i (A.space.res q x) = E.space.res q (t j x) := by
    rw [← allPaths, ← allPaths]
    induction q with
    | nil =>
      rw [OppRep.restrict, OppRep.restrict]
      rfl
    | cons q a ih =>
      rw [OppRep.restrict, OppRep.restrict]
      refine (ih (h.map a.toPath.comp) _).trans ?_
      exact congrArg ((onEdges E).restrict q) (nat a h x)
  exact ⟨⟨fun z => t z.1, fun {_ w} u x => all u.1 ⟨w.2⟩ x⟩, Linear.Hom.ext fun z x => sec z.1 x⟩

namespace Star
open OppRep (zero_iff indecomposable_iff)

/-- The star with all four edges out of the centre. A diagram on it consists of four maps
from the spaces at the leaves to the space at the centre. -/
abbrev Out : Type := Star fun _ => true

abbrev spoke (k : Fin 4) : (centre : Out) ⟶ leaf k := ⟨rfl⟩

/-- An indecomposable diagram has injective maps or vanishes at the centre: the kernels of
the maps form a direct summand. -/
theorem injective_or_zero {A : OppRep K Out} (h : Indecomposable A) :
    (∀ k, Function.Injective (A.arrow (spoke k))) ∨ ∀ x : A.V centre, x = 0 := by
  choose l hl using fun k => (LinearMap.ker (A.arrow (spoke k))).subtype
    |>.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let q (k) : A.V (leaf k) →ₗ[K] A.V (leaf k) :=
    (LinearMap.ker (A.arrow (spoke k))).subtype.comp (l k)
  let π : ∀ i : Out, A.V i →ₗ[K] A.V i
    | none => 0
    | some k => q k
  have fix (k) (x : A.V (leaf k)) (z : A.arrow (spoke k) x = 0) : π (leaf k) x = x :=
    congrArg Subtype.val (LinearMap.congr_fun (hl k) ⟨x, z⟩)
  let e : A ⟶ A := ⟨π, @fun i j => edges (P := fun i j a => ∀ x, π i (A.arrow a x) =
    A.arrow a (π j x)) (fun k _ x => (l k x).property.symm) (fun _ h => nomatch h) i j⟩
  have idem : e ≫ e = e := by
    refine OppRep.Hom.ext ?_
    rintro (_ | k) x
    · rfl
    · exact fix k _ (l k x).property
  rcases (indecomposable_iff.mp h).2 e idem with z | o
  · refine .inl fun k => (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    exact (fix k x hx).symm.trans (OppRep.Hom.at_eq z (leaf k) x)
  · exact .inr fun x => (OppRep.Hom.at_eq o centre x).symm

theorem centre_empty : ∀ {i : Out}, (i ⟶ centre) → False
  | none, a => a.elim
  | some _, ⟨h⟩ => nomatch h

theorem path_leaf {n : Fin 4} {j : Out} (q : Quiver.Path (leaf n : Out) j) : j = leaf n := by
  induction q with
  | nil => rfl
  | @cons b c _ a ih =>
    subst ih
    match c, a with
    | none, a => exact (centre_empty a).elim
    | some _, a => exact a.elim

end Star

/-- On the star with four edges out of the centre, every self-extension of an
indecomposable space splits internally, although there are infinitely many classes. The
global witness in the criterion cannot be replaced by validity of the formula. -/
theorem star_splits_locally (K : Type) [Field K] :
    (∀ X : Internal K (pathSite Star.Out), Indecomposable X →
      ∀ (Y : Internal K (pathSite Star.Out)) (ι : X ⟶ Y) (p : Y ⟶ X),
        Internal.Exact ι p → Internal.SplitsLocally p) ∧
      ¬ Finite (Classes K Star.Out) := by
  refine ⟨fun X iX Y ι p x => (splits_formula _).mpr fun r => ?_, (star_limit K _).2⟩
  have x := (exact_read ι p).mp x
  have cases := Star.injective_or_zero ((read_indec X).mp iX)
  let A := readDiagram X
  let E := readDiagram Y
  let P : E ⟶ A := (quiverEquivalence K _).functor.map p
  let I : A ⟶ E := (quiverEquivalence K _).functor.map ι
  choose t ht using fun i => (P.app i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (x.surjective i))
  have sec (i) (v : A.V i) : P.app i (t i v) = v := LinearMap.congr_fun (ht i) v
  -- At the centre a section can be adapted to one leaf.
  have adapt (k : Fin 4) : ∃ c : A.V Star.centre →ₗ[K] E.V Star.centre,
      (∀ v, P.app Star.centre (c v) = v) ∧
        ∀ v, c (A.arrow (Star.spoke k) v) = E.arrow (Star.spoke k) (t (Star.leaf k) v) := by
    rcases cases with inj | zero
    · obtain ⟨l, hl⟩ := (A.arrow (Star.spoke k)).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr (inj k))
      have back (v) : l (A.arrow (Star.spoke k) v) = v := LinearMap.congr_fun hl v
      refine ⟨t _ + ((E.arrow (Star.spoke k)).comp (t _) -
        (t _).comp (A.arrow (Star.spoke k))).comp l, fun v => ?_, fun v => ?_⟩
      · change P.app _ (t _ v + (E.arrow (Star.spoke k) (t _ (l v)) -
          t _ (A.arrow (Star.spoke k) (l v)))) = v
        rw [map_add, map_sub, P.commute, sec, sec, sec, sub_self, add_zero]
      · change t _ (A.arrow (Star.spoke k) v) + (E.arrow (Star.spoke k)
          (t _ (l (A.arrow (Star.spoke k) v))) -
            t _ (A.arrow (Star.spoke k) (l (A.arrow (Star.spoke k) v)))) = _
        rw [back, add_sub_cancel]
    · have none (y : E.V Star.centre) : y = 0 := by
        have m : y ∈ LinearMap.range (I.app Star.centre) :=
          (x.exact Star.centre).ge (zero (P.app Star.centre y))
        obtain ⟨v, rfl⟩ := m
        rw [zero v, map_zero]
      exact ⟨t _, sec _, fun v => (none _).trans (none _).symm⟩
  match r with
  | none =>
    refine section_over _ _ t sec fun {i j} a ⟨q⟩ => ?_
    match j with
    | none => exact (Star.centre_empty a).elim
    | some n => exact nomatch Star.path_leaf q
  | some k =>
    obtain ⟨c, hc, nat⟩ := adapt k
    let s : ∀ i : Star.Out, A.V i →ₗ[K] E.V i
      | none => c
      | some n => t (Star.leaf n)
    refine section_over _ _ s (fun | none => hc | some n => sec _) fun {i j} a ⟨q⟩ => ?_
    match i, j, a with
    | _, none, a => exact (Star.centre_empty a).elim
    | some _, some _, a => exact a.elim
    | none, some n, ⟨_⟩ =>
      obtain rfl : k = n := Option.some.inj (Star.path_leaf q)
      exact nat

#print axioms rigid_iff_splits
#print axioms star_splits_locally
#print axioms finite_iff_bricks
#print axioms finite_iff_internal_splits
#print axioms line_splits_locally
#print axioms line_indecomposable
#print axioms line_splits_iff
end
end ToposProof.Representations
