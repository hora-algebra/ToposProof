import representation.Classes
import representation.LineFlags

/-! A line quiver with any orientation has finite representation type over
any field. An indecomposable diagram is one-dimensional on a set of vertices
and zero elsewhere, with identity maps inside the set. No dimension is
assumed: the one-dimensional piece found at a nonzero vertex splits off, so
it is the whole diagram. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits
open Parallel (retract_iso Classes)
noncomputable section
variable {K Q : Type} [Field K]

/-- The scalars allowed at i: all of K on S, only zero off S. -/
def fibre (K : Type) [Field K] (S : Set Q) (i : Q) : Submodule K K where
  carrier := {c | i ∉ S → c = 0}
  add_mem' h k n := by rw [h n, k n, add_zero]
  zero_mem' _ := rfl
  smul_mem' a _ h n := by rw [h n, smul_zero]

theorem fibre_on {S : Set Q} {i : Q} (h : i ∈ S) : fibre K S i = ⊤ :=
  eq_top_iff.mpr fun _ _ n => (n h).elim

theorem fibre_off {S : Set Q} {i : Q} (h : i ∉ S) : fibre K S i = ⊥ :=
  eq_bot_iff.mpr fun _ k => k h

variable [Quiver.{0} Q]

open Classical in
/-- The diagram with K on S and zero off S. An edge with both ends in S acts
as the identity, any other edge as zero. -/
def thin (K : Type) [Field K] (S : Set Q) : OppRep K Q where
  V i := fibre K S i
  arrow {i j} _ :=
    { toFun := fun c => ⟨if i ∈ S then c.val else 0, fun h => ite_eq_right h⟩
      map_add' := fun c d => Subtype.ext (by
        change (if i ∈ S then c.val + d.val else 0) = _ + _
        split_ifs <;> simp)
      map_smul' := fun a c => Subtype.ext (by
        change (if i ∈ S then a * c.val else 0) = a * _
        split_ifs <;> simp) }

theorem thin_on {S : Set Q} {i j : Q} (a : i ⟶ j) (h : i ∈ S) (c : (thin K S).V j) :
    ((thin K S).arrow a c).val = c.val := ite_eq_left h

theorem thin_off {S : Set Q} {i j : Q} (a : i ⟶ j) (h : ¬ (i ∈ S ∧ j ∈ S))
    (c : (thin K S).V j) : (thin K S).arrow a c = 0 := by
  apply Subtype.ext
  by_cases hi : i ∈ S
  · exact (thin_on a hi c).trans (c.property fun hj => h ⟨hi, hj⟩)
  · exact ((thin K S).arrow a c).property hi

variable {A : OppRep K Q} {S : Set Q}

def Into.hom {x : ∀ i, A.V i} (h : Into S x) : thin K S ⟶ A where
  app i := (LinearMap.toSpanSingleton K (A.V i) (x i)).comp (fibre K S i).subtype
  commute {i j} a c := by
    change ((thin K S).arrow a c).val • x i = A.arrow a (c.val • x j)
    rw [map_smul]
    by_cases hj : j ∈ S
    · rw [h.edge i j a hj]
      by_cases hi : i ∈ S
      · rw [thin_on a hi]
      · rw [h.off i hi, smul_zero, smul_zero]
    · rw [thin_off a (fun k => hj k.2), c.property hj, zero_smul]
      exact zero_smul K _

def Onto.hom {f : ∀ i, A.V i →ₗ[K] K} (h : Onto S f) : A ⟶ thin K S where
  app i := (f i).codRestrict (fibre K S i) fun v n => by rw [h.off i n]; rfl
  commute {i j} a v := by
    apply Subtype.ext
    by_cases hi : i ∈ S
    · rw [thin_on a hi]
      exact h.edge i j a hi v
    · rw [thin_off a (fun k => hi k.1)]
      change f i _ = 0
      rw [h.off i hi]
      rfl

theorem split_thin {x : ∀ i, A.V i} {f : ∀ i, A.V i →ₗ[K] K} (h : Into S x) (k : Onto S f)
    (one : ∀ i ∈ S, f i (x i) = 1) : h.hom ≫ k.hom = 𝟙 (thin K S) := by
  apply OppRep.Hom.ext
  intro i c
  apply Subtype.ext
  change f i (c.val • x i) = c.val
  by_cases hi : i ∈ S
  · rw [map_smul, one i hi, smul_eq_mul, mul_one]
  · rw [c.property hi, zero_smul, map_zero]

theorem thin_nonzero (h : S.Nonempty) : ¬ IsZero (thin K S) := by
  obtain ⟨i, hi⟩ := h
  intro z
  have e := (OppRep.zero_iff _).mp z i (⟨1, fun n => (n hi).elim⟩ : fibre K S i)
  exact one_ne_zero (congrArg Subtype.val e)

theorem line_classify (o : List Bool) (A : OppRep K (Line o)) (h : Indecomposable A) :
    ∃ S : Set (Line o), Nonempty (A ≅ thin K S) := by
  have nz : ∃ i, ∃ v : A.V i, v ≠ 0 := by
    by_contra n
    push Not at n
    exact h.1 ((OppRep.zero_iff A).mpr n)
  obtain ⟨i, v, hv⟩ := nz
  obtain ⟨S, x, f, ne, hx, hf, one⟩ := Line.splits o A i v hv
  exact ⟨S, retract_iso h (thin_nonzero ne) hx.hom hf.hom (split_thin hx hf one)⟩

theorem line_finite (K : Type) [Field K] (o : List Bool) : Finite (Classes K (Line o)) := by
  have code (c : Classes K (Line o)) :
      ∃ S : Set (Line o), Nonempty (readDiagram c.out.val ≅ thin K S) :=
    line_classify o _ ((read_indec _).mp c.out.property.2)
  choose S iso using code
  refine Finite.of_injective S fun c d e => ?_
  obtain ⟨u⟩ := iso c
  obtain ⟨w⟩ := iso d
  rw [← Quotient.out_eq c, ← Quotient.out_eq d]
  refine Quotient.sound ?_
  let t : readDiagram c.out.val ≅ readDiagram d.out.val :=
    u ≪≫ eqToIso (congrArg (thin K) e) ≪≫ w.symm
  exact ⟨(quiverEquivalence K (Line o)).functor.preimageIso t⟩

#print axioms line_classify
#print axioms line_finite
end
end ToposProof.Representations
