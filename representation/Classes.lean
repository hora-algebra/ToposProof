import representation.Comparison

/-! A Type 1 quotient by external isomorphism. The vertexwise
finite-dimensional condition belongs to the comparison, not the field
and module axioms. -/
namespace ToposProof.Representations.Parallel
open CategoryTheory
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q]

abbrev FiniteIndecomposable (K Q : Type) [Field K] [Quiver.{0} Q] :=
  { X : Internal K (pathSite Q) // VertexFinite (readDiagram X) ∧ Indecomposable X }

def byIso (K Q : Type) [Field K] [Quiver.{0} Q] : Setoid (FiniteIndecomposable K Q) where
  r X Y := Nonempty (X.val ≅ Y.val)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨d⟩ => ⟨d.symm⟩,
    fun ⟨d⟩ ⟨e⟩ => ⟨d ≪≫ e⟩⟩

abbrev Classes (K Q : Type) [Field K] [Quiver.{0} Q] := Quotient (byIso K Q)

def realizeFinite (A : OppRep K Q) (h : VertexFinite A) (e : Indecomposable A) :
    FiniteIndecomposable K Q := by
  refine ⟨realize A, ?_, (realize_indec _).mp e⟩
  intro i
  let d := (quiverEquivalence K Q).counitIso.app A
  have : Module.Finite K (((𝟭 (OppRep K Q)).obj A).V i) := h i
  apply Module.Finite.of_surjective (d.inv.app i)
  exact fun x => ⟨d.hom.app i x, OppRep.Hom.at_eq d.hom_inv_id i x⟩

def singleClass (K : Type) [Field K] (s : Shape) : Classes K (Vertex Unit) :=
  Quotient.mk _ (realizeFinite (standard K s) (standard_finite _ _) (standard_indec _ _))

theorem single_bijective (K : Type) [Field K] : Function.Bijective (singleClass K) := by
  constructor
  · intro s t h
    have d : Nonempty (realize (standard K s) ≅ realize (standard K t)) := Quotient.exact h
    obtain ⟨k⟩ := (diagram_iso _ _).mp d
    exact standard_unique (((quiverEquivalence K _).counitIso.app _).symm ≪≫ k)
  · intro c
    obtain ⟨X, rfl⟩ := Quotient.exists_rep c
    obtain ⟨s, ⟨d⟩, _⟩ := (model_single _).mp X.property.2
    exact ⟨s, Quotient.sound (show Nonempty (_ ≅ X.val) from ⟨d.symm⟩)⟩

def three : Shape ≃ Fin 3 where
  toFun
    | .left => 0
    | .right => 1
    | .both => 2
  invFun
    | 0 => .left
    | 1 => .right
    | 2 => .both
  left_inv := by rintro (_|_|_) <;> rfl
  right_inv := by decide

def classCount (K : Type) [Field K] : Classes K (Vertex Unit) ≃ Fin 3 :=
  (Equiv.ofBijective _ (single_bijective K)).symm.trans three

def parallelClass (a : K) : Classes K (Vertex Bool) :=
  Quotient.mk _ (realizeFinite (pencil a) (pencil_finite a) (pencil_indec a))

theorem parallel_injective : Function.Injective (parallelClass (K := K)) :=
  fun a b h => (model_parallel a b).2.mp (Quotient.exact h)

theorem finite_and_infinite :
    Nat.card (Classes ℂ (Vertex Unit)) = 3 ∧ Infinite (Classes ℂ (Vertex Bool)) := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact ⟨(Nat.card_congr (classCount ℂ)).trans (Nat.card_fin 3),
    Infinite.of_injective _ parallel_injective⟩

#print axioms finite_and_infinite
end
end ToposProof.Representations.Parallel
