import representation.FreeFormula
import representation.IsoFormula
import representation.LineFinite
import representation.Monodromy
import representation.ValenceTwo

/-! A criterion on the presheaf topos of a quiver, compared with finite
representation type.

The criterion says that a vector space which internally has a basis with `n`
elements is globally isomorphic to the constant space `Kⁿ`. The formula has an
existential quantifier over bases. Its validity gives a basis at every stage,
while the conclusion asks for one global isomorphism. The criterion mentions
neither indecomposable objects nor a list of quivers.

For a quiver with finitely many edges it holds exactly when the underlying
graph is a forest. Finite representation type implies it. The converse holds
for finite connected quivers with at most two edge ends at each vertex: a line
satisfies both conditions and a cycle neither, over every field. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits Relation Presheaf Base Model Parallel
noncomputable section
variable {K P Q : Type} [Field K] [Quiver.{0} P] [Quiver.{0} Q]

/-- Every internally finite free space of rank `n` is globally isomorphic to
the constant space `Kⁿ`. -/
def LocalToGlobal (K Q : Type) [Field K] [Quiver.{0} Q] : Prop :=
  ∀ (n : ℕ) (A : Linear K (pathSite Q)),
    Holds (eval (FiniteSyntax.finiteFree n) A.symbols.ops) →
      Nonempty (A ≅ Linear.constant (pathSite Q) K (Fin n → K))

/-- The formula describes the locally constant spaces of rank `n`. -/
theorem finiteFree_locallyConstant {C : Small.{0}} (A : Linear K C) (n : ℕ) :
    Holds (eval (FiniteSyntax.finiteFree n) A.symbols.ops) ↔ A.LocallyConstant n :=
  (A.finiteFree_iff_rank n).trans
    ⟨fun h => ⟨fun i => (h.1 i).1, fun i => (h.1 i).2, fun u => h.2 _ _ u⟩,
      fun h => ⟨fun i => ⟨h.finite i, h.rank i⟩, fun _ _ u => h.bijective u⟩⟩

theorem localToGlobal_iff_constant : LocalToGlobal K Q ↔
    ∀ (n : ℕ) (A : Linear K (pathSite Q)), A.LocallyConstant n →
      Nonempty (A ≅ Linear.constant (pathSite Q) K (Fin n → K)) :=
  forall_congr' fun n => forall_congr' fun A => by rw [finiteFree_locallyConstant]

/-- The same criterion in terms of the internal isomorphism formula. Between
two internally finite free spaces, internal existence of an isomorphism
implies global existence. -/
theorem localToGlobal_iff_isomorphic : LocalToGlobal K Q ↔
    ∀ (n : ℕ) (A B : Linear K (pathSite Q)),
      Holds (eval (FiniteSyntax.finiteFree n) A.symbols.ops) →
      Holds (eval (FiniteSyntax.finiteFree n) B.symbols.ops) →
      Holds (eval FiniteSyntax.isomorphic (isoEnv A B)) → Nonempty (A ≅ B) := by
  constructor
  · intro h n A B hA hB _
    obtain ⟨d⟩ := h n A hA
    obtain ⟨e⟩ := h n B hB
    exact ⟨d ≪≫ e.symm⟩
  · intro h n A hA
    exact h n A _ hA ((Linear.finiteFree_iff_constant _ n).mpr (.refl _))
      ((iso_formula _ _).mpr ((A.finiteFree_iff_constant n).mp hA))

/-! ## Forests -/

theorem Forest.localToGlobal [Finite (Σ i j : Q, i ⟶ j)] (f : Forest Q) :
    LocalToGlobal K Q :=
  localToGlobal_iff_constant.mpr fun _ A h => forest_constant f A h

theorem LocalToGlobal.forest (h : LocalToGlobal K Q) : Forest Q := by
  intro i j a p
  obtain ⟨A, hA, n⟩ := edge_monodromy K a p
  exact n (localToGlobal_iff_constant.mp h 2 A hA)

/-- The criterion characterizes forests among quivers with finitely many edges. -/
theorem localToGlobal_iff_forest (K : Type) [Field K] [Finite (Σ i j : Q, i ⟶ j)] :
    LocalToGlobal K Q ↔ Forest Q :=
  ⟨LocalToGlobal.forest, Forest.localToGlobal⟩

theorem forest_of_finiteType (h : Finite (Classes K Q)) : Forest Q :=
  fun a p => (edge_infinite K a p).not_finite h

/-- Finite representation type implies the criterion for every quiver with
finitely many edges, connected or not. -/
theorem localToGlobal_of_finiteType [Finite (Σ i j : Q, i ⟶ j)]
    (h : Finite (Classes K Q)) : LocalToGlobal K Q :=
  Forest.localToGlobal (forest_of_finiteType h)

/-! ## Lines and cycles -/

theorem line_localToGlobal (K : Type) [Field K] (o : List Bool) : LocalToGlobal K (Line o) :=
  localToGlobal_iff_constant.mpr fun _ A h => line_constant o A h

theorem cycle_not_localToGlobal (K : Type) [Field K] (c : Bool) (o : List Bool) :
    ¬ LocalToGlobal K (Cycle c o) := fun h =>
  (cycle_monodromy K c o).2 (localToGlobal_iff_constant.mp h 2 _ (cycle_monodromy K c o).1)

/-- On a cycle, a space of rank two has a basis and an isomorphism with `K²`
in the internal language, but no global isomorphism with `K²`. -/
theorem cycle_internal_global (K : Type) [Field K] (c : Bool) (o : List Bool) :
    ∃ A : Linear K (pathSite (Cycle c o)),
      Holds (eval (FiniteSyntax.finiteFree 2) A.symbols.ops) ∧
      Holds (eval FiniteSyntax.isomorphic
        (isoEnv A (Linear.constant (pathSite (Cycle c o)) K (Fin 2 → K)))) ∧
      ¬ Nonempty (A ≅ Linear.constant (pathSite (Cycle c o)) K (Fin 2 → K)) := by
  obtain ⟨h, n⟩ := cycle_monodromy K c o
  have f := (finiteFree_locallyConstant _ 2).mpr h
  exact ⟨_, f, (iso_formula _ _).mpr ((Linear.finiteFree_iff_constant _ 2).mp f), n⟩

/-- Lines and cycles with every choice of orientations. -/
inductive ValenceTwoShape
  | line (o : List Bool)
  | cycle (c : Bool) (o : List Bool)

namespace ValenceTwoShape

def Vertices : ValenceTwoShape → Type
  | line o => Line o
  | cycle c o => Cycle c o

instance quiver : (s : ValenceTwoShape) → Quiver.{0} s.Vertices
  | line o => Line.quiver o
  | cycle c o => Cycle.quiver c o

theorem localToGlobal_of_finite (K : Type) [Field K] : (s : ValenceTwoShape) →
    Finite (Classes K s.Vertices) → LocalToGlobal K s.Vertices
  | line o, _ => line_localToGlobal K o
  | cycle c o, h => ((cycle_infinite K c o).not_finite h).elim

theorem finite_of_localToGlobal (K : Type) [Field K] : (s : ValenceTwoShape) →
    LocalToGlobal K s.Vertices → Finite (Classes K s.Vertices)
  | line o, _ => line_finite K o
  | cycle c o, h => (cycle_not_localToGlobal K c o h).elim

/-- Finite representation type and the criterion agree on every line and cycle. -/
theorem finiteType_iff_localToGlobal (K : Type) [Field K] (s : ValenceTwoShape) :
    Finite (Classes K s.Vertices) ↔ LocalToGlobal K s.Vertices :=
  ⟨localToGlobal_of_finite K s, finite_of_localToGlobal K s⟩

end ValenceTwoShape

/-! ## Transport along an isomorphism of quivers -/

def QuiverIso.symm (f : QuiverIso P Q) : QuiverIso Q P where
  vertex := f.vertex.symm
  edge i j := ((f.edge (f.vertex.symm i) (f.vertex.symm j)).trans
    (Equiv.cast (by rw [f.vertex.apply_symm_apply, f.vertex.apply_symm_apply]))).symm

namespace OppRep
variable (f : QuiverIso P Q)

/-- Restriction of diagrams along an isomorphism of quivers. -/
def along : OppRep K Q ⥤ OppRep K P where
  obj R := {
    V := fun i => R.V (f.vertex i)
    group := fun i => R.group (f.vertex i)
    action := fun i => R.action (f.vertex i)
    arrow := fun {i j} a => R.arrow (f.edge i j a) }
  map g := ⟨fun i => g.app (f.vertex i), fun {i j} a x => g.commute (f.edge i j a) x⟩
  map_id _ := Hom.ext fun _ _ => rfl
  map_comp _ _ := Hom.ext fun _ _ => rfl

/-- A family indexed by the vertices of `Q` from one indexed by those of `P`. -/
theorem spread {F : Q → Type} (g : ∀ i, F (f.vertex i)) :
    ∃ h : ∀ j, F j, ∀ i, h (f.vertex i) = g i :=
  ⟨Equiv.piCongrLeft F f.vertex g, Equiv.piCongrLeft_apply_apply F f.vertex g⟩

theorem along_full {A B : OppRep K Q} (g : (along f).obj A ⟶ (along f).obj B) :
    ∃ h : A ⟶ B, (along f).map h = g := by
  obtain ⟨h, e⟩ := spread f (F := fun i => A.V i →ₗ[K] B.V i) g.app
  refine ⟨⟨h, fun {i j} a x => ?_⟩, Hom.ext fun i x => LinearMap.congr_fun (e i) x⟩
  obtain ⟨i, rfl⟩ := f.vertex.surjective i
  obtain ⟨j, rfl⟩ := f.vertex.surjective j
  obtain ⟨a, rfl⟩ := (f.edge i j).surjective a
  rw [e, e]
  exact g.commute a x

theorem along_faithful {A B : OppRep K Q} {g h : A ⟶ B}
    (e : (along f).map g = (along f).map h) : g = h := by
  refine Hom.ext fun i x => ?_
  obtain ⟨i, rfl⟩ := f.vertex.surjective i
  exact congrArg (fun k : (along f).obj A ⟶ (along f).obj B => k.app i x) e

instance : (along (K := K) f).Full := ⟨along_full f⟩
instance : (along (K := K) f).Faithful := ⟨along_faithful f⟩

theorem along_indec {A : OppRep K Q} (h : Indecomposable A) :
    Indecomposable ((along f).obj A) := by
  obtain ⟨n, h⟩ := indecomposable_iff.mp h
  refine indecomposable_iff.mpr ⟨fun z => n ((zero_iff _).mpr fun i x => ?_), fun g e => ?_⟩
  · obtain ⟨i, rfl⟩ := f.vertex.surjective i
    exact (zero_iff _).mp z i x
  · obtain ⟨g, rfl⟩ := along_full f g
    rw [← Functor.map_comp] at e
    rcases h g (along_faithful f e) with rfl | rfl
    · exact .inl (Hom.ext fun _ _ => rfl)
    · exact .inr ((along f).map_id A)

end OppRep

theorem QuiverIso.finite_classes (f : QuiverIso P Q) (h : Finite (Classes K P)) :
    Finite (Classes K Q) := by
  let c (x : Classes K Q) : Classes K P := Quotient.mk _ (realizeFinite
    ((OppRep.along f).obj (readDiagram x.out.val)) (fun i => x.out.property.1 (f.vertex i))
    (OppRep.along_indec f ((read_indec _).mp x.out.property.2)))
  refine Finite.of_injective c fun x y e => ?_
  obtain ⟨k⟩ := (diagram_iso _ _).mp (Quotient.exact e)
  let d := ((quiverEquivalence K P).counitIso.app _).symm ≪≫ k
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact Quotient.sound
    ⟨(quiverEquivalence K Q).functor.preimageIso ((OppRep.along f).preimageIso d)⟩

theorem QuiverIso.localToGlobal (f : QuiverIso P Q) (h : LocalToGlobal K P) :
    LocalToGlobal K Q := by
  refine localToGlobal_iff_constant.mpr fun n A hA => (constant_iff A _).mpr ?_
  let S : OppRep K P := (OppRep.along f).obj (onEdges A)
  obtain ⟨e, he⟩ := (constant_iff S.object _).mp (localToGlobal_iff_constant.mp h n S.object
    (OppRep.object_locallyConstant (fun i => hA.frame (f.vertex i))
      fun {i j} a => hA.bijective (Quiver.Hom.toPath (f.edge i j a))))
  obtain ⟨g, hg⟩ := OppRep.spread f (F := fun i => A.space.obj i ≃ₗ[K] (Fin n → K)) e
  refine ⟨g, fun {i j} a x => ?_⟩
  obtain ⟨i, rfl⟩ := f.vertex.surjective i
  obtain ⟨j, rfl⟩ := f.vertex.surjective j
  obtain ⟨a, rfl⟩ := (f.edge i j).surjective a
  rw [hg, hg]
  exact (congrArg (e i) (oneEdge K P S a x).symm).trans (he a x)

theorem QuiverIso.finite_iff (K : Type) [Field K] (f : QuiverIso P Q) :
    Finite (Classes K P) ↔ Finite (Classes K Q) := ⟨f.finite_classes, f.symm.finite_classes⟩

theorem QuiverIso.localToGlobal_iff (K : Type) [Field K] (f : QuiverIso P Q) :
    LocalToGlobal K P ↔ LocalToGlobal K Q := ⟨f.localToGlobal, f.symm.localToGlobal⟩

/-! ## Finite connected quivers with at most two edge ends at each vertex -/

theorem ValenceTwo.shape (h : ValenceTwo Q) :
    ∃ s : ValenceTwoShape, Nonempty (QuiverIso s.Vertices Q) := by
  rcases h.classify with ⟨o, e⟩ | ⟨c, o, e⟩
  · exact ⟨.line o, e⟩
  · exact ⟨.cycle c o, e⟩

/-- For every finite connected quiver with at most two edge ends at each
vertex and every field, finite representation type is equivalent to the
criterion on the presheaf topos. -/
theorem ValenceTwo.finiteType_iff_localToGlobal (K : Type) [Field K] (h : ValenceTwo Q) :
    Finite (Classes K Q) ↔ LocalToGlobal K Q := by
  obtain ⟨s, ⟨f⟩⟩ := h.shape
  rw [← f.finite_iff K, ← f.localToGlobal_iff K]
  exact s.finiteType_iff_localToGlobal K

#print axioms localToGlobal_iff_isomorphic
#print axioms localToGlobal_iff_forest
#print axioms localToGlobal_of_finiteType
#print axioms cycle_internal_global
#print axioms ValenceTwoShape.finiteType_iff_localToGlobal
#print axioms ValenceTwo.finiteType_iff_localToGlobal
end
end ToposProof.Representations
