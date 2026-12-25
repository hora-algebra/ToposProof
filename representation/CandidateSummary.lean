import representation.LoopCandidate
import representation.MatrixCodes

/-! The candidate for finite type, tested on small quivers over every field.

It agrees with finiteness of the external type on every line, in particular on
one arrow and on the four orientations of three vertices in a row, and on the
loop. It differs for two parallel edges, and more generally on every cycle
whose edges do not all point the same way around. -/
namespace ToposProof.Representations
open CategoryTheory
open Parallel (Classes Vertex)
noncomputable section
variable (K : Type) [Field K]

theorem candidate_iff {C : Small.{0}} : InternallyFiniteType K C ↔ BoundedClasses K C :=
  internallyFiniteType_iff

/-- With at most one path between two vertices, finite type implies the candidate. -/
theorem candidate_tree {Q : Type} [Quiver.{0} Q] [∀ i j : Q, Subsingleton (Quiver.Path i j)]
    (h : Finite (Classes K Q)) : InternallyFiniteType K (pathSite Q) :=
  (candidate_iff K).mpr tree_bounded

theorem candidate_line (o : List Bool) :
    InternallyFiniteType K (pathSite (Line o)) ∧ Finite (Classes K (Line o)) :=
  ⟨(candidate_iff K).mpr (line_agrees K o).1, line_finite K o⟩

theorem candidate_arrow :
    InternallyFiniteType K (pathSite (Line [true])) ∧ Finite (Classes K (Line [true])) :=
  candidate_line K _

/-- All orientations of three vertices in a row. -/
theorem candidate_three (a b : Bool) :
    InternallyFiniteType K (pathSite (Line [a, b])) ∧ Finite (Classes K (Line [a, b])) :=
  candidate_line K _

theorem candidate_loop :
    ¬ InternallyFiniteType K (pathSite (Cycle true [])) ∧
      ¬ Finite (Classes K (Cycle true [])) :=
  ⟨fun h => (loop_agrees K).1 ((candidate_iff K).mp h),
    not_finite_iff_infinite.mpr (loop_agrees K).2⟩

/-- Two parallel edges are a counterexample to the equivalence of the
candidate with finite type. -/
theorem candidate_parallel :
    InternallyFiniteType K (pathSite (Vertex Bool)) ∧ ¬ Finite (Classes K (Vertex Bool)) :=
  ⟨(candidate_iff K).mpr (parallel_bounded K), (parallel_disagrees K).2⟩

/-- On a cycle the candidate depends on the orientation, the type does not. -/
theorem candidate_cycle (c : Bool) (o : List Bool) :
    (InternallyFiniteType K (pathSite (Cycle c o)) ↔ ∃ b ∈ o, b ≠ c) ∧
      ¬ Finite (Classes K (Cycle c o)) :=
  ⟨(candidate_iff K).trans (cycle_bounded_iff K c o),
    not_finite_iff_infinite.mpr (cycle_infinite K c o)⟩

/-- A nontrivial closed path excludes the candidate. -/
theorem candidate_closed {Q : Type} [Quiver.{0} Q] {i : Q} (p : Quiver.Path i i)
    (h : 0 < p.length) : ¬ InternallyFiniteType K (pathSite Q) :=
  fun f => closed_unbounded K p h ((candidate_iff K).mp f)

#print axioms candidate_tree
#print axioms candidate_line
#print axioms candidate_loop
#print axioms candidate_parallel
#print axioms candidate_cycle
end
end ToposProof.Representations
