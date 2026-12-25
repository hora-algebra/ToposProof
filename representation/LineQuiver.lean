import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Data.Fintype.Option

/-! Finite connected quivers in which every vertex meets at most two edge
ends. A list of orientations gives a line. One further edge between the two
ends closes it into a cycle, including the loop and a pair of parallel edges.

`Line o` has one more vertex than `o` has entries. The entry `true` at the
head means an edge from the new vertex into the rest, `false` an edge out of
the rest into the new vertex. -/
namespace ToposProof.Representations

def Line : List Bool → Type
  | [] => Unit
  | _ :: o => Option (Line o)

namespace Line

def head : (o : List Bool) → Line o
  | [] => ()
  | _ :: _ => none

def last : (o : List Bool) → Line o
  | [] => ()
  | _ :: o => some (last o)

def Edge : (o : List Bool) → Line o → Line o → Type
  | [], _, _ => Empty
  | _ :: o, some i, some j => Edge o i j
  | b :: o, none, some j => PLift (b = true ∧ j = head o)
  | b :: o, some i, none => PLift (b = false ∧ i = head o)
  | _ :: _, none, none => Empty

instance quiver (o : List Bool) : Quiver.{0} (Line o) := ⟨Edge o⟩

@[instance_reducible] def fintype : (o : List Bool) → Fintype (Line o)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: o => letI := fintype o; inferInstanceAs (Fintype (Option (Line o)))

instance (o : List Bool) : Fintype (Line o) := fintype o

@[instance_reducible] def decEq : (o : List Bool) → DecidableEq (Line o)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: o => letI := decEq o; inferInstanceAs (DecidableEq (Option (Line o)))

instance (o : List Bool) : DecidableEq (Line o) := decEq o

end Line

/-- The vertices of a line with one additional edge. For `c = true` the edge
runs from the last vertex to the head, otherwise from the head to the last. -/
def Cycle (_c : Bool) (o : List Bool) : Type := Line o

namespace Cycle

instance (c : Bool) (o : List Bool) : Fintype (Cycle c o) := inferInstanceAs (Fintype (Line o))
instance (c : Bool) (o : List Bool) : DecidableEq (Cycle c o) :=
  inferInstanceAs (DecidableEq (Line o))

def Closing (c : Bool) (o : List Bool) (i j : Line o) : Prop :=
  if c then i = Line.last o ∧ j = Line.head o else i = Line.head o ∧ j = Line.last o

def Edge (c : Bool) (o : List Bool) (i j : Line o) : Type :=
  Line.Edge o i j ⊕ PLift (Closing c o i j)

instance quiver (c : Bool) (o : List Bool) : Quiver.{0} (Cycle c o) := ⟨Edge c o⟩

end Cycle
end ToposProof.Representations
