import GR.SyntheticScalar
import GR.TangentSum

/-!
# Covariant tensors on a space of infinitesimal paths

A tensor is a scalar on tuples of paths with a common starting point.
Its multilinearity is tested using the weighted diagonal in the fan of
first-order directions. In particular no reference to a chart or Lie
bracket enters this definition.
-/
noncomputable section
namespace GR.Synthetic
open Fan

universe u v w
variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} {K L : Type}
  {A B C : Stage}

structure PathTuple (X : Space.{u}) (K : Type) (A : Stage) where
  atPoint : X.obj A
  paths : K → X.obj A.tangent
  based (k : K) : X.map (reduceBase A) (paths k) = atPoint

namespace PathTuple

@[ext] theorem ext {z w : PathTuple X K A} (h : z.atPoint = w.atPoint)
    (e : ∀ i, z.paths i = w.paths i) : z = w := by
  cases z
  cases w
  congr
  exact funext e

def vec (z : PathTuple X K A) (k : K) : TangentAt X z.atPoint :=
  ⟨z.paths k,z.based k⟩

def of (x : X.obj A) (v : K → TangentAt X x) : PathTuple X K A :=
  ⟨x,fun i => (v i).val,fun i => (v i).property⟩

theorem of_vec (z : PathTuple X K A) : of z.atPoint z.vec = z := rfl

def change (φ : Arrow A B) (z : PathTuple X K A) : PathTuple X K B where
  atPoint := X.map φ z.atPoint
  paths i := (T X).map φ (z.paths i)
  based i := ((T.projection X).natural φ (z.paths i)).symm.trans
    (congrArg (X.map φ) (z.based i))

def along (f : Morph X Y) (z : PathTuple X K A) : PathTuple Y K A where
  atPoint := f.app z.atPoint
  paths i := f.app (z.paths i)
  based i := (f.natural _ _).trans (congrArg f.app (z.based i))

theorem along_of (f : Morph X Y) (x : X.obj A) (v : K → TangentAt X x) :
    along f (of x v) = of (f.app x) (fun i => push f (v i)) := rfl

end PathTuple

abbrev tuples (X : Space.{u}) (K : Type) : Space.{u} where
  obj := PathTuple X K
  map := PathTuple.change
  identity z := PathTuple.ext (X.identity _) (fun i => (T X).identity (z.paths i))
  composition f g z := PathTuple.ext (X.composition _ _ _)
    (fun i => (T X).composition f g (z.paths i))

def tupleMap (K : Type) (f : Morph X Y) : Morph (tuples X K) (tuples Y K) where
  app := PathTuple.along f
  natural φ z := PathTuple.ext (f.natural _ _) (fun i => f.natural φ.tangent (z.paths i))

def Fans (X : Space.{u}) : Prop := ∀ (A : Stage) (L : Type), Preserves X (Fan.diagram A L)

variable [Fintype K] [DecidableEq K]

/-- Simultaneous finite linear combinations, one in each slot. -/
def Multilinear (s : Scalar (tuples X K)) : Prop :=
  ∀ {A : Stage} {L : Type} [Fintype L] (h : Preserves X (Fan.diagram A L))
    (x : X.obj A) (c : K → L → A.ring) (v : K → L → TangentAt X x),
    s.val A (.of x (fun k => combine h (c k) (v k))) =
      ∑ i : K → L, (∏ k, c k (i k)) * s.val A (.of x (fun k => v k (i k)))

abbrev Tensor (X : Space.{u}) (K : Type) [Fintype K] [DecidableEq K] :=
  {s : Scalar (tuples X K) // Multilinear s}

namespace Tensor
variable (s : Tensor Y K) (f : Morph X Y) (hY : Fans Y)

def pull (hY : Fans Y) (f : Morph X Y) (s : Tensor Y K) : Tensor X K := by
  refine ⟨restrict (tupleMap K f) s.val, ?_⟩
  intro A L _ h x c v
  change s.val.val A (PathTuple.along f (.of x (fun k => combine h (c k) (v k)))) =
    ∑ i : K → L, (∏ k, c k (i k)) * s.val.val A (PathTuple.along f (.of x (fun k => v k (i k))))
  simp only [PathTuple.along_of, Fan.linear h (hY A L) f]
  exact s.property (hY A L) _ c _

theorem pull_comp (hZ : Fans Z) (g : Morph Y Z) (t : Tensor Z K) :
    pull hY f (pull hZ g t) = pull hZ (g.comp f) t := rfl

theorem pull_identity : pull hY (Morph.id Y) s = s := rfl

end Tensor
end GR.Synthetic
