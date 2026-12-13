import representation.LineFailure
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Prod

/-! A quiver with two vertices and a family of parallel arrows. The names
source and target refer to the represented diagram, so edges run backwards. -/
namespace ToposProof.Representations.Parallel
noncomputable section
inductive Vertex (I : Type) where
  | source | target

open Vertex

inductive Edge (I : Type) : Vertex I → Vertex I → Type where
  | edge (i : I) : Edge I target source

instance (I : Type) : Quiver.{0} (Vertex I) := ⟨Edge I⟩

variable {I K : Type} [Field K] {X Y U V : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

abbrev edge (i : I) : (target : Vertex I) ⟶ source := Edge.edge i

def diagram (F : I → X →ₗ[K] Y) : OppRep K (Vertex I) where
  V i := match i with
    | source => X
    | target => Y
  group i := by cases i <;> simp only <;> infer_instance
  action i := by cases i <;> simp only <;> infer_instance
  arrow := by
    intro i j a
    cases a with
    | edge k => exact F k

def square (F : I → X →ₗ[K] Y) (G : I → U →ₗ[K] V)
    (s : X →ₗ[K] U) (t : Y →ₗ[K] V)
    (h : ∀ i x, t (F i x) = G i (s x)) :
    OppRep.Hom (diagram F) (diagram G) where
  app i := by
    cases i with
    | source => exact s
    | target => exact t
  commute := by
    intro i j a x
    cases a with
    | edge k => exact h k x

-- A positive test on an actual arrow, with a nonzero kernel and image.
def keepFirst (K : Type) [Field K] : (K × K) →ₗ[K] (K × K) :=
  (LinearMap.fst K K K).prod 0

abbrev planeArrow (K : Type) [Field K] :=
  fun _ : Unit => (LinearMap.id : (K × K) →ₗ[K] (K × K))

def planeProjection (K : Type) [Field K] : OppRep.Hom
    (diagram (planeArrow K)) (diagram (planeArrow K)) :=
  square _ _ (keepFirst K) (keepFirst K) fun _ _ => rfl

theorem idem (K : Type) [Field K] (i : Vertex Unit)
    (x : (diagram (planeArrow K)).V i) :
    (planeProjection K).app i ((planeProjection K).app i x) = (planeProjection K).app i x := by
  cases i <;> rfl

theorem plane_split :
    (planeProjection ℂ).transform.HasSplit (idem ℂ) :=
  OppRep.path_split _ _

-- There is no natural projection on (K → K) that vanishes on the source
-- and fixes every element of the target. The subdiagram is (0 → K).
abbrev lineArrow (K : Type) [Field K] :=
  fun _ : Unit => (LinearMap.id : K →ₗ[K] K)

theorem jumping_subspace (K : Type) [Field K]
    (p : OppRep.Hom (diagram (lineArrow K)) (diagram (lineArrow K)))
    (zero : ∀ x : K, p.app source x = (0 : K))
    (fix : ∀ x : K, p.app target x = x) : False := by
  have commute : p.app target (1 : K) = p.app source (1 : K) :=
    p.commute (edge ()) (1 : K)
  exact (one_ne_zero (α := K)) ((fix 1).symm.trans (commute.trans (zero 1)))

-- A negative test with the same presheaf convention.
theorem line_failure :
    ¬ ToposProof.Base.Holds (ToposProof.Model.eval Scalar.reducible
      (Scalar.ops ℂ (pathSite (Vertex Unit)))) :=
  Scalar.no_reducibility ℂ (edge ())

#print axioms plane_split
#print axioms jumping_subspace
#print axioms line_failure
end
end ToposProof.Representations.Parallel
