import GR.SheafTuples
import GR.TensorDescent

/-!
# Natural functions on tuples of paths in the sheaf

The finite linearity identities can be tested on all formal probes
and arbitrary finite fans over them. The local isomorphism from the
original tuple object ensures that values there determine the map,
including at plots that have no single-chart representative.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Fan GR.Smooth
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {K : Type}

abbrev FunctionOn (X : Space.{u}) := Morph (complete X) R
abbrev OnPaths (X : Space.{u}) (K : Type) := Morph (based (complete X) K) R

def functionOf (a : Scalar X) : FunctionOn X :=
  extend line_sheaf ((sample Line).comp (scalarMaps _ a))

theorem function_value (a : Scalar X) (x : X.obj A) :
    (functionOf a).app ((unitMap X).app x) = constants A (a.val A x) :=
  extend_value _ _ _

def coefficient (F : OnPaths X K) (W : Test) (z : PathTuple X K W.alg) : W.alg.ring :=
  read W (Arrow.id _) (F.app ((tupleUnit X K).app z))

theorem coefficient_map (F : OnPaths X K) (W P : Test) (φ : Arrow W.alg P.alg)
    (z : PathTuple X K W.alg) :
    φ.hom (coefficient F W z) = coefficient F P (z.change φ) := by
  let G := F.comp (tupleUnit X K)
  exact ((G.app z).natural W P (Arrow.id _) φ).trans
    (congrArg (fun b : Sample Line P.alg => b.val P (Arrow.id _)) (G.natural φ z))

theorem coefficient_ext [Fintype K] {F G : OnPaths X K}
    (h : ∀ (W : Test) (z : PathTuple X K W.alg), coefficient F W z = coefficient G W z) :
    F = G := by
  apply (tuple_local X K).ext line_sheaf
  apply Morph.ext
  intro A z
  apply Sample.ext
  intro W φ
  have e : R.map φ ((F.comp (tupleUnit X K)).app z) =
      R.map φ ((G.comp (tupleUnit X K)).app z) := by
    rw [(F.comp _).natural,(G.comp _).natural]
    exact (exactRing W).symm.injective (h W (z.change φ))
  exact congrArg (fun a : Sample Line W.alg => a.val W (Arrow.id _)) e

variable [Fintype K] [DecidableEq K]

def LinearOnTests (F : OnPaths X K) : Prop :=
  ∀ (W : Test) {L : Type} [Fintype L] (h : Preserves X (Fan.diagram W.alg L))
    (x : X.obj W.alg) (c : K → L → W.alg.ring) (v : K → L → TangentAt X x),
    coefficient F W (.of x (fun k => combine h (c k) (v k))) =
      ∑ i : K → L, (∏ k, c k (i k)) * coefficient F W (.of x (fun k => v k (i k)))

abbrev Covariant (X : Space.{u}) (K : Type) [Fintype K] [DecidableEq K] :=
  {F : OnPaths X K // LinearOnTests F}

def pathFunction (a : Scalar (tuples X K)) : OnPaths X K :=
  (tuple_local X K).extend line_sheaf ((sample Line).comp (scalarMaps _ a))

omit [DecidableEq K] in
theorem pathFunction_value (a : Scalar (tuples X K)) (z : PathTuple X K A) :
    (pathFunction a).app ((tupleUnit X K).app z) = constants A (a.val A z) :=
  (tuple_local X K).extend_app line_sheaf _ _

omit [DecidableEq K] in
theorem pathFunction_read (a : Scalar (tuples X K)) (W : Test) (z : PathTuple X K W.alg) :
    coefficient (pathFunction a) W z = a.val W.alg z :=
  congrArg (read W (Arrow.id _)) (pathFunction_value a z)

def tensorOf (a : Tensor X K) : Covariant X K :=
  ⟨pathFunction a.val,by
    intro W L _ h x c v
    simp only [pathFunction_read]
    exact a.property h x c v⟩

theorem tensorOf_read (a : Tensor X K) (W : Test) (z : PathTuple X K W.alg) :
    coefficient (tensorOf a).val W z = a.val.val W.alg z :=
  pathFunction_read a.val _ _

end GR.Synthetic.Formal
