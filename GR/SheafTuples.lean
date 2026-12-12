import GR.LocalFibre
import GR.PathTensor

/-!
# Based paths in the associated sheaf

For a finite set of slots the associated sheaf of path tuples is
canonically the sheaf of internal paths with common value at zero.
This includes pairs used to test the metric and the field equation.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v
variable {A B : Stage} {X : Space.{u}} {Y : Space.{v}}

def origin (A : Stage) : Delta.obj A :=
  ⟨fun _ _ => ⟨0,zero_mul _⟩,fun _ _ _ ψ => Subtype.ext (map_zero ψ.hom)⟩

def atZero (Y : Space.{v}) : Morph (exponential Delta Y) Y where
  app {A} z := z.app (Arrow.id A) (origin A)
  natural {A _} φ z := z.natural (Arrow.id A) φ (origin A)

theorem eval_origin (A : Stage) :
    (Arrow.id A).evaluate ⟨0,zero_mul _⟩ = reduceBase A := by
  apply Arrow.ext
  intro z
  change z.fst + 0*z.snd = z.fst
  rw [zero_mul,add_zero]

theorem path_at_zero (s : IsSheaf Y) (z : Sample (T Y) A) (W : Test) (φ : Arrow A W.alg) :
    Y.map φ ((atZero Y).app ((sheafPaths s).inv.app z)) =
      Y.map (reduceBase W.alg) (z.val W φ) := by
  have e := (sampleIso s).component A |>.apply_symm_apply
    ((Path.decode z).app (Arrow.id A) (origin A))
  refine (congrArg (fun a : Sample Y A => a.val W φ) e).trans ?_
  change Y.map ((Arrow.id W.alg).evaluate ⟨0,zero_mul _⟩) (z.val W φ) = _
  rw [eval_origin]

theorem path_unit_zero (X : Space.{u}) :
    (atZero (complete X)).comp (pathUnit X) = (unitMap X).comp (T.projection X) := by
  apply Morph.ext
  intro A x
  apply ((sampleIso (complete_sheaf X)).component A).injective
  apply Sample.ext
  intro W φ
  refine (path_at_zero (complete_sheaf X) ((sample _).app ((T.map (unitMap X)).app x)) W φ).trans ?_
  exact ((T.projection (complete X)).natural φ ((unitMap X).app x)).symm.trans
    (congrArg ((complete X).map φ) ((unitMap X).natural (reduceBase A) x))

def presheafTuple (X : Space.{u}) (K : Type) :
    Iso (Fibre.space (T.projection X) K) (tuples X K) where
  component _ := {
    toFun t := ⟨t.base,t.leg,t.origin⟩
    invFun t := ⟨t.atPoint,t.paths,t.based⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  natural _ _ := rfl

abbrev based (X : Space.{u}) (K : Type) := Fibre.space (atZero X) K

theorem based_sheaf (s : IsSheaf X) (K : Type) : IsSheaf (based X K) :=
  Fibre.sheaf s (s.exp Delta) _ _

def tupleUnit (X : Space.{u}) (K : Type) : Morph (tuples X K) (based (complete X) K) :=
  (Fibre.map K (unitMap X) (pathUnit X) (path_unit_zero X)).comp (presheafTuple X K).inv

theorem tuple_local (X : Space.{u}) (K : Type) [Fintype K] : LocalIso (tupleUnit X K) :=
  (Fibre.map_local (unit_local X) (path_local X) (path_unit_zero X) K).comp (local_inv _)

def tupleComparison (X : Space.{u}) (K : Type) [Fintype K] :
    Iso (complete (tuples X K)) (based (complete X) K) :=
  comparison (unit_local _) (tuple_local X K) (complete_sheaf _) (based_sheaf (complete_sheaf X) K)

end GR.Synthetic.Formal
