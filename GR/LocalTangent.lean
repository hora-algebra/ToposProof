import GR.SheafComparison

/-!
# Sheafification commutes with the internal tangent construction

The crucial step is that an open cover of a dual test can be taken
over a cover of its base. After passage to the associated sheaf the
tangent object is the internal function object out of Delta.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v w
variable {A B : Stage} {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

theorem dual_map (φ : Arrow A B) : dual.map φ = φ.tangent := by
  apply Arrow.ext
  intro x
  change (dual.map φ).hom x = φ.tangent.hom x
  erw [Arrow.tangent_apply]
  exact TrivSqZeroExt.ext (dual.base_map φ x) (dual.slope_map φ x (show dual.Slot from ()))

theorem tangent_cut (W : Test) {V : Smooth.Domain W.dim}
    (i : V.carrier ⊆ W.dom.carrier) : W.tangent.res i = (W.res i).tangent :=
  dual_map _

theorem LocalIso.tangent {f : Morph X Y} (h : LocalIso f) : LocalIso (T.map f) := by
  constructor
  · intro A y W φ p
    obtain ⟨V,i,m,x,hx⟩ := h.onto y W.tangent φ.tangent p
    refine ⟨V,i,m,x,?_⟩
    change f.app x = Y.map ((W.res i).comp φ).tangent y
    erw [Arrow.tangent_comp,← tangent_cut]
    exact hx
  · intro A x y e W φ p
    obtain ⟨V,i,m,u⟩ := h.reflect (x:=x) (y:=y) e W.tangent φ.tangent p
    refine ⟨V,i,m,?_⟩
    change X.map ((W.res i).comp φ).tangent x = X.map ((W.res i).comp φ).tangent y
    erw [Arrow.tangent_comp,← tangent_cut]
    exact u

theorem local_inv (i : Iso X Y) : LocalIso i.inv where
  onto {_} x _ φ := local_of_mem ⟨i.component _ (X.map φ x),Equiv.symm_apply_apply _ _⟩
  reflect {A} {_ _} e := EqualLocally.of_eq ((i.component A).symm.injective e)

def expIso (X : Space.{u}) (e : Iso Y Z) : Iso (exponential X Y) (exponential X Z) where
  component _ := {
    toFun F := {
      app φ x := e.hom.app (F.app φ x)
      natural φ ψ x := by rw [e.hom.natural,F.natural] }
    invFun F := {
      app φ x := e.inv.app (F.app φ x)
      natural φ ψ x := by rw [e.inv.natural,F.natural] }
    left_inv F := Family.ext fun _ _ _ => Equiv.symm_apply_apply _ _
    right_inv F := Family.ext fun _ _ _ => Equiv.apply_symm_apply _ _ }
  natural _ _ := rfl

def sheafPaths (s : IsSheaf X) : Iso (exponential Delta X) (sampled (T X)) :=
  (expIso Delta (sampleIso s)).trans (paths X)

def pathUnit (X : Space.{u}) : Morph (T X) (exponential Delta (complete X)) :=
  (sheafPaths (complete_sheaf X)).inv.comp
    ((sample (T (complete X))).comp (T.map (unitMap X)))

theorem path_local (X : Space.{u}) : LocalIso (pathUnit X) :=
  (local_inv _).comp ((sample_local _).comp (unit_local X).tangent)

def pathComparison (X : Space.{u}) : Iso (complete (T X)) (exponential Delta (complete X)) :=
  comparison (unit_local _) (path_local X) (complete_sheaf _) (IsSheaf.exp (complete_sheaf X) Delta)

end GR.Synthetic.Formal
