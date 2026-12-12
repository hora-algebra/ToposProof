import GR.ScalarDescent

/-!
# Transporting a vector field locally

The pullback section is defined by inverse tangent maps. It is the
unique related field. On inclusions of opens this is restriction of
each smooth component.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {f : Morph X Y}
namespace Etale

def field (e : Etale f) (v : VectorField Y) : VectorField X where
  sectionMap := {
    app x := ((e.tangent x).symm (v.value (f.app x))).val
    natural {A B} φ x := by
      apply e.eq_of_fibre (A:=B)
      · exact ((T.projection X).natural φ _).symm.trans
          ((congrArg (X.map φ) ((e.tangent x).symm _).property).trans
            ((e.tangent _).symm _).property.symm)
      · have h {C : Stage} (y : X.obj C) :
            f.app ((e.tangent y).symm (v.value (f.app y))).val =
              v.sectionMap.app (f.app y) :=
          congrArg Subtype.val (e.inverse _)
        change f.app (X.map φ.tangent _) = _
        rw [← f.natural,h,h,← f.natural]
        exact v.sectionMap.natural φ _ }
  foot x := ((e.tangent x).symm _).property

theorem field_related (e : Etale f) (v : VectorField Y) : (e.field v).Related v f :=
  fun x => congrArg Subtype.val (e.inverse (x:=x) (v.value _))

theorem field_unique (e : Etale f) {v : VectorField Y} {w : VectorField X}
    (h : w.Related v f) : w = e.field v := by
  apply VectorField.ext
  intro A x
  exact e.eq_of_fibre (A:=A) ((w.foot x).trans ((e.field v).foot _).symm)
    ((h x).trans (e.field_related v x).symm)

end Etale

namespace FieldKind

def vector : FieldKind where
  obj := VectorField
  pull _ _ _ e := Etale.field e
  identity _ v := (Etale.field_unique _ (w:=v) (v:=v) (fun _ => rfl)).symm
  compose _ _ _ f g e k v := by
    apply Etale.field_unique
    intro A x
    exact (congrArg g.app (Etale.field_related e (Etale.field k v) x)).trans
      (Etale.field_related k v (f.app x))

theorem cut_vector {I : Type} [Fintype I] {U V : Domain I} (s : V.carrier ⊆ U.carrier)
    (v : VectorField (openSpace U)) (i : I) :
    VectorField.components V (vector.cut s v) i =
      cutScalar s (VectorField.components U v i) := by
  apply Subtype.ext
  funext A x
  exact congrArg (fun t : Pt U A.tangent => (t.val i).snd)
    (Etale.field_related (include_etale s) v x)

theorem glues_vector : vector.Glues := by
  intro I _ U V sub mem z h
  exact vector.glue_components VectorField.components
    (fun s a i => cut_vector s a i) V sub mem z h

end FieldKind
end GR.Synthetic
