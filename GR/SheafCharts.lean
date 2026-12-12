import GR.SheafYoneda
import GR.LocalInfinitesimal

/-!
# Smooth chart maps in the sheaf model

All maps out of a sheaf chart into any sampled object are determined
by a generic value. In particular the sheaf scalar functions are
exactly the ordinary smooth functions, and maps of charts are exactly
smooth maps modulo equality on the domain.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
universe u
variable {I J : Type} [Fintype I] [Fintype J] {U : Domain I} {V : Domain J}

abbrev chart (U : Domain I) := sampled (openSpace U)
abbrev basic (U : Domain I) : Test := ⟨I,U,[]⟩

theorem gluing_open (U : Domain I) : Gluing (openSpace U) :=
  (gluing_repr _).iso (chartIso U)

theorem chart_sheaf (U : Domain I) : IsSheaf (chart U) := (gluing_open U).sheaf

def chartMaps (U : Domain I) (X : Space.{u}) :
    Morph (openSpace U) X ≃ Morph (chart U) (sampled X) where
  toFun := sampledMap
  invFun f := (sections U X).symm
    ((exactTest X (basic U)).symm (f.app ((sample _).app (genericPoint U))))
  left_inv f := (sections U X).symm_apply_apply f |>.trans rfl
  right_inv f := by
    apply map_ext
    intro W x
    have e := f.natural (classify x.property) ((sample _).app (genericPoint U))
    rw [(sample _).natural,reindex_generic] at e
    refine Eq.trans ?_ e
    apply Sample.ext
    intro P ψ
    have t := (f.app ((sample _).app (genericPoint U))).natural
      (basic U) P (Arrow.id _) (ψ.comp (classify x.property))
    change X.map (classify ((openSpace U).map ψ x).property) _ = _
    have c : classify ((openSpace U).map ψ x).property = ψ.comp (classify x.property) :=
      Arrow.ext fun a => (ψ.natural x.property a).symm
    rw [c]
    exact t

def chartFunctions (U : Domain I) : Morph (chart U) R ≃ Fn U :=
  (chartMaps U Line).symm.trans (smoothScalars U)

theorem full (f : Morph (chart U) (chart V)) : ∃ F : Map U V, sampledMap (realizeMap F) = f := by
  obtain ⟨F,h⟩ := Synthetic.full ((chartMaps U (openSpace V)).symm f)
  exact ⟨F,(congrArg sampledMap h).trans ((chartMaps U (openSpace V)).apply_symm_apply f)⟩

theorem faithful (F G : Map U V) :
    sampledMap (realizeMap F) = sampledMap (realizeMap G) ↔
      ∀ x : Point U, F.atPt x = G.atPt x :=
  ((chartMaps U (openSpace V)).injective.eq_iff).trans (Synthetic.faithful _ _)

end GR.Synthetic.Formal
