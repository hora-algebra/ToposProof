import GR.Etale

/-!
# Pulling the connector and horizontal lift property back locally

Taking the inverse of a bijection on one tangent fibre is enough to
construct the pullback. We prove naturality of this choice under changes
of the test algebra, including changes by nilpotents.
-/
noncomputable section
namespace GR.Synthetic.Etale
open Fan
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage}
  {f : Morph X Y} (e : Etale f) (K : Connector Y)

theorem push_center (f : Morph X Y) (z : X.obj A.tangent.tangent) :
    (center Y).app (f.app z) = f.app ((center X).app z) :=
  (congrArg (Y.map (reduceBase A)) (f.natural (reduceBase A.tangent) z)).trans
    (f.natural (reduceBase A) _)

def vector (e : Etale f) (K : Connector Y) (z : X.obj A.tangent.tangent) :
    TangentAt X ((center X).app z) :=
  (e.tangent ((center X).app z)).symm
    ⟨K.map.app (f.app z),(K.covers _).trans (push_center f z)⟩

theorem vector_image (z : X.obj A.tangent.tangent) :
    f.app (e.vector K z).val = K.map.app (f.app z) :=
  congrArg Subtype.val (e.inverse (x:=(center X).app z)
    ⟨K.map.app (f.app z),(K.covers _).trans (push_center f z)⟩)

def connection (e : Etale f) (K : Connector Y) : Connector X where
  map := {
    app z := (e.vector K z).val
    natural {A B} φ z := by
      apply e.eq_of_fibre (A:=B)
      · exact ((T.projection X).natural φ (e.vector K z).val).symm.trans
          ((congrArg (X.map φ) (e.vector K z).property).trans
          (((center X).natural φ z).trans (e.vector K ((T (T X)).map φ z)).property.symm))
      · change f.app (X.map φ.tangent (e.vector K z).val) =
          f.app (e.vector K (X.map φ.tangent.tangent z)).val
        rw [← f.natural,e.vector_image,e.vector_image,← f.natural]
        exact K.map.natural φ _ }
  covers z := (e.vector K z).property

theorem intertwines :
    (T.map f).comp (e.connection K).map = K.map.comp (T.map (T.map f)) :=
  Morph.ext fun _ z => e.vector_image K z

theorem eval {x : X.obj A} {a b : TangentAt X x} (s : Square a b) :
    push f ((e.connection K).eval s) = K.eval (s.through f) :=
  Subtype.ext (e.vector_image K s.point)

theorem symmetric (h : K.Symmetric) : (e.connection K).Symmetric := by
  intro A z
  apply e.eq_of_fibre (A:=A)
  · refine ((e.connection K).covers _).trans (Eq.trans ?_ ((e.connection K).covers _).symm)
    exact (congrArg (T.projection X).app (row_flip z)).trans (same_center z).symm
  · change f.app (e.vector K (X.map (swapAxes A) z)).val = f.app (e.vector K z).val
    rw [e.vector_image,e.vector_image,← f.natural]
    exact h _

theorem leviCivita {g : Bilinear X} {j : Bilinear Y} (iso : Isometry f g j)
    (lc : K.LeviCivita j) : (e.connection K).LeviCivita g := by
  refine ⟨e.symmetric K lc.1,?_⟩
  intro A x a b c s t
  rw [← iso, ← iso, ← iso, e.eval K, e.eval K]
  exact lc.2 (s.through f) (t.through f)

theorem complete (h : K.Complete) : (e.connection K).Complete := by
  intro A x a b
  obtain ⟨s,hs,uniq⟩ := Square.lift e (K.lift h (push f a) (push f b))
  have iff (t : Square a b) :=
    (e.connection K).horizontal_through K f e (e.intertwines K) t
  refine ⟨s,(iff s).mp ?_,fun t ht => uniq t ?_⟩
  · rw [hs]
    exact K.lift_horizontal h _ _
  · exact (h _ _).unique ((iff t).mpr ht) (K.lift_horizontal h _ _)

end GR.Synthetic.Etale
