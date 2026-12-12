import GR.Sheafification
import GR.SheafCharts

/-!
# Sampling, extension and sheafification

The sampling map is always a local isomorphism. When the original
object admits gluing on formal opens its samples are its associated
sheaf. In particular every sheaf is recovered on all stages from
its values on formal tests.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v w z
variable {A B : Stage} {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} {W : Space.{z}}

theorem sample_local (X : Space.{u}) : LocalIso (sample X) := by
  constructor
  · intro A y T φ
    exact local_of_mem ⟨y.val T φ,(sample_at y T φ).symm⟩
  · intro A x y e T φ
    exact local_of_mem (congrArg (fun a : Sample X A => a.val T φ) e)

def sampleIso (s : IsSheaf X) : Iso X (sampled X) where
  component _ := {
    toFun := (sample X).app
    invFun := ((sample_local X).extend s (Morph.id X)).app
    left_inv x := (sample_local X).extend_app s _ x
    right_inv x := by
      apply Sample.ext
      intro T φ
      have d := ((sample_local X).extend s (Morph.id X)).natural φ x
      rw [sample_at x T φ] at d
      exact d.trans ((sample_local X).extend_app s (Morph.id X) (x.val T φ)) }
  natural := (sample X).natural

def comparison {a : Morph X Y} {b : Morph X Z} (ha : LocalIso a) (hb : LocalIso b)
    (sy : IsSheaf Y) (sz : IsSheaf Z) : Iso Y Z where
  component _ := {
    toFun := (ha.extend sz b).app
    invFun := (hb.extend sy a).app
    left_inv y := by
      have e : (hb.extend sy a).comp (ha.extend sz b) = Morph.id Y :=
        ha.ext sy (Morph.ext fun _ x => (congrArg (hb.extend sy a).app (ha.extend_app sz b x)).trans
          (hb.extend_app sy a x))
      exact congrArg (fun k => k.app y) e
    right_inv z := by
      have e : (ha.extend sz b).comp (hb.extend sy a) = Morph.id Z :=
        hb.ext sz (Morph.ext fun _ x => (congrArg (ha.extend sz b).app (hb.extend_app sy a x)).trans
          (ha.extend_app sz b x))
      exact congrArg (fun k => k.app z) e }
  natural := (ha.extend sz b).natural

theorem comparison_apply {a : Morph X Y} {b : Morph X Z} (ha : LocalIso a) (hb : LocalIso b)
    (sy : IsSheaf Y) (sz : IsSheaf Z) (x : X.obj A) :
    (comparison ha hb sy sz).component A (a.app x) = b.app x := ha.extend_app sz b x

def sampledCompletion (h : Gluing X) : Iso (complete X) (sampled X) :=
  comparison (unit_local X) (sample_local X) (complete_sheaf X) h.sheaf

def chartCompletion {I : Type} [Fintype I] (U : Smooth.Domain I) :
    Iso (complete (openSpace U)) (chart U) := sampledCompletion (gluing_open U)

def lineCompletion : Iso (complete Line) R := sampledCompletion gluing_line

def deltaCompletion : Iso (complete D) Delta := sampledCompletion gluing_D

end GR.Synthetic.Formal
