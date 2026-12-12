import GR.SheafSignature
import GR.Oriented

/-!
# Timelike observers on arbitrary plots

The sign of a pairing, and in particular the equivalence relation on
timelike representatives of a time orientation, is preserved and
reflected by the passage to sheaf sections.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime Fan
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {A : Stage} {I : Type} [Fintype I]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def pairSections (v w : Section X) : Morph (complete X) (based (complete X) Bool) where
  app x := ⟨x,Tensor.two (v.val.app x) (w.val.app x),by
    intro b
    cases b
    · exact project_section w x
    · exact project_section v x⟩
  natural φ x := Fibre.ext rfl fun b => by
    cases b
    · exact w.val.natural φ x
    · exact v.val.natural φ x

def inner (g : Pairing X) (v w : Section X) : FunctionOn X := g.val.comp (pairSections v w)

theorem pair_section_value (v w : VectorField X) (x : X.obj A) :
    (pairSections (sectionOf v) (sectionOf w)).app ((unitMap _).app x) =
      (tupleUnit X Bool).app (.of x (Tensor.two (v.value x) (w.value x))) := by
  refine Fibre.ext rfl ?_
  intro b
  cases b
  · exact section_value w x
  · exact section_value v x

theorem inner_read (g : Bilinear X) (v w : VectorField X) (W : Test) (x : X.obj W.alg) :
    scalarAt (inner (tensorOf g) (sectionOf v) (sectionOf w)) W x =
      g.value (v.value x) (w.value x) := by
  have k := congrArg (fun z => read W (Arrow.id _) ((tensorOf g).val.app z))
    (pair_section_value v w x)
  exact k.trans (tensorOf_read _ _ _)

def Cooriented (g : Pairing X) (v w : Section X) := Negative (inner g v w)
def Observer (g : Pairing X) (v : Section X) := Cooriented g v v

theorem cooriented_iff (g : Bilinear (glued I M)) (v w : VectorField (glued I M)) :
    Cooriented (tensorOf g) (sectionOf v) (sectionOf w) ↔ Synthetic.Cooriented g v w := by
  simp only [Cooriented,negative_iff,inner_read]
  refine ⟨?_,fun h W x p => h W.alg x _ (value_face _ _)⟩
  intro h A y a ha
  obtain ⟨p,x,rfl⟩ := representatives y
  let U := Smooth.Manifold.patch I p
  let z : Here I p (chartStage U) := genericPoint U
  let φ : Arrow (chartStage U) A := classify x.property
  let b := a.comp φ.hom
  have hb : b ∈ (chartStage U).faces := φ.faces a ha
  obtain ⟨t,ht⟩ := faces [] U b hb
  let u := (into I p).app z
  have f : b (g.value (v.value u) (w.value u)) < 0 := by
    rw [ht]
    exact h (basic U) _ t
  have eq : (glued I M).map φ u = (into I p).app x :=
    ((into I p).natural φ z).trans (congrArg (into I p).app (reindex_generic x))
  have e (r : VectorField (glued I M)) : T.change φ (r.value u) = r.value ((glued I M).map φ u) :=
    Subtype.ext (r.sectionMap.natural φ u)
  rw [← eq,← e v,← e w,Bilinear.change]
  exact f

theorem observer_iff (g : Bilinear (glued I M)) (v : VectorField (glued I M)) :
    Observer (tensorOf g) (sectionOf v) ↔ Synthetic.Observer g v :=
  cooriented_iff g v v

end GR.Synthetic.Formal
