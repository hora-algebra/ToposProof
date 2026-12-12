import GR.OpenCover
import GR.Composition
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The atlas of a real smooth manifold without boundary. Each ordered
pair uses the first set of coordinates on its entire overlap. -/
noncomputable section
namespace GR.Smooth
open scoped ContDiff Manifold
open IsManifold

variable {I : Type} [Fintype I] [DecidableEq I]

def includePatch {V U : Domain I} (h : V.carrier ⊆ U.carrier) :
    Restriction (asPatch U) (asPatch V) :=
  ⟨_,_,_,inclusion_chart h⟩

variable (I) (M : Type*) [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
variable [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

namespace Manifold
variable {M}

abbrev localChart (p : M) := chartAt (I → ℝ) p

def patch (p : M) : Domain I := ⟨(localChart I p).target, (localChart I p).open_target⟩

abbrev transition (p q : M) := (localChart I p).symm.trans (localChart I q)

def common (p q : M) : Domain I :=
  ⟨(transition I p q).source, (transition I p q).open_source⟩

def change (p q : M) : Map (common I p q) (common I q p) where
  fn := transition I p q
  into := (transition I p q).mapsTo
  smooth := by
    have h := compatible_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I:=𝓘(ℝ, I → ℝ)) (n:=∞) p)
      (chart_mem_maximalAtlas (I:=𝓘(ℝ, I → ℝ)) (n:=∞) q)
    exact h.1.mono (fun x hx => ⟨hx,x,rfl⟩)

omit [DecidableEq I] in
theorem change_inv (p q : M) (x : Point (common I p q)) :
    (change I q p).atPt ((change I p q).atPt x) = x :=
  Subtype.ext ((transition I p q).left_inv x.property)

def cross (p q : M) :
    Restriction (asPatch (common I q p)) (asPatch (common I p q)) :=
  ⟨_,_,_,(change I p q).chart (change I q p) (change_inv I p q) (change_inv I q p)⟩

def restrict (p q : M) : Restriction (asPatch (patch I p)) (asPatch (common I p q)) :=
  includePatch (fun _ hx => hx.1)

variable (M)
def diagram : GR.Atlas I M (M × M) where
  patch p := asPatch (patch I p)
  overlap e := asPatch (common I e.1 e.2)
  src := Prod.fst
  dst := Prod.snd
  left e := restrict I e.1 e.2
  right e := (restrict I e.2 e.1).comp (cross I e.1 e.2)

variable {M}

def read (s : (diagram I M).Scalar) (x : M) : ℝ :=
  eval (U:=patch I x) ⟨localChart I x x,(localChart I x).map_source (mem_chart_source _ _)⟩ (s.val x)

theorem read_chart (s : (diagram I M).Scalar) (p : M) (x : Point (patch I p)) :
    read I s ((localChart I p).symm x.val) = eval x (s.val p) := by
  let q := (localChart I p).symm x.val
  let y : Point (common I p q) := ⟨x.val, x.property, mem_chart_source _ q⟩
  have h := congrArg (eval y) (s.property (p,q))
  change eval y (restr (U:=patch I p) (V:=common I p q) (fun _ hx => hx.1) (s.val p)) =
    eval y ((change I p q).pullback (restr (U:=patch I q) (V:=common I q p)
      (fun _ hx => hx.1) (s.val q))) at h
  erw [restr_apply, Map.pull_apply, restr_apply] at h
  exact h.symm

theorem read_injective : Function.Injective (read I (M:=M)) := by
  intro s t h
  apply Subtype.ext
  funext p
  refine ext fun x => ?_
  rw [← read_chart, ← read_chart, h]

end Manifold
end GR.Smooth
