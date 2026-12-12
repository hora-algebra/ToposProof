import GR.SheafSeparation

/-!
# Formal chart lifting in the associated sheaf

A section given locally by representatives in a single chart actually
has a unique representative in that chart. In particular a tangent
over any formal point with a chart presentation can be taken in that
same chart. This also applies over successive dual extensions.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {p : M}

abbrev plots (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :=
  complete (glued I M)

def embedChart (I : Type) [Fintype I] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] (p : M) :
    Morph (chartSpace I p) (plots I M) := (unitMap _).comp (into I p)

theorem chart_inj (W : Test) :
    Function.Injective ((embedChart I p).app (A:=W.alg)) :=
  fun _ _ h => into_injective p (separated I M W h)

theorem glue_in_chart (W : Test) (y : (plots I M).obj W.alg)
    (h : ∀ t : Point W.dom, ∃ (V : Domain W.dim) (i : V.carrier ⊆ W.dom.carrier),
      t.val ∈ V.carrier ∧ ∃ z : Here I p (W.sub V).alg,
        (embedChart I p).app z = (plots I M).map (W.res i) y) :
    ∃! z, (embedChart I p).app z = y := by
  choose V i m z e using h
  have eq (x t : Point W.dom) :
      (chartSpace I p).map ((W.sub (V x)).res (V:=meet (V x) (V t)) (fun _ a => a.1)) (z x) =
      (chartSpace I p).map ((W.sub (V t)).res (V:=meet (V x) (V t)) (fun _ a => a.2)) (z t) := by
    apply chart_inj (W.sub (meet (V x) (V t)))
    erw [← (embedChart I p).natural,← (embedChart I p).natural,e,e,
      ← (plots I M).composition (W.res (i x)) _ y,← (plots I M).composition (W.res (i t)) _ y,
      Test.res_comp,Test.res_comp]
  obtain ⟨r,hr,_⟩ := gluing_open (Smooth.Manifold.patch I p) W V i m z eq
  refine ⟨r,?_,fun w hw => ?_⟩
  · refine IsSheaf.separated (complete_sheaf (glued I M)) (S:=equalOn (plots I M) ((embedChart I p).app r) y) ?_ (fun _ a => a)
    apply (covering_iff W _).mpr
    intro t
    refine ⟨V t,i t,m t,?_⟩
    exact ((embedChart I p).natural _ _).trans ((congrArg (embedChart I p).app (hr t)).trans (e t))
  · apply (gluing_open _).local_eq W
    intro t
    exact ⟨V t,i t,m t,chart_inj (W.sub (V t))
      (((embedChart I p).natural _ _).symm.trans ((congrArg ((plots I M).map _) hw).trans
        ((e t).symm.trans (congrArg (embedChart I p).app (hr t).symm))))⟩

theorem lift_dual (W : Test) (x : Here I p W.alg) (y : (plots I M).obj W.tangent.alg)
    (h : (plots I M).map (reduceBase W.alg) y = (embedChart I p).app x) :
    ∃! z : Here I p W.tangent.alg, (embedChart I p).app z = y := by
  apply glue_in_chart W.tangent y
  intro t
  obtain ⟨V,i,m,b,hb⟩ := (unit_local (glued I M)).onto y W.tangent (Arrow.id _) t
  let ρ := W.res (V:=V) i
  have e : (unitMap (glued I M)).app b = (plots I M).map ρ.tangent y := by
    erw [← tangent_cut W i]
    exact hb
  have d : (glued I M).map (reduceBase (W.sub V).alg) b =
      (into I p).app ((chartSpace I p).map ρ x) := by
    apply separated I M (W.sub V)
    erw [← (unitMap (glued I M)).natural (reduceBase (W.sub V).alg) b,e]
    exact ((T.projection (plots I M)).natural ρ y).symm.trans
      ((congrArg ((plots I M).map ρ) h).trans ((embedChart I p).natural ρ x))
  obtain ⟨a,ha,_⟩ := lift_tangent _ b d
  exact ⟨V,i,m,a,(congrArg (unitMap _).app ha).trans hb⟩

end GR.Synthetic.Formal
