import GR.SheafChartLift

/-!
# Reading a sheaf path on a formal stage

At a formal context the internal path is exactly a section over
the prolonged test. Above a single chart point this gives a genuine
equivalence on each tangent fibre with the original path object.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime Fan
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {A : Stage} {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def pathRead (s : IsSheaf X) (W : Test) :
    (exponential Delta X).obj W.alg ≃ X.obj W.tangent.alg :=
  ((sheafPaths s).component W.alg).trans (exactTest (T X) W).symm

theorem pathRead_base (s : IsSheaf X) (W : Test) (a : (exponential Delta X).obj W.alg) :
    X.map (reduceBase W.alg) (pathRead s W a) = (atZero X).app a := by
  have e := (path_at_zero s ((sheafPaths s).hom.app a) W (Arrow.id _)).symm
  rw [X.identity] at e
  exact e.trans (congrArg (atZero X).app ((sheafPaths s).component _ |>.symm_apply_apply a))

theorem pathRead_unit (W : Test) (z : X.obj W.tangent.alg) :
    pathRead (complete_sheaf X) W ((pathUnit X).app z) = (unitMap X).app z := by
  let i := sheafPaths (complete_sheaf X)
  let x := (unitMap X).app z
  exact (congrArg (exactTest (T (complete X)) W).symm
    ((i.component _).apply_symm_apply ((sample _).app x))).trans ((T (complete X)).identity x)

theorem path_injective (h : Separated X) (W : Test) :
    Function.Injective ((pathUnit X).app (A:=W.alg)) := by
  intro v w e
  apply h W.tangent
  exact (pathRead_unit W v).symm.trans ((congrArg (pathRead (complete_sheaf X) W) e).trans
    (pathRead_unit W w))

theorem over_chart (W : Test) {p : M} (x : Here I p W.alg)
    (v : (exponential Delta (plots I M)).obj W.alg)
    (h : (atZero (plots I M)).app v = (embedChart I p).app x) :
    ∃! z : Here I p W.tangent.alg,
      (pathUnit (glued I M)).app ((into I p).app z) = v := by
  have s : IsSheaf (plots I M) := complete_sheaf _
  obtain ⟨z,hz,u⟩ := lift_dual W x (pathRead s W v) ((pathRead_base s W v).trans h)
  refine ⟨z,(pathRead s W).injective ((pathRead_unit W _).trans hz),fun w hw => ?_⟩
  exact u w ((pathRead_unit W _).symm.trans (congrArg (pathRead s W) hw))

theorem path_base (x : X.obj A.tangent) :
    (atZero (complete X)).app ((pathUnit X).app x) = (unitMap X).app ((T.projection X).app x) :=
  congrArg (fun f => f.app x) (path_unit_zero X)

def fibrePath (W : Test) (x : (glued I M).obj W.alg) :
    TangentAt (glued I M) x ≃ {v : (exponential Delta (plots I M)).obj W.alg //
      (atZero _).app v = (unitMap _).app x} := by
  refine Equiv.ofBijective (fun z => ⟨(pathUnit _).app z.val,
      (path_base _).trans (congrArg (unitMap _).app z.property)⟩) ⟨?_,?_⟩
  · exact fun _ _ e => Subtype.ext (path_injective (separated I M) W (congrArg Subtype.val e))
  · obtain ⟨p,y,rfl⟩ := representatives x
    intro v
    obtain ⟨z,hz,_⟩ := over_chart W y v.val v.property
    have e : (glued I M).map (reduceBase W.alg) ((into I p).app z) = (into I p).app y := by
      apply separated I M W
      exact (path_base _).symm.trans ((congrArg (atZero _).app hz).trans v.property)
    exact ⟨⟨_,e⟩,Subtype.ext hz⟩

end GR.Synthetic.Formal
