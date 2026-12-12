import GR.SyntheticManifold
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Global comparison with mathlib smooth functions

The scalar matching condition on the ordinary manifold atlas is equivalent
to a single globally smooth real function. Transporting this equivalence
to the synthetic atlas gives the scalar comparison independent of coordinates.
-/

noncomputable section
namespace GR.Smooth.Manifold
open scoped ContDiff _root_.Manifold
open IsManifold

variable (I : Type) [Fintype I] [DecidableEq I] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

abbrev RealFunctions (I : Type) [Fintype I] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] :=
  {f : M → ℝ // ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) ∞ f}

theorem read_smooth (s : (diagram I M).Scalar) :
    ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) ∞ (read I s) := by
  apply contMDiff_of_locally_contMDiffOn
  intro p
  let c := localChart I p
  refine ⟨c.source, c.open_source, mem_chart_source _ _, ?_⟩
  have e : ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) ∞
      (extFn (U:=patch I p) (s.val p).val) c.target :=
    contMDiffOn_iff_contDiffOn.mpr (smooth _)
  refine (e.comp (contMDiffOn_chart (x:=p)) c.mapsTo).congr ?_
  intro y hy
  let z : Point (patch I p) := ⟨c y, c.map_source hy⟩
  have h := read_chart I s p z
  change read I s (c.symm (c y)) = _ at h
  rw [c.left_inv hy] at h
  exact h.trans (ext_val (s.val p).val z).symm

def write (f : RealFunctions I M) : (diagram I M).Scalar := by
  let a (p : M) : Fn (patch I p) :=
    mk _ (f.val ∘ (localChart I p).symm)
      (contMDiffOn_iff_contDiffOn.mp
        (f.property.comp_contMDiffOn (contMDiffOn_chart_symm (x:=p))))
  refine ⟨a, ?_⟩
  rintro ⟨p,q⟩
  apply GR.Smooth.ext (U:=common I p q)
  intro y
  change eval y (restr (U:=patch I p) (V:=common I p q) (fun _ hx => hx.1) (a p)) =
    eval y ((change I p q).pullback (restr (U:=patch I q) (V:=common I q p)
      (fun _ hx => hx.1) (a q)))
  erw [restr_apply, Map.pull_apply, restr_apply]
  exact congrArg f.val ((localChart I q).left_inv y.property.2).symm

theorem read_write (f : RealFunctions I M) : read I (write I f) = f.val := by
  funext x
  exact congrArg f.val ((localChart I x).left_inv (mem_chart_source _ _))

def functions (M : Type*) [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
    [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    (diagram I M).Scalar ≃ RealFunctions I M where
  toFun s := ⟨read I s, read_smooth I s⟩
  invFun := write I
  left_inv _ := read_injective I (read_write I _)
  right_inv f := Subtype.ext (read_write I f)

def syntheticFunctions (M : Type*) [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
    [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    (Synthetic.Spacetime.atlas I M).Scalar ≃ RealFunctions I M :=
  (Synthetic.Spacetime.presentation I M).scalar.symm.trans (functions I M)

end GR.Smooth.Manifold
