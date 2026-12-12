import GR.SheafPathReading

/-!
# Vector fields on the sheaf of plots

A sheaf vector field is a section of evaluation at the zero
infinitesimal. We prove that all such sections are obtained from
vector fields on the chart quotient, with no chart condition on a
candidate section.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {A : Stage} {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

abbrev sheafT (X : Space.{u}) := exponential Delta (complete X)

abbrev Section (X : Space.{u}) :=
  {v : Morph (complete X) (sheafT X) // (atZero _).comp v = Morph.id _}

theorem path_sheaf (X : Space.{u}) : IsSheaf (sheafT X) :=
  IsSheaf.exp (complete_sheaf X) _

def sectionOf (v : VectorField X) : Section X := by
  let g := (pathUnit X).comp v.sectionMap
  let V := extend (path_sheaf X) g
  refine ⟨V,(unit_local X).ext (complete_sheaf X) ?_⟩
  apply Morph.ext
  intro A x
  exact (congrArg (atZero (complete X)).app (extend_value (path_sheaf X) g x)).trans
    ((path_base (X:=X) (A:=A) (v.sectionMap.app x)).trans (congrArg (unitMap X).app (v.foot x)))

theorem section_value (v : VectorField X) (x : X.obj A) :
    (sectionOf v).val.app ((unitMap X).app x) = (pathUnit X).app (v.sectionMap.app x) :=
  extend_value (path_sheaf X) ((pathUnit X).comp v.sectionMap) _

theorem project_section (v : Section X) (x : (complete X).obj A) :
    (atZero _).app (v.val.app x) = x := congrArg (fun f => f.app x) v.property

theorem section_inj (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    Function.Injective (sectionOf (X:=glued I M)) := by
  intro v w e
  have d : v.sectionMap = w.sectionMap := by
    apply Spacetime.hom_ext
    intro p
    apply (sections _ _).injective
    let W := basic (Smooth.Manifold.patch I p)
    let x := (into I p).app (genericPoint (Smooth.Manifold.patch I p))
    apply path_injective (separated I M) W
    exact (section_value v x).symm.trans
      ((congrArg (fun a => a.val.app ((unitMap _).app x)) e).trans (section_value w x))
  exact VectorField.ext fun _ x => congrArg (fun f => f.app x) d

variable (v : Section (glued I M))

theorem local_section (p : M) : ∃ f : Morph (chartSpace I p) (T (glued I M)),
    (pathUnit _).comp f = v.val.comp (embedChart I p) ∧
    (T.projection _).comp f = into I p := by
  let U := Smooth.Manifold.patch I p
  let x := genericPoint U
  let y := (embedChart I p).app x
  obtain ⟨z,hz,_⟩ := over_chart (basic U) x (v.val.app y) (project_section v y)
  let f := (sections U (T (glued I M))).symm ((into I p).app z)
  have k : f.app x = (into I p).app z := (sections U (T (glued I M))).apply_symm_apply ((into I p).app z)
  refine ⟨f,(sections _ _).injective ((congrArg (pathUnit _).app k).trans hz),
    (sections _ _).injective ?_⟩
  apply separated I M (basic U)
  exact (path_base (X:=glued I M) (A:=chartStage U) (f.app x)).symm.trans
    ((congrArg (atZero _).app ((congrArg (pathUnit _).app k).trans hz)).trans (project_section v y))

def restrictionV (p : M) := (local_section v p).choose

theorem glue_sections : CompatibleMaps (restrictionV v) := by
  intro p q A z
  have e : (restrictionV v p).comp (leg I p q) = (restrictionV v q).comp (other I p q) := by
    apply (sections _ _).injective
    let U := Smooth.Manifold.common I p q
    let x := genericPoint U
    apply path_injective (separated I M) (basic U)
    have k := congrArg (fun f => f.app ((leg I p q).app x)) (local_section v p).choose_spec.1
    have h := congrArg (fun f => f.app ((other I p q).app x)) (local_section v q).choose_spec.1
    exact k.trans ((congrArg (v.val.comp (unitMap _)).app (joined x)).trans h.symm)
  exact congrArg (fun f => f.app z) e

def recoverSection : VectorField (glued I M) where
  sectionMap := descend _ (glue_sections v)
  foot x := by
    obtain ⟨p,y,rfl⟩ := representatives x
    exact congrArg (fun f => f.app y) (local_section v p).choose_spec.2

theorem section_recover : sectionOf (recoverSection v) = v := by
  apply Subtype.ext
  apply (unit_local _).ext (path_sheaf _)
  apply Morph.ext
  intro A x
  obtain ⟨p,y,rfl⟩ := representatives x
  exact (section_value _ _).trans (congrArg (fun f => f.app y) (local_section v p).choose_spec.1)

def fields (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    VectorField (glued I M) ≃ Section (glued I M) where
  toFun := sectionOf
  invFun := recoverSection
  left_inv _ := section_inj I M (section_recover _)
  right_inv := section_recover

end GR.Synthetic.Formal
