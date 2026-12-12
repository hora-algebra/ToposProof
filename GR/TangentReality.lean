import GR.MaximalPlot

/-!
# Determination of smooth tangent-valued plots by ordinary instants

A map into the presheaf tangent lifts to a chart containing its
base. Its components are natural scalars. This supplies the real
separation lemma needed for effective descent of parallel fields.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Formal Spacetime Fan
open scoped ContDiff _root_.Manifold
variable {I H : Type} [Fintype I] [Fintype H] {V : Domain H} {U : Domain I}

theorem tangent_chart_sep : ProbeSeparated (T (openSpace U)) := by
  intro H _ V f g h
  have e : (T.projection _).comp f = (T.projection _).comp g :=
    chart_ext fun x => congrArg (T.projection _).app (h x)
  let coord (f : Morph (openSpace V) (T (openSpace U))) (i : I) : Functions V :=
    ⟨fun _ x => ((f.app x).val i).snd,fun _ _ φ x =>
      (congrArg TrivSqZeroExt.snd (φ.tangent_apply ((f.app x).val i))).symm.trans
        (congrArg (fun y => (y.val i).snd) (f.natural φ x))⟩
  have k (i : I) : coord f i = coord g i :=
    body_detects fun x => congrArg (fun y : Pt U body.tangent => (y.val i).snd) (h (realPoint x))
  apply Morph.ext
  intro A x
  apply Subtype.ext
  funext i
  apply TrivSqZeroExt.ext
  · exact congrArg (fun z => (z.app x).val i) e
  · exact congrArg (fun a : Functions V => a.val A x) (k i)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem lift_tangent_curve {p : M} (c : Morph (openSpace V) (chartSpace I p))
    (f : Morph (openSpace V) (T (glued I M)))
    (e : (T.projection _).comp f = (into I p).comp c) :
    ∃ d : Morph (openSpace V) (T (chartSpace I p)), (T.map (into I p)).comp d = f := by
  let t := genericPoint V
  have k : (glued I M).map (reduceBase (chartStage V)) (f.app t) = (into I p).app (c.app t) :=
    congrArg (fun z => z.app t) e
  obtain ⟨z,h,_⟩ := lift_tangent (c.app t) (f.app t) k
  let r := sections V (T (chartSpace I p))
  exact ⟨r.symm z,(sections V _).injective
    ((congrArg (into I p).app (r.apply_symm_apply z)).trans h)⟩

theorem tangent_probe_sep (I : Type) [Fintype I] (M : Type) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    ProbeSeparated (T (glued I M)) := by
  intro H _ V f g h
  have e : (T.projection _).comp f = (T.projection _).comp g :=
    probe_separated I M fun x => congrArg (T.projection _).app (h x)
  obtain ⟨p,c,k⟩ := probe_chart ((T.projection _).comp f)
  obtain ⟨v,r⟩ := lift_tangent_curve c f k.symm
  obtain ⟨w,b⟩ := lift_tangent_curve c g (k.trans e).symm
  rw [← r,← b] at h ⊢
  exact congrArg (T.map (into I p)).comp (tangent_chart_sep fun x =>
    into_injective p (h x))

end GR.Synthetic.Motion
