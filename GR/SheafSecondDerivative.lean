import GR.SheafPullback

/-!
# The second internal differential and detection on double paths

Cover a formal square itself by matching probes. Every open used for
the twice prolonged test is induced from an open on the original base.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u v w
variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} {A : Stage}

theorem double_read (X : Space.{u}) (W : Test) (z : X.obj W.alg.tangent.tangent) :
    pathRead (path_sheaf X) W ((doubleUnit X).app z) = (pathUnit X).app z := by
  let i := sheafPaths (path_sheaf X)
  let x := (pathUnit X).app (A:=W.alg.tangent) z
  exact (congrArg (exactTest (T (sheafT X)) W).symm
    ((i.component _).apply_symm_apply ((sample _).app x))).trans ((T (sheafT X)).identity x)

theorem double_on (f : Morph (complete X) (complete Y)) (p : Morph Z X) (q : Morph Z Y)
    (h : f.comp ((unitMap _).comp p) = (unitMap _).comp q) :
    (derivative (derivative f)).comp ((doubleUnit X).comp (T.map (T.map p))) =
      (doubleUnit Y).comp (T.map (T.map q)) := by
  apply formal_ext (IsSheaf.exp (path_sheaf Y) Delta)
  intro W z
  apply (pathRead (path_sheaf Y) W).injective
  change pathRead _ _ ((derivative (derivative f)).app ((doubleUnit X).app (p.app z))) =
    pathRead _ _ ((doubleUnit Y).app (q.app z))
  erw [derivative_value (path_sheaf X),double_read,double_read]
  exact congrArg (fun t => t.app (A:=W.alg.tangent) z) (derivative_on f p q h)

variable {I J : Type} [Fintype I] [Fintype J]
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (a : LocalMap (glued I M) (glued J N))

theorem double_ext {P : Space.{1}} (s : IsSheaf P) {F G : Morph (sheafTT (glued I M)) P}
    (h : ∀ {U : Domain I} (p : Probe U (glued I M)) (q : Probe U (glued J N)),
      Matches a.act p q → ∀ {A : Stage} (z : Pt U A.tangent.tangent),
        F.app ((doubleUnit _).app (p.map.app z)) = G.app ((doubleUnit _).app (p.map.app z))) :
    F = G := by
  apply (double_local _).ext s
  apply formal_ext s
  intro W z
  apply s.glue.local_eq W
  intro t
  obtain ⟨V,i,m,U,p,q,e,x,hx⟩ := probe_near a W.tangent.tangent z t
  let j := W.res (V:=V) i
  have k : W.tangent.tangent.res i = j.tangent.tangent :=
    (tangent_cut W.tangent i).trans (congrArg Arrow.tangent (tangent_cut W i))
  have d : p.map.app x = (T (T (glued I M))).map j z :=
    hx.trans (congrArg (fun f => (glued I M).map f z) k)
  refine ⟨V,i,m,?_⟩
  rw [(F.comp _).natural,(G.comp _).natural]
  exact (congrArg (F.comp (doubleUnit _)).app d.symm).trans
    ((h p q e (A:=(W.sub V).alg) x).trans (congrArg (G.comp (doubleUnit _)).app d))

end GR.Synthetic.Formal
