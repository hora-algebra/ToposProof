import GR.PlotParallel

/-!
# Global parallel transport in the sheaf

Given a curve into the sheaf of plots and any internal tangent at one
instant, there is exactly one curve of internal tangents satisfying
the connector equation and that initial condition.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Formal Spacetime Fan Set
open scoped ContDiff _root_.Manifold
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {J : Set ℝ} {o : IsOpen J} {a : ℝ}

theorem plot_transport_of_chart {X : Space.{0}} {K : Connector X}
    (sep : ProbeSeparated X) (s : Separated X) (ts : ProbeSeparated (T X)) (tr : ChartTransport K)
    (c : LineOf o (complete X))
    (con : IsPreconnected J) (m : a ∈ J) (q : (sheafT X).obj body)
    (hq : (atZero _).app q = c.app (instant o m)) :
    ∃! w : LineOf o (sheafT X), PlotParallel (connectionOf K) c w ∧
      w.app (instant o m) = q := by
  obtain ⟨x,p⟩ := read_curve (unit_local X) c m
  have all := full_transport sep tr (p.smooth (unit_local _)) o con
  let r := realEquiv (path_local X)
  let z := r.symm q
  have e : (pathUnit _).app z = q := r.apply_symm_apply q
  have b : (T.projection X).app z = x a := by
    apply (realEquiv (unit_local X)).injective
    exact (path_base (X:=X) (A:=body) z).symm.trans
      ((congrArg (atZero _).app e).trans (hq.trans (p _ m)))
  let y : Over X x a := ⟨z,b⟩
  obtain ⟨v,i,h,u⟩ := all m y
  obtain ⟨w,k,_⟩ := plot_of_smooth o ts (path_local _) (path_sheaf _)
    (parallel_smooth h)
  have j : PlotParallel (connectionOf K) c w :=
    (plot_parallel_iff (K:=K) (v:=v) s sep ts p k).mpr h
  have n : w.app (instant o m) = q :=
    (k _ m).trans ((congrArg (pathUnit _).app (congrArg Subtype.val i)).trans e)
  refine ⟨w,⟨j,n⟩,?_⟩
  rintro d ⟨hd,id⟩
  obtain ⟨v',k'⟩ := read_along p hd.1 m
  have i' : v' a = y :=
    Subtype.ext (r.injective (((k' a m).symm.trans id).trans e.symm))
  have h' := (plot_parallel_iff (K:=K) (v:=v') s sep
    ts p k').mp hd
  have eq := u _ i' h'
  apply Represents.unique
    (sheaf_separated ts (path_local _) (path_sheaf _)) k'
  intro t ht
  exact (k t ht).trans (congrArg (pathUnit _).app (congrArg Subtype.val (eq t ht).symm))

theorem plot_transport (g : MetricTensor (glued I M)) (c : LineOf o (plots I M))
    (con : IsPreconnected J) (m : a ∈ J) (q : (sheafT (glued I M)).obj body)
    (hq : (atZero _).app q = c.app (instant o m)) :
    ∃! w : LineOf o (sheafT (glued I M)), PlotParallel (geometryOf g).connection c w ∧
      w.app (instant o m) = q :=
  plot_transport_of_chart (probe_separated I M) (separated I M) (tangent_probe_sep I M)
    (K:=connection g) (fun {_ _} z => spacetime_transport g z) c con m q hq

end GR.Synthetic.Motion
