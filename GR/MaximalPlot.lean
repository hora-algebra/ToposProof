import GR.PlotGeodesic

/-!
# The maximal geodesic theorem for the sheaf of spacetime plots

The input can be any internal path at the real stage. The result is
a single map into the sheaf of plots, maximal among maps satisfying
the connector equation. Equality after restriction holds on every
test algebra, even across overlapping parameter charts.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Formal Spacetime Set
open scoped ContDiff _root_.Manifold
variable {X : Space.{0}} {J : Set ℝ} {o : IsOpen J} {a : ℝ}

theorem represent_speed (d : LineOf o (complete X)) (m : a ∈ J) :
    ∃ v, Represents (pathUnit X) (plotSpeed (complete_sheaf X) d) v := by
  classical
  let y := plotSpeed (complete_sheaf X) d
  let r := realEquiv (path_local X)
  refine ⟨fun t => r.symm (if k : t ∈ J then y.app (instant o k) else y.app (instant o m)),?_⟩
  intro t ht
  dsimp only
  erw [dite_eq_left ht]
  exact (r.apply_symm_apply _).symm

variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M]

theorem maximal_plot (g : MetricTensor (glued I M)) (a : ℝ) (q : (sheafT (glued I M)).obj body) :
    ∃ J : Set ℝ, ∃ l : IsOpen J, IsPreconnected J ∧ ∃ m : a ∈ J,
      ∃ c : LineOf l (plots I M), PlotFall (geometryOf g).connection c ∧
        (plotSpeed (complete_sheaf _) c).app (instant l m) = q ∧
        ∀ (D : Set ℝ) (k : IsOpen D), IsPreconnected D → ∀ (n : a ∈ D)
          (d : LineOf k (plots I M)), PlotFall (geometryOf g).connection d →
          (plotSpeed (complete_sheaf _) d).app (instant k n) = q →
            ∃ sub : D ⊆ J, d = c.comp (Motion.cut l k sub) := by
  let r := realEquiv (path_local (glued I M))
  obtain ⟨J,l,con,m,z,e,h,u⟩ := maximal_fall g a (r.symm q)
  obtain ⟨c,hc,p⟩ := h.plot (separated I M) (probe_separated I M) l
  refine ⟨J,l,con,m,c,hc,(p a m).trans ?_,?_⟩
  · rw [e]
    exact r.apply_symm_apply _
  intro D k b n d hd j
  obtain ⟨v,pv⟩ := represent_speed d n
  have hv : Falls (connection g) D v := PlotFall.falls (separated I M) hd pv
  have i : v a = r.symm q := r.injective (((pv a n).symm.trans j).trans (r.apply_symm_apply q).symm)
  obtain ⟨sub,eq⟩ := u D k b n v i hv
  refine ⟨sub,?_⟩
  have sep : ProbeSeparated (plots I M) :=
    sheaf_separated (probe_separated I M) (unit_local _) (complete_sheaf _)
  have y := (PlotParallel.bases hc p).cutTo k sub
  apply Represents.unique sep (PlotParallel.bases hd pv)
  intro t ht
  unfold bases
  rw [← eq ht]
  exact y t ht

end GR.Synthetic.Motion
