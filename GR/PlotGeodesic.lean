import GR.PlotVelocity

/-!
# Geodesics as single curves into the sheaf

Equations in the path sheaf are local in time. The velocity of a
single plot satisfying that equation gives a geodesic in the germ
formulation. Conversely a solution of the germ formulation gives
a single plot satisfying the internal equation, with exactly those
velocities.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Formal Set
variable {X : Space.{0}} {J : Set ℝ} {o : IsOpen J}
  {c : LineOf o (complete X)} {w : LineOf o (sheafT X)}
  {K : Connector X} {v : ℝ → (T X).obj body}

theorem parallel_local {L : Connection X} (h : ∀ t ∈ J,
    ∃ (D : Set ℝ) (l : IsOpen D) (i : D ⊆ J), t ∈ D ∧
      PlotParallel L (c.comp (Motion.cut o l i)) (w.comp (Motion.cut o l i))) :
    PlotParallel L c w := by
  constructor
  · apply time_local_eq (complete_sheaf X)
    intro t m
    obtain ⟨D,l,i,b,k⟩ := h t m
    exact ⟨D,l,i,b,k.1⟩
  apply time_local_eq (path_sheaf X)
  intro t m
  obtain ⟨D,l,i,b,k⟩ := h t m
  exact ⟨D,l,i,b,k.2⟩

theorem PlotParallel.bases {L : Connection X} (h : PlotParallel L c w)
    (p : Represents (pathUnit X) w v) :
    Represents (unitMap X) c (Motion.bases X v) := by
  intro t m
  rw [← h.1]
  exact (congrArg (atZero _).app (p _ m)).trans (path_base (X:=X) (A:=body) (v t))

theorem PlotFall.falls (s : Separated X) (h : PlotFall (connectionOf K) c)
    (p : Represents (pathUnit X) (plotSpeed (complete_sheaf X) c) v) : Falls K J v := by
  intro t m
  obtain ⟨D,l,i,b,d,e⟩ := lift_time (unit_local X) c m
  have a := h.cutTo l i
  rw [← e] at a
  refine ⟨D,l,b,d,(fall_plot s).mp a,?_⟩
  intro r k
  apply (realEquiv (path_local X)).injective
  exact (congrArg (fun z => (plotSpeed (complete_sheaf X) z).app (instant l k)) e).trans
    (p r (i k))

theorem Falls.plot (s : Separated X) (sep : ProbeSeparated X) (o : IsOpen J) (h : Falls K J v) :
    ∃ c : LineOf o (complete X), PlotFall (connectionOf K) c ∧
      Represents (pathUnit X) (plotSpeed (complete_sheaf X) c) v := by
  obtain ⟨c,p,_⟩ := plot_of_smooth o sep (unit_local X) (complete_sheaf X) h.smooth
  have r : ProbeSeparated (complete X) := sheaf_separated sep (unit_local X) (complete_sheaf X)
  have near (t : ℝ) (m : t ∈ J) : ∃ (D : Set ℝ) (l : IsOpen D) (i : D ⊆ J), t ∈ D ∧
      ∃ d : LineOf l X, c.comp (Motion.cut o l i) = (unitMap X).comp d ∧ FreeFall K d ∧
        Presents (velocity l d) v := by
    obtain ⟨V,k,b,d,a,u⟩ := h t m
    let D := V ∩ J
    let l := k.inter o
    have j : D ⊆ V := inter_subset_left
    have i : D ⊆ J := inter_subset_right
    have y := u.bases.cutTo l j
    refine ⟨D,l,i,⟨b,m⟩,d.comp (Motion.cut k l j),?_,a.cutTo l j,fun _ w => u _ (j w)⟩
    exact Represents.unique r (p.cutTo l i) (fun _ w => congrArg (unitMap X).app (y _ w))
  refine ⟨c,parallel_local ?_,?_⟩
  · intro t m
    obtain ⟨D,l,i,b,d,e,k,_⟩ := near t m
    refine ⟨D,l,i,b,?_⟩
    change PlotFall (connectionOf K) (c.comp (Motion.cut o l i))
    rw [e]
    exact (fall_plot s).mpr k
  intro t m
  obtain ⟨D,l,i,b,d,e,_,u⟩ := near t m
  exact (congrArg (fun z => (plotSpeed (complete_sheaf X) z).app (instant l b)) e).trans
    (congrArg (pathUnit X).app (u t b))

end GR.Synthetic.Motion
