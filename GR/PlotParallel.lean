import GR.TangentReality

/-!
# Parallel fields on sheaf curves and their local representatives

A single path-valued plot is parallel if and only if its real
values are locally represented by horizontal fields on all stages.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Formal Spacetime Fan Set
open scoped ContDiff _root_.Manifold
variable {X : Space.{0}} {J : Set ℝ} {o : IsOpen J}
  {c : LineOf o (complete X)} {w : LineOf o (sheafT X)}
  {K : Connector X} {x : ℝ → X.obj body} {v : ∀ t, Over X x t}

theorem plot_parallel_iff (s : Separated X) (sep : ProbeSeparated X) (ts : ProbeSeparated (T X))
    (p : Represents (unitMap X) c x) (r : Represents (pathUnit X) w (fun t => (v t).val)) :
    PlotParallel (connectionOf K) c w ↔ ∀ t ∈ J, ParallelAt K x v t := by
  have cs : ProbeSeparated (complete X) := sheaf_separated sep (unit_local _) (complete_sheaf _)
  have ws : ProbeSeparated (sheafT X) := sheaf_separated ts (path_local _) (path_sheaf _)
  constructor
  · intro h t m
    obtain ⟨D,l,i,b,d,e⟩ := lift_time (path_local X) w m
    let a := (T.projection X).comp d
    let z : Along a := ⟨d,fun _ => rfl⟩
    have y (u : ℝ) (k : u ∈ D) : d.app (instant l k) = (v u).val :=
      (realEquiv (path_local X)).injective
        ((congrArg (fun f => f.app (instant l k)) e).trans (r u (i k)))
    have j : Presents a x := fun u k =>
      (congrArg (T.projection X).app (y u k)).trans (v u).property
    have aeq : c.comp (Motion.cut o l i) = (unitMap X).comp a :=
      Represents.unique cs (p.cutTo l i) (fun _ k => congrArg (unitMap X).app (j _ k))
    have u := h.cutTo l i
    rw [← e,aeq] at u
    exact ⟨D,l,b,a,j,z,(parallel_plot s z).mp u,y⟩
  intro h
  apply parallel_local
  intro t m
  obtain ⟨D,l,b,d,j,z,u,y⟩ := h t m
  let B := D ∩ J
  let k := l.inter o
  have i : B ⊆ J := inter_subset_right
  have a : B ⊆ D := inter_subset_left
  have e : c.comp (Motion.cut o k i) = (unitMap X).comp (d.comp (Motion.cut l k a)) :=
    Represents.unique cs (p.cutTo k i) (fun _ n => congrArg (unitMap X).app (j _ (a n)))
  have f : w.comp (Motion.cut o k i) = (pathUnit X).comp (z.cutTo k a).val :=
    Represents.unique ws (r.cutTo k i) (fun _ n => congrArg (pathUnit X).app (y _ (a n)))
  refine ⟨B,k,i,⟨b,m⟩,?_⟩
  rw [e,f]
  exact (parallel_plot s _).mpr (u.cutTo k a)

theorem parallel_smooth {K : Connector X} (h : ∀ t ∈ J, ParallelAt K x v t) :
    SmoothPath (T X) J (fun t => (v t).val) := by
  intro t m
  obtain ⟨D,l,b,_,_,z,_,y⟩ := h t m
  exact ⟨D,l,b,z.val,y⟩

theorem read_curve {Y : Space.{1}} {f : Morph X Y} (h : LocalIso f)
    (d : LineOf o Y) {a : ℝ} (m : a ∈ J) : ∃ y, Represents f d y := by
  classical
  let r := realEquiv h
  refine ⟨fun t => r.symm (if k : t ∈ J then d.app (instant o k) else d.app (instant o m)),?_⟩
  intro t ht
  dsimp only
  erw [dite_eq_left ht]
  exact (r.apply_symm_apply _).symm

theorem read_along (p : Represents (unitMap X) c x) (h : (atZero _).comp w = c)
    {a : ℝ} (m : a ∈ J) :
    ∃ v : ∀ t, Over X x t, Represents (pathUnit X) w (fun t => (v t).val) := by
  classical
  obtain ⟨u,e⟩ := read_curve (path_local X) w m
  have j (t : ℝ) (k : t ∈ J) : (T.projection X).app (u t) = x t := by
    apply (realEquiv (unit_local X)).injective
    exact (path_base (X:=X) (A:=body) (u t)).symm.trans
      ((congrArg (atZero _).app (e t k).symm).trans
      ((congrArg (fun f => f.app (instant o k)) h).trans (p t k)))
  refine ⟨fun t => if k : t ∈ J then ⟨u t,j t k⟩ else zeroPath (x t),?_⟩
  intro t ht
  dsimp only
  erw [dite_eq_left ht]
  exact e t ht

end GR.Synthetic.Motion
