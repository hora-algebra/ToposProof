import GR.CurveRestriction

/-!
# A local parallelism law independent of the chosen representative

The state at time t is a tangent at x(t). Locally it must come from a
horizontal map on all stages. Real separatedness of maps and uniqueness
on a represented interval imply uniqueness on any connected interval,
even when no single chart contains the curve.
-/
noncomputable section
namespace GR.Synthetic.Motion
open Fan GR.Evolution Set Filter
open scoped Topology
universe u
variable {X : Space.{u}} {J L : Set ℝ} {o : IsOpen J}
  {c : LineOf o X} {K : Connector X} {x : ℝ → X.obj body} {a : ℝ}

abbrev Over (X : Space.{u}) (x : ℝ → X.obj body) (t : ℝ) := TangentAt X (x t)

def Fields (K : Connector X) (x : ℝ → X.obj body) (v : ∀ t, Over X x t)
    (c : LineOf o X) :=
  Presents c x ∧ ∃ w : Along c, Horizontal K w ∧ ∀ t, ∀ h : t ∈ J, w.val.app (instant o h) = (v t).val

def ParallelAt (K : Connector X) (x : ℝ → X.obj body) (v : ∀ t, Over X x t) (a : ℝ) :=
  ∃ D : Set ℝ, ∃ h : IsOpen D, a ∈ D ∧ ∃ c : LineOf h X, Fields K x v c

def ChartTransport (K : Connector X) : Prop :=
  ∀ ⦃D : Set ℝ⦄ ⦃l : IsOpen D⦄ (d : LineOf l X), IsPreconnected D → Transportable K d

variable {v z : ∀ t, Over X x t}

theorem Fields.cutTo (h : Fields K x v c) (l : IsOpen L) (sub : L ⊆ J) :
    Fields K x v (c.comp (cut o l sub)) := by
  obtain ⟨p,w,u,k⟩ := h
  exact ⟨p.cutTo l sub,w.cutTo l sub,u.cutTo l sub,fun t m => k t (sub m)⟩

theorem ParallelAt.locality (h : ParallelAt K x v a) (e : ∀ᶠ t in 𝓝 a, v t = z t) :
    ParallelAt K x z a := by
  obtain ⟨D,l,m,c,h⟩ := h
  obtain ⟨B,b,k⟩ := interval_inside (inter_mem e (l.mem_nhds m))
  obtain ⟨p,w,u,r⟩ := h.cutTo B.opened B.sub
  exact ⟨_,B.opened,b,_,p,w,u,fun t ht => (r t ht).trans (congrArg Subtype.val (k ht))⟩

theorem Fields.unique (h : Fields K x v c) (k : Fields K x z c) (tr : Transportable K c)
    (m : a ∈ J) (e : v a = z a) : ∀ t ∈ J, v t = z t := by
  obtain ⟨_,w,u,r⟩ := h
  obtain ⟨_,q,s,d⟩ := k
  have j : w.atPoint (instant o m) = q.atPoint (instant o m) :=
    Subtype.ext ((r a m).trans ((congrArg Subtype.val e).trans (d a m).symm))
  obtain rfl := tr.determined m u s j
  exact fun t ht => Subtype.ext ((r t ht).symm.trans (d t ht))

theorem local_parallel_unique (sep : ProbeSeparated X) (tr : ChartTransport K)
    (h : ParallelAt K x v a) (k : ParallelAt K x z a) :
    ∃ S ∈ 𝓝 a, ∀ b ∈ S, v b = z b → ∀ r ∈ S, v r = z r := by
  obtain ⟨V,l,m,c,h⟩ := h
  obtain ⟨W,p,n,d,k⟩ := k
  obtain ⟨B,b,s⟩ := interval_inside (inter_mem (l.mem_nhds m) (p.mem_nhds n))
  have hx := h.cutTo B.opened s
  have hy := k.cutTo B.opened B.sub
  rw [hy.1.unique sep hx.1] at hy
  exact ⟨B.carrier,B.opened.mem_nhds b,fun _ hb => hx.unique hy (tr _ B.connected) hb⟩

def parallelLaw (sep : ProbeSeparated X) (tr : ChartTransport K)
    (J : Set ℝ) (x : ℝ → X.obj body) : Law J (Over X x) where
  holds := ParallelAt K x
  locality e h := h.locality e
  unique B _ _ h k _ m e := constant_locally B.opened B.connected m e fun t ht =>
    local_parallel_unique sep tr (h t ht) (k t ht)

end GR.Synthetic.Motion
