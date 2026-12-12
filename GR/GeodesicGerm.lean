import GR.ManifoldPaths

/-!
# Geodesic germs

A state is one path with an infinitesimal parameter. Locally in
ordinary time the states must be the velocity of an intrinsic
geodesic. One can read them in any chart containing their bases.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth GR.Smooth.Manifold GR.Evolution Spacetime Set Filter
open scoped ContDiff _root_.Manifold Topology
universe u
variable {X : Space.{u}} {J : Set ℝ} {o : IsOpen J} {K : Connector X}
  {z w : ℝ → (T X).obj body} {a : ℝ}

def bases (X : Space.{u}) (z : ℝ → (T X).obj body) : ℝ → X.obj body :=
  fun t => (T.projection X).app (z t)

def FallsAt (K : Connector X) (z : ℝ → (T X).obj body) (a : ℝ) :=
  ∃ D : Set ℝ, ∃ l : IsOpen D, a ∈ D ∧ ∃ c : LineOf l X,
    FreeFall K c ∧ Presents (velocity l c) z

def Falls (K : Connector X) (J : Set ℝ) (z : ℝ → (T X).obj body) :=
  ∀ t ∈ J, FallsAt K z t

theorem Presents.bases {c : LineOf o X} (h : Presents (velocity o c) z) :
    Presents c (Motion.bases X z) :=
  fun _ m => (velocity_foot c _).symm.trans (congrArg (T.projection X).app (h _ m))

theorem FallsAt.locality (h : FallsAt K z a) (e : z =ᶠ[𝓝 a] w) : FallsAt K w a := by
  obtain ⟨D,l,m,c,h,p⟩ := h
  obtain ⟨B,b,k⟩ := interval_inside (inter_mem e (l.mem_nhds m))
  exact ⟨_,B.opened,b,_,h.cutTo B.opened B.sub,
    fun t ht => (p _ (B.sub ht)).trans (k ht)⟩

theorem Falls.smooth (h : Falls K J z) : SmoothPath X J (bases X z) := by
  intro t m
  obtain ⟨D,l,b,c,_,p⟩ := h t m
  exact ⟨D,l,b,c,p.bases⟩

theorem Falls.parallel (h : Falls K J z) (t : ℝ) (m : t ∈ J) :
    ParallelAt K (bases X z) (fun r => ⟨z r,rfl⟩) t := by
  obtain ⟨D,l,b,c,k,p⟩ := h t m
  exact ⟨D,l,b,c,p.bases,speed c,k,p⟩

theorem FreeFall.realize {c : LineOf o X} (h : FreeFall K c) (m : a ∈ J) :
    ∃ z, Falls K J z ∧ z a = (velocity o c).app (instant o m) := by
  classical
  let z (t : ℝ) := if k : t ∈ J then (velocity o c).app (instant o k)
    else (velocity o c).app (instant o m)
  have p : Presents (velocity o c) z := fun _ k => by unfold z; rw [dite_eq_left k]
  exact ⟨z,fun _ b => ⟨_,o,b,c,h,p⟩,(p a m).symm⟩

variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {g : MetricTensor (glued I M)} {v : ℝ → (T (glued I M)).obj body}

def position (I : Type) [Fintype I] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
    (v : ℝ → (T (glued I M)).obj body) := forget ∘ bases (glued I M) v

theorem FallsAt.continuous (h : FallsAt (connection g) v a) :
    ContinuousAt (position I v) a := by
  obtain ⟨D,l,b,c,_,p⟩ := h
  exact p.bases.smooth.continuousOn.continuousAt (l.mem_nhds b)

theorem FallsAt.chart (h : FallsAt (connection g) v a) (q : M)
    (hq : position I v a ∈ (localChart I q).source) :
    ∃ D : Set ℝ, ∃ l : IsOpen D, a ∈ D ∧ ∃ y : LineOf l (chartSpace I q),
      FreeFall (chartK g q) y ∧ Presents ((T.map (into I q)).comp (velocity l y)) v := by
  obtain ⟨D,l,b,c,k,p⟩ := h
  let S := D ∩ position I v ⁻¹' (localChart I q).source
  have s : IsOpen S := p.bases.smooth.continuousOn.isOpen_inter_preimage l (localChart I q).open_source
  have sub : S ⊆ D := inter_subset_left
  obtain ⟨y,u⟩ := path_in_chart s (p.bases.smooth.mono sub) q (fun _ r => r.2)
  have e := u.unique (probe_separated I M) (p.bases.cutTo s sub)
  refine ⟨S,s,⟨b,hq⟩,y,?_,?_⟩
  · apply (freeFall_through (into I q) (fun x => push_bijective x) (chartK_intertwines g q)).mp
    rw [e]
    exact k.cutTo s sub
  · change Presents (velocity s ((into I q).comp y)) v
    rw [e]
    exact fun t m => p t (sub m)

end GR.Synthetic.Motion
