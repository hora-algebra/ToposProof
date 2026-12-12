import GR.GeodesicGerm

/-!
# Unique maximal geodesics on a Hausdorff synthetic spacetime

Starting with any infinitesimal path, the local geodesic extends
to a unique maximal open interval, across changes of chart. The
Hausdorff hypothesis is used to separate different limiting bases.
The interval need not be all of the real line.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth GR.Smooth.Manifold GR.Evolution Spacetime Set Filter
open scoped ContDiff _root_.Manifold Topology
universe u
variable {I : Type} [Fintype I] {J : Set ℝ} {o : IsOpen J} {a : ℝ}

theorem chart_unique {U : Domain I} {Γ : Symbols U} {c d : LineOf o (openSpace U)}
    (h : FreeFall (Grid.connect Γ) c) (k : FreeFall (Grid.connect Γ) d)
    (con : IsPreconnected J) (m : a ∈ J)
    (e : (velocity o c).app (instant o m) = (velocity o d).app (instant o m)) : c = d := by
  obtain ⟨x,v⟩ := (initial_iff m _).mp e
  obtain ⟨y,w⟩ := (initial_iff (c:=d) m _).mp (Eq.refl ((velocity o d).app (instant o m)))
  exact track_ext (((freeFall_equation _ _).mp h).unique ((freeFall_equation _ _).mp k)
    o con m (x.trans y.symm) (v.trans w.symm)).1

variable [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {g : MetricTensor (glued I M)} {v w : ℝ → (T (glued I M)).obj body}

theorem FallsAt.common (h : FallsAt (connection g) v a) (k : FallsAt (connection g) w a)
    (e : position I v a = position I w a) :
    ∃ S ∈ 𝓝 a, ∀ b ∈ S, v b = w b → ∀ r ∈ S, v r = w r := by
  let q := position I v a
  obtain ⟨D,l,m,c,hc,p⟩ := h.chart q (mem_chart_source _ _)
  obtain ⟨E,r,n,d,hd,u⟩ := k.chart q (by rw [← e]; exact mem_chart_source _ _)
  obtain ⟨B,b,s⟩ := interval_inside (inter_mem (l.mem_nhds m) (r.mem_nhds n))
  refine ⟨B.carrier,B.opened.mem_nhds b,?_⟩
  intro t ht j
  have same := chart_unique (hc.cutTo B.opened s) (hd.cutTo B.opened B.sub)
    B.connected ht (into_injective q ((p t (s ht)).trans (j.trans (u t (B.sub ht)).symm)))
  intro z hz
  exact (p z (s hz)).symm.trans ((congrArg (fun y : LineOf B.opened (chartSpace I q) =>
    (into I q).app ((velocity B.opened y).app (instant B.opened hz))) same).trans (u z (B.sub hz)))

variable [T2Space M]

theorem FallsAt.agreement (h : FallsAt (connection g) v a) (k : FallsAt (connection g) w a) :
    ∃ S ∈ 𝓝 a, ∀ b ∈ S, v b = w b → ∀ r ∈ S, v r = w r := by
  by_cases e : position I v a = position I w a
  · exact h.common k e
  exact ⟨_,(h.continuous.ne_iff_eventually_ne k.continuous).mp e,fun _ b i =>
    False.elim (b (congrArg (fun z => forget ((T.projection (glued I M)).app z)) i))⟩

def geodesicLaw (g : MetricTensor (glued I M)) :
    Law univ (fun _ => (T (glued I M)).obj body) where
  holds := FallsAt (connection g)
  locality e h := h.locality e
  unique B _ _ h k _ m e := constant_locally B.opened B.connected m e fun t ht =>
    (h t ht).agreement (k t ht)

theorem maximal_fall (g : MetricTensor (glued I M)) (a : ℝ) (q : (T (glued I M)).obj body) :
    ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ a ∈ J ∧
      ∃ z, z a = q ∧ Falls (connection g) J z ∧
        ∀ (D : Set ℝ), IsOpen D → IsPreconnected D → a ∈ D →
          ∀ w, w a = q → Falls (connection g) D w → D ⊆ J ∧ EqOn z w D := by
  obtain ⟨J,o,k,m,c,h,v⟩ := local_fall g a q
  obtain ⟨z,hz,e⟩ := h.realize m
  let r : (geodesicLaw g).Through a q :=
    ⟨⟨J,o,k,subset_univ _⟩,⟨z,hz⟩,m,e.trans v⟩
  refine ⟨_,r.maximal.opened,r.maximal.connected,r.maximal.start,_,
    r.maximal.initial,r.maximal.curve.law,?_⟩
  intro D l b n w i f
  obtain ⟨sub,t⟩ := r.maximal_spec ⟨⟨D,l,b,subset_univ _⟩,⟨w,f⟩,n,i⟩
  exact ⟨sub,fun _ j => t _ j⟩

end GR.Synthetic.Motion
