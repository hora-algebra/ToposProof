import GR.CurveEquation

/-!
# Maximal geodesics of an intrinsic connector in an open chart

Initial data are a single infinitesimal path over the real stage.
Every other geodesic with this datum is a restriction of the maximal
one. The restriction statement holds at all generalized instants.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Fan Set Filter
open scoped ContDiff
variable {I : Type} [Fintype I] {U : Domain I} {J L : Set ℝ}
  {o : IsOpen J} {l : IsOpen L} {Γ : Symbols U}
  {x v : ℝ → Vec I} {c : LineOf o (openSpace U)}

theorem Geodesic.congr (h : Geodesic Γ J x v) (o : IsOpen J)
    {y w : ℝ → Vec I} (e : EqOn y x J) (k : EqOn w v J) : Geodesic Γ J y w := by
  intro t m
  rw [e m,k m]
  exact ⟨(h t m).1, (h t m).2.1.congr_of_eventuallyEq (e.eventuallyEq_of_mem (o.mem_nhds m)),
    (h t m).2.2.congr_of_eventuallyEq (k.eventuallyEq_of_mem (o.mem_nhds m))⟩

theorem Geodesic.asLine (h : Geodesic Γ J x v) (o : IsOpen J) :
    ∃ c : LineOf o (openSpace U), FreeFall (Grid.connect Γ) c ∧
      EqOn (track c).path x J ∧ EqOn (speed c).field v J := by
  let a : Curve U J := ⟨x,fun _ m => (h _ m).1,(h.smooth o).1⟩
  have e : EqOn (track (a.asLine o)).path x J := a.asLine_track o
  have k : EqOn (speed (a.asLine o)).field v J := by
    intro t m
    exact (speed_eq _ m).trans ((e.eventuallyEq_of_mem (o.mem_nhds m)).deriv_eq.trans
      (h t m).2.1.deriv)
  exact ⟨a.asLine o,(freeFall_equation Γ _).mpr (h.congr o e k),e,k⟩

def cut (o : IsOpen J) (l : IsOpen L) (sub : L ⊆ J) : Morph (Time l) (Time o) :=
  includeOpen (fun _ h => sub h)

theorem track_restriction (c : LineOf o (openSpace U)) (l : IsOpen L) (sub : L ⊆ J) :
    EqOn (track (c.comp (cut o l sub))).path (track c).path L := by
  intro t m
  rw [track_eq _ m,track_eq _ (sub m)]
  rfl

theorem initial_iff {a : ℝ} (m : a ∈ J) (z : Pt U body.tangent) :
    (velocity o c).app (instant o m) = z ↔
      (track c).path a = ((chartTangent U).component body z).1.val ∧
      (speed c).field a = ((chartTangent U).component body z).2 := by
  rw [← ((chartTangent U).component body).injective.eq_iff,Prod.ext_iff,
    track_eq c m,(speed c).field_eq m]
  change (T.projection (openSpace U)).app ((velocity o c).app (instant o m)) = _ ∧ _ ↔ _
  rw [velocity_foot,Subtype.ext_iff]
  rfl

theorem intrinsic_maximal (Γ : Symbols U) (a : ℝ) (z : Pt U body.tangent) :
    ∃ J : Set ℝ, ∃ o : IsOpen J, IsPreconnected J ∧ ∃ m : a ∈ J,
      ∃ c : LineOf o (openSpace U), FreeFall (Grid.connect Γ) c ∧
        (velocity o c).app (instant o m) = z ∧
        ∀ (L : Set ℝ) (l : IsOpen L), IsPreconnected L → ∀ (n : a ∈ L)
          (d : LineOf l (openSpace U)), FreeFall (Grid.connect Γ) d →
          (velocity l d).app (instant l n) = z →
            ∃ sub : L ⊆ J, d = c.comp (cut o l sub) := by
  let p := ((chartTangent U).component body z).1
  let q := ((chartTangent U).component body z).2
  obtain ⟨D,hD,con,m,y,u,b,e,g,full⟩ := maximal_geodesic Γ a (realPoint p) q
  obtain ⟨v,hv,r,s⟩ := g.asLine hD
  refine ⟨D,hD,con,m,v,hv,(initial_iff m z).mpr ⟨(r m).trans b,(s m).trans e⟩,?_⟩
  intro V hV k n d hd j
  obtain ⟨ip,iv⟩ := (initial_iff n z).mp j
  obtain ⟨sub,agree,_⟩ := full V hV k n _ _ ip iv ((freeFall_equation Γ d).mp hd)
  exact ⟨sub,track_ext (fun t ht => (agree ht).symm.trans
    (((r (sub ht)).symm).trans ((track_restriction v hV sub) ht).symm))⟩

end GR.Synthetic.Motion
