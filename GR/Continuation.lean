import GR.UniqueEvolution

/-!
# Maximal evolution by gluing compatible local solutions

The state type may depend on time. A law only reads the germ of the
section. Given uniqueness on open intervals, a solution through a
specified point extends uniquely to the union of its intervals of
existence. This statement allows finite-time blowup.
-/
noncomputable section
namespace GR.Evolution
open Set Filter
open scoped Topology
universe u

structure Interval (J : Set ℝ) where
  carrier : Set ℝ
  opened : IsOpen carrier
  connected : IsPreconnected carrier
  sub : carrier ⊆ J

variable {J : Set ℝ} {E : ℝ → Type u}

def Interval.meet (I K : Interval J) : Interval J :=
  ⟨I.carrier ∩ K.carrier,I.opened.inter K.opened,
    (I.connected.ordConnected.inter K.connected.ordConnected).isPreconnected,
    fun _ h => I.sub h.1⟩

def Interval.join (I K : Interval J) (t : ℝ) (hi : t ∈ I.carrier) (hk : t ∈ K.carrier) :
    Interval J :=
  ⟨I.carrier ∪ K.carrier,I.opened.union K.opened,
    IsPreconnected.union t hi hk I.connected K.connected,union_subset I.sub K.sub⟩

structure Law (J : Set ℝ) (E : ℝ → Type u) where
  holds : (∀ t, E t) → ℝ → Prop
  locality {v w : ∀ t, E t} {a : ℝ} : (∀ᶠ t in 𝓝 a, v t = w t) → holds v a → holds w a
  unique (I : Interval J) {v w : ∀ t, E t}
    (_ : ∀ t ∈ I.carrier, holds v t) (_ : ∀ t ∈ I.carrier, holds w t)
    {a : ℝ} (_ : a ∈ I.carrier) (_ : v a = w a) : ∀ t ∈ I.carrier, v t = w t

namespace Law
variable (P : Law J E) (a : ℝ) (x : E a)

structure Solution (I : Interval J) where
  state : ∀ t, E t
  law : ∀ t ∈ I.carrier, P.holds state t

structure Through extends Interval J where
  curve : P.Solution toInterval
  start : a ∈ carrier
  initial : curve.state a = x

def domain : Set ℝ := {t | ∃ g : P.Through a x, t ∈ g.carrier}

variable {P a x}

theorem Through.agree (g h : P.Through a x) (t : ℝ) (m : t ∈ g.carrier) (n : t ∈ h.carrier) :
    g.curve.state t = h.curve.state t :=
  P.unique (g.toInterval.meet h.toInterval) (v:=g.curve.state) (w:=h.curve.state)
    (fun r hr => g.curve.law r hr.1) (fun r hr => h.curve.law r hr.2)
    ⟨g.start,h.start⟩ (g.initial.trans h.initial.symm) t ⟨m,n⟩

theorem Through.subset (g : P.Through a x) : g.carrier ⊆ P.domain a x := fun _ ht => ⟨g,ht⟩

theorem Through.domain_open (_g : P.Through a x) : IsOpen (P.domain a x) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨h,m⟩
  exact mem_of_superset (h.opened.mem_nhds m) h.subset

theorem Through.connected_domain (_g : P.Through a x) : IsPreconnected (P.domain a x) := by
  apply isPreconnected_iff_ordConnected.mpr
  constructor
  rintro s ⟨b,hb⟩ t ⟨c,hc⟩ r hr
  have h := (IsPreconnected.union a b.start c.start b.connected c.connected).ordConnected
  exact (h.out (Or.inl hb) (Or.inr hc) hr).elim
    (fun m => b.subset m) (fun m => c.subset m)

def Through.full (g : P.Through a x) : Interval J :=
  ⟨P.domain a x,g.domain_open,g.connected_domain,by rintro _ ⟨b,hb⟩; exact b.sub hb⟩

def Through.stateOn (g : P.Through a x) (t : ℝ) : E t := by
  classical
  exact if h : t ∈ P.domain a x then h.choose.curve.state t else g.curve.state t

theorem Through.state_agree (g h : P.Through a x) (t : ℝ) (ht : t ∈ h.carrier) :
    g.stateOn t = h.curve.state t := by
  have d := h.subset ht
  unfold stateOn
  rw [dite_eq_left d]
  exact Through.agree _ _ t d.choose_spec ht

def Through.maximal (g : P.Through a x) : P.Through a x where
  toInterval := g.full
  curve := {
    state := g.stateOn
    law := by
      rintro t ⟨h,ht⟩
      exact P.locality (v:=h.curve.state)
        (eventually_of_mem (h.opened.mem_nhds ht) fun r hr => (g.state_agree h r hr).symm)
        (h.curve.law t ht) }
  start := g.subset g.start
  initial := (g.state_agree g a g.start).trans g.initial

theorem Through.maximal_spec (g h : P.Through a x) :
    h.carrier ⊆ g.maximal.carrier ∧ ∀ t ∈ h.carrier, g.maximal.curve.state t = h.curve.state t :=
  ⟨h.subset,g.state_agree h⟩

end Law
end GR.Evolution
