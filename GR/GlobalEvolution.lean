import GR.Continuation

/-!
# A criterion for existence on the entire time interval

Each time must have a neighbourhood on which one can solve from
every initial value at every starting time in that neighbourhood.
The neighbourhood need not be uniform in time. A linear system has
this property by invertibility of its local fundamental matrix.
-/
noncomputable section
namespace GR.Evolution.Law
open Set Filter
open scoped Topology
universe u
variable {J : Set ℝ} {E : ℝ → Type u} {P : Law J E} {a : ℝ} {x : E a}

theorem Through.grow (g : P.Through a x) {I : Interval J} (v : P.Solution I)
    {t : ℝ} (ht : t ∈ g.carrier) (hit : t ∈ I.carrier) (e : v.state t = g.curve.state t) :
    I.carrier ⊆ P.domain a x := by
  classical
  let u (r : ℝ) := if r ∈ g.carrier then g.curve.state r else v.state r
  have left (r : ℝ) (hr : r ∈ g.carrier) : u r = g.curve.state r := ite_eq_left hr
  have right (r : ℝ) (hr : r ∈ I.carrier) : u r = v.state r := by
    by_cases m : r ∈ g.carrier
    · rw [left r m]
      exact P.unique (g.toInterval.meet I) (v:=g.curve.state) (w:=v.state)
        (fun s h => g.curve.law s h.1) (fun s h => v.law s h.2)
        ⟨ht,hit⟩ e.symm r ⟨m,hr⟩
    exact ite_eq_right m
  let w : P.Through a x := {
    toInterval := g.toInterval.join I t ht hit
    curve := {
      state := u
      law := by
        rintro r (m|m)
        · exact P.locality (v:=g.curve.state)
            (eventually_of_mem (g.opened.mem_nhds m) fun s h => (left s h).symm) (g.curve.law r m)
        · exact P.locality (v:=v.state)
            (eventually_of_mem (I.opened.mem_nhds m) fun s h => (right s h).symm) (v.law r m) }
    start := Or.inl g.start
    initial := (left a g.start).trans g.initial }
  exact fun _ h => w.subset (Or.inr h)

def Regular (P : Law J E) : Prop :=
  ∀ t ∈ J, ∃ I : Interval J, t ∈ I.carrier ∧
    ∀ b ∈ I.carrier, ∀ y : E b, ∃ v : P.Solution I, v.state b = y

theorem Through.entire (g : P.Through a x) (reg : P.Regular) (c : IsPreconnected J) :
    P.domain a x = J := by
  apply Set.Subset.antisymm g.full.sub
  apply c.subset_of_closure_inter_subset g.domain_open ⟨a,g.sub g.start,g.subset g.start⟩
  rintro t ⟨h,ht⟩
  obtain ⟨I,m,loc⟩ := reg t ht
  obtain ⟨b,⟨w,hw⟩,hb⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (eventually_mem_set.mpr (I.opened.mem_nhds m))).exists
  obtain ⟨v,e⟩ := loc b hb (w.curve.state b)
  exact w.grow v hw hb e m

theorem global_exists (reg : P.Regular) (c : IsPreconnected J) (m : a ∈ J) (x : E a) :
    ∃ v : ∀ t, E t, v a = x ∧ ∀ t ∈ J, P.holds v t := by
  obtain ⟨I,k,loc⟩ := reg a m
  obtain ⟨v,hv⟩ := loc a k x
  let g : P.Through a x := ⟨I,v,k,hv⟩
  have d : g.maximal.carrier = J := g.entire reg c
  exact ⟨_,g.maximal.initial,fun t ht => g.maximal.curve.law t (d.symm ▸ ht)⟩

end GR.Evolution.Law
