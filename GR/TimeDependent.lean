import GR.GlobalEvolution

/-!
# Nonautonomous equations

Adding the clock as one coordinate realizes the nonautonomous
equation as a smooth autonomous system. Its solutions are smooth,
unique on every connected open interval and locally defined.
-/
noncomputable section
namespace GR.Evolution
open Set Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : Set ℝ} {f : ℝ → E → E} {u v : ℝ → E}

def cylinder (J : Set ℝ) : Set (ℝ × E) := Prod.fst ⁻¹' J
def withTime (f : ℝ → E → E) (z : ℝ × E) : ℝ × E := (1,f z.1 z.2)
def graph (u : ℝ → E) (t : ℝ) : ℝ × E := (t,u t)

theorem time_smooth (s : ContDiffOn ℝ ∞ (Function.uncurry f) (cylinder J)) :
    ContDiffOn ℝ ∞ (withTime f) (cylinder J) := contDiffOn_const.prodMk s

def Evolves (f : ℝ → E → E) (u : ℝ → E) (t : ℝ) := HasDerivAt u (f t (u t)) t

theorem graph_solves {L : Set ℝ} (m : L ⊆ J) (h : ∀ t ∈ L, Evolves f u t) :
    Solves (cylinder J) (withTime f) L (graph u) :=
  fun t ht => ⟨m ht,(hasDerivAt_id' t).prodMk (h t ht)⟩

def evolution (o : IsOpen J) (s : ContDiffOn ℝ ∞ (Function.uncurry f) (cylinder J)) :
    Law J (fun _ => E) where
  holds := Evolves f
  locality {v w a} e h := by
    change HasDerivAt w (f a (w a)) a
    rw [← e.self_of_nhds]
    exact HasDerivAt.congr_of_eventuallyEq h (EventuallyEq.symm e)
  unique I _ _ hv hw a m e t ht := by
    have k := (graph_solves I.sub hv).unique (graph_solves I.sub hw) (time_smooth s)
      (o.preimage continuous_fst) I.opened I.connected m (Prod.ext rfl e) ht
    exact congrArg Prod.snd k

theorem evolution_smooth (o : IsOpen J) (s : ContDiffOn ℝ ∞ (Function.uncurry f) (cylinder J))
    (h : ∀ t ∈ J, Evolves f u t) : ContDiffOn ℝ ∞ u J :=
  ((graph_solves (Subset.refl J) h).smooth (time_smooth s) o).snd

theorem evolution_local [CompleteSpace E] (o : IsOpen J)
    (s : ContDiffOn ℝ ∞ (Function.uncurry f) (cylinder J)) {a : ℝ} (m : a ∈ J) (x : E) :
    ∃ I : Interval J, a ∈ I.carrier ∧ ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ I.carrier, Evolves f u t := by
  obtain ⟨ε,hε,y,e,h,_⟩ := local_exists (time_smooth s) (o.preimage continuous_fst) a (a,x) m
  let D := Ioo (a - ε) (a + ε)
  have ha : a ∈ D := ⟨by linarith,by linarith⟩
  let z := fun t => (y t).1
  have hz : Solves univ (fun _ => 1) D z :=
    fun t ht => ⟨mem_univ _,fst_deriv (h t ht).2⟩
  have hi : Solves univ (fun _ => 1) D (fun t => t) :=
    fun t _ => ⟨mem_univ _,hasDerivAt_id' t⟩
  have k : EqOn z (fun t => t) D :=
    hz.unique hi contDiffOn_const isOpen_univ isOpen_Ioo isPreconnected_Ioo ha (congrArg Prod.fst e)
  have sub : D ⊆ J := fun t ht => (show z t = t from k ht) ▸ (show z t ∈ J from (h t ht).1)
  refine ⟨⟨D,isOpen_Ioo,isPreconnected_Ioo,sub⟩,ha,fun t => (y t).2,congrArg Prod.snd e,?_⟩
  intro t ht
  have d : HasDerivAt (fun t => (y t).2) (f (z t) (y t).2) t := snd_deriv (h t ht).2
  rw [k ht] at d
  exact d

end GR.Evolution
