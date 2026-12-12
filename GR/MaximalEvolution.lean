import GR.Continuation

/-!
# The maximal integral curve of an autonomous field

The interval of existence is characterized by a universal property.
No completeness of the vector field is assumed.
-/
noncomputable section
namespace GR.Evolution
open Set Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {F : E → E}

def autonomous (s : ContDiffOn ℝ ∞ F U) (o : IsOpen U) : Law univ (fun _ => E) where
  holds v t := v t ∈ U ∧ HasDerivAt v (F (v t)) t
  locality {v w a} e h := by
    rw [← e.self_of_nhds]
    exact ⟨h.1,h.2.congr_of_eventuallyEq (EventuallyEq.symm e)⟩
  unique I _ _ hv hw a ha e t ht :=
    Solves.unique hv hw s o I.opened I.connected ha e ht

theorem maximal [CompleteSpace E] (s : ContDiffOn ℝ ∞ F U) (o : IsOpen U)
    (a : ℝ) (x : E) (hx : x ∈ U) :
    ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ a ∈ J ∧
      ∃ u : ℝ → E, u a = x ∧ Solves U F J u ∧ ContDiffOn ℝ ∞ u J ∧
        ∀ (L : Set ℝ), IsOpen L → IsPreconnected L → a ∈ L →
          ∀ v, v a = x → Solves U F L v → L ⊆ J ∧ EqOn u v L := by
  obtain ⟨ε,hε,v,k,hv,_⟩ := local_exists s o a x hx
  let I : Interval univ :=
    ⟨Ioo (a-ε) (a+ε),isOpen_Ioo,isPreconnected_Ioo,subset_univ _⟩
  let g : (autonomous s o).Through a x :=
    ⟨I,⟨v,hv⟩,⟨by linarith,by linarith⟩,k⟩
  have h : Solves U F g.maximal.carrier g.maximal.curve.state := g.maximal.curve.law
  refine ⟨_,g.maximal.opened,g.maximal.connected,g.maximal.start,_,g.maximal.initial,h,
    h.smooth s g.maximal.opened,?_⟩
  intro L op c m w e hw
  obtain ⟨r,t⟩ := g.maximal_spec ⟨⟨L,op,c,subset_univ _⟩,⟨w,hw⟩,m,e⟩
  exact ⟨r,fun _ ht => t _ ht⟩

end GR.Evolution
