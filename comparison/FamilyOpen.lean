import comparison.FamilyPlacement
import GR.Rechart

/-! A smooth open embedding of four-manifolds acts on the probes of their
presentations. A partial diffeomorphism carries a probe near a point of its
source to a probe of the target, and its inverse carries probes back. -/
namespace ToposProof.Gravity.Families
open GR.Smooth GR.Smooth.Manifold GR.Synthetic GR.Synthetic.Spacetime
open scoped ContDiff Manifold
noncomputable section

variable {L M N : Type} [TopologicalSpace L] [ChartedSpace (Label → ℝ) L]
  [IsManifold 𝓘(ℝ, Label → ℝ) ∞ L]
  [TopologicalSpace M] [ChartedSpace (Label → ℝ) M] [IsManifold 𝓘(ℝ, Label → ℝ) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Label → ℝ) N] [IsManifold 𝓘(ℝ, Label → ℝ) ∞ N]

/-- A diffeomorphism between an open subset of M and an open subset of N. -/
abbrev Partly (M N : Type) [TopologicalSpace M] [ChartedSpace (Label → ℝ) M]
    [TopologicalSpace N] [ChartedSpace (Label → ℝ) N] :=
  PartialDiffeomorph 𝓘(ℝ, Label → ℝ) 𝓘(ℝ, Label → ℝ) M N ∞

namespace Partly
variable (Φ : Partly M N) (p : M) (q : N)

/-- The map in coordinates, on the largest open set where it is defined. -/
abbrev inCharts := (localChart Label p).symm.trans
  (Φ.toOpenPartialHomeomorph.trans (localChart Label q))

def region : Domain Label := ⟨(inCharts Φ p q).source, (inCharts Φ p q).open_source⟩

def convert : Map (region Φ p q) (region Φ.symm q p) where
  fn := localChart Label q ∘ Φ ∘ (localChart Label p).symm
  smooth := by
    apply contMDiffOn_iff_contDiffOn.mp
    apply (contMDiffOn_chart (x := q)).comp
    · exact Φ.contMDiffOn.comp ((contMDiffOn_chart_symm (x := p)).mono fun _ h => h.1)
        fun _ h => h.2.1
    · exact fun _ h => h.2.2
  into := by
    intro t ht
    have m : Φ ((localChart Label p).symm t) ∈ (localChart Label q).source := ht.2.2
    refine ⟨(localChart Label q).map_source m, ?_, ?_⟩
    · change (localChart Label q).symm (localChart Label q (Φ _)) ∈ Φ.target
      rw [(localChart Label q).left_inv m]
      exact Φ.map_source ht.2.1
    · change Φ.symm ((localChart Label q).symm (localChart Label q (Φ _))) ∈
        (localChart Label p).source
      rw [(localChart Label q).left_inv m]
      have k : Φ.invFun (Φ.toFun ((localChart Label p).symm t)) = (localChart Label p).symm t :=
        Φ.left_inv ht.2.1
      change Φ.invFun (Φ.toFun ((localChart Label p).symm t)) ∈ _
      rw [k]
      exact (localChart Label p).map_target ht.1

theorem convert_inverse :
    (realizeMap (convert Φ.symm q p)).comp (realizeMap (convert Φ p q)) =
      Morph.id (openSpace (region Φ p q)) := by
  apply chart_ext
  intro x
  rw [realize_comp, body_map]
  apply Subtype.ext
  have m : Φ ((localChart Label p).symm x.val) ∈ (localChart Label q).source := x.property.2.2
  change localChart Label p (Φ.invFun ((localChart Label q).symm
    (localChart Label q (Φ.toFun ((localChart Label p).symm x.val))))) = x.val
  have k : Φ.invFun (Φ.toFun ((localChart Label p).symm x.val)) = (localChart Label p).symm x.val :=
    Φ.left_inv x.property.2.1
  rw [(localChart Label q).left_inv m, k, (localChart Label p).right_inv x.property.1]

def direct : Probe (region Φ p q) (glued Label M) :=
  (preferred Label p).pre (.inc (fun _ h => h.1))

def across : Probe (region Φ p q) (glued Label N) :=
  (direct Φ.symm q p).pre
    ⟨realizeMap (convert Φ p q), Etale.of_inverse _ (realizeMap (convert Φ.symm q p))
      (convert_inverse Φ p q) (convert_inverse Φ.symm q p)⟩

/-- The value of q is the image of the value of p, which lies in the source. -/
def Carries {I : Type} [Fintype I] {U : Domain I} (p : Probe U (glued Label M))
    (q : Probe U (glued Label N)) : Prop :=
  ∀ t : Point U, forget (p.value t) ∈ Φ.source ∧ forget (q.value t) = Φ (forget (p.value t))

theorem carries_across : Carries Φ (direct Φ p q) (across Φ p q) := by
  intro x
  refine ⟨x.property.2.1, ?_⟩
  change (localChart Label q).symm
    ((realizeMap (convert Φ p q)).app (bodyPoint x)).val = Φ ((localChart Label p).symm x.val)
  rw [body_map]
  exact (localChart Label q).left_inv x.property.2.2

/-- Near a point of its source, a partial diffeomorphism moves a probe. -/
theorem move {I : Type} [Fintype I] {U : Domain I} (p : Probe U (glued Label M)) (x : Point U)
    (hx : forget (p.value x) ∈ Φ.source) :
    ∃ (V : Domain I) (sub : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
      ∃ q : Probe V (glued Label N), Carries Φ (p.pre (.inc sub)) q := by
  obtain ⟨s,b,rfl⟩ := factors p
  let t := Φ ((localChart Label s).symm (b.value x).val)
  have m : (b.value x).val ∈ (region Φ s t).carrier :=
    ⟨(realPoint (b.value x)).property, hx, mem_chart_source _ t⟩
  let sub : (region Φ s t).carrier ⊆ (GR.Smooth.Manifold.patch Label s).carrier := fun _ h => h.1
  obtain ⟨V,i,hv,g,e⟩ := b.shrink sub x m
  refine ⟨V, i, hv, (across Φ s t).pre g, ?_⟩
  change Carries Φ ((preferred Label s).pre (b.pre (.inc i))) _
  rw [← e]
  exact fun y => carries_across Φ s t (realPoint (g.value y))
end Partly

/-- The action of an open embedding on ordinary points and on probes. -/
def localMap (φ : N → M) (h : Embeds φ) : LocalMap (glued Label N) (glued Label M) where
  act x := (points Label M).symm (φ (forget x))
  localize p x := by
    obtain ⟨Φ,hx,e⟩ := h.1 (forget (p.value x))
    obtain ⟨V,i,hv,q,c⟩ := Partly.move Φ p x hx
    refine ⟨V, i, hv, q, fun t => (points Label M).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (e (c t).1).trans (c t).2.symm

theorem localMap_act (φ : N → M) (h : Embeds φ) (x : (glued Label N).obj body) :
    forget ((localMap φ h).act x) = φ (forget x) :=
  (points Label M).apply_symm_apply _

/-- A probe of M through a point of the image lifts to N near that point. -/
theorem lift_through (φ : N → M) (h : Embeds φ) {I : Type} [Fintype I] {W : Domain I}
    (q : Probe W (glued Label M)) (x : Point W) (n : N) (e : φ n = forget (q.value x)) :
    ∃ (V : Domain I) (sub : V.carrier ⊆ W.carrier), x.val ∈ V.carrier ∧
      ∃ r : Probe V (glued Label N), Matches (localMap φ h).act r (q.pre (.inc sub)) := by
  obtain ⟨Φ,hn,same⟩ := h.1 n
  have hx : forget (q.value x) ∈ Φ.symm.source := by
    rw [← e, same hn]
    exact Φ.map_source hn
  obtain ⟨V,i,hv,r,c⟩ := Partly.move Φ.symm q x hx
  refine ⟨V, i, hv, r, fun t => forget_injective ?_⟩
  rw [localMap_act, (c t).2]
  exact (same (Φ.map_target (c t).1)).trans (Φ.right_inv (c t).1)

theorem local_map_ext {X Y : Space} {a b : LocalMap X Y} (h : ∀ x, a.act x = b.act x) :
    a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem localMap_comp (φ : N → M) (h : Embeds φ) (ψ : L → N) (k : Embeds ψ) :
    (localMap φ h).comp (localMap ψ k) = localMap (φ ∘ ψ) (h.comp k) := by
  apply local_map_ext
  intro x
  apply forget_injective
  change forget ((localMap φ h).act ((localMap ψ k).act x)) = _
  rw [localMap_act, localMap_act, localMap_act]
  rfl

theorem localMap_diffeomorph (e : N ≃ₘ⟮𝓘(ℝ, Label → ℝ), 𝓘(ℝ, Label → ℝ)⟯ M) :
    localMap e (.diffeomorph e) = (rechart e).toMap :=
  local_map_ext fun _ => rfl

#print axioms Partly.move
#print axioms localMap
#print axioms lift_through
#print axioms localMap_comp
#print axioms localMap_diffeomorph
end
end ToposProof.Gravity.Families
