import GR.SpacetimeDescent
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth diffeomorphisms induce local equivalences of presentations

No map between entire preferred charts is assumed. Each chart is first
restricted to the inverse image of a target chart. The smooth inverse
there realizes a two-sided inverse on the corresponding parameter opens.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold IsManifold
open scoped ContDiff _root_.Manifold
universe u v
variable {I J : Type} [Fintype I] [Fintype J]
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (d : M ≃ₘ⟮𝓘(ℝ, I → ℝ), 𝓘(ℝ, J → ℝ)⟯ N) (p : M) (q : N)

def region : Domain I :=
  ⟨(localChart I p).target ∩ (d ∘ (localChart I p).symm) ⁻¹' (localChart J q).source,
    (d.continuous.comp_continuousOn (localChart I p).continuousOn_symm).isOpen_inter_preimage
      (localChart I p).open_target (localChart J q).open_source⟩

def convertChart : Map (region d p q) (region d.symm q p) where
  fn := localChart J q ∘ d ∘ (localChart I p).symm
  smooth := by
    apply contMDiffOn_iff_contDiffOn.mp
    apply (contMDiffOn_chart (x:=q)).comp
    · exact (d.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (x:=p))).mono
        (fun _ h => h.1)
    · exact fun _ h => h.2
  into := by
    intro t ht
    have m : d ((localChart I p).symm t) ∈ (localChart J q).source := ht.2
    refine ⟨(localChart J q).map_source m,?_⟩
    change d.symm ((localChart J q).symm (localChart J q (d ((localChart I p).symm t)))) ∈ (localChart I p).source
    rw [(localChart J q).left_inv m, d.symm_apply_apply]
    exact (localChart I p).map_target ht.1

theorem rechart_inverse :
    (realizeMap (convertChart d.symm q p)).comp (realizeMap (convertChart d p q)) =
      Morph.id (openSpace (region d p q)) := by
  apply chart_ext
  intro x
  rw [realize_comp,body_map]
  apply Subtype.ext
  have m : d ((localChart I p).symm x.val) ∈ (localChart J q).source := x.property.2
  change localChart I p (d.symm ((localChart J q).symm
    (localChart J q (d ((localChart I p).symm x.val))))) = x.val
  rw [(localChart J q).left_inv m,d.symm_apply_apply,(localChart I p).right_inv x.property.1]

def direct : Probe (region d p q) (glued I M) :=
  (preferred I p).pre (.inc (fun _ h => h.1))

def across : Probe (region d p q) (glued J N) :=
  (direct d.symm q p).pre
    ⟨realizeMap (convertChart d p q),Etale.of_inverse _ (realizeMap (convertChart d.symm q p))
      (rechart_inverse d p q) (rechart_inverse d.symm q p)⟩

def bodyDiff : (glued I M).obj body ≃ (glued J N).obj body :=
  (points I M).trans (d.toEquiv.trans (points J N).symm)

theorem matches_diff : Matches (bodyDiff d) (direct d p q) (across d p q) := by
  intro x
  apply (points J N).injective
  change points J N ((points J N).symm _) = _
  rw [Equiv.apply_symm_apply]
  change d ((localChart I p).symm x.val) =
    (localChart J q).symm ((realizeMap (convertChart d p q)).app (bodyPoint x)).val
  rw [body_map]
  exact ((localChart J q).left_inv x.property.2).symm

def localDiff : LocalMap (glued I M) (glued J N) where
  act := bodyDiff d
  localize {K} _ {U} a x := by
    obtain ⟨s,b,rfl⟩ := factors a
    let t := d ((localChart I s).symm (b.value x).val)
    have hx : (b.value x).val ∈ (region d s t).carrier :=
      ⟨(realPoint (b.value x)).property,mem_chart_source _ t⟩
    let sub : (region d s t).carrier ⊆ (Smooth.Manifold.patch I s).carrier := fun _ h => h.1
    obtain ⟨V,i,m,g,e⟩ := b.shrink sub x hx
    refine ⟨V,i,m,(across d s t).pre g,?_⟩
    change Matches (bodyDiff d) ((preferred I s).pre (b.pre (.inc i))) _
    rw [← e]
    exact (matches_diff d s t).pre g

def rechart : LocalEquiv (glued I M) (glued J N) where
  toMap := localDiff d
  invMap := localDiff d.symm
  left y := (bodyDiff d).symm_apply_apply y
  right y := (bodyDiff d).apply_symm_apply y

end GR.Synthetic.Spacetime
