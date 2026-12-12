import GR.ManifoldGeodesic
import GR.SheafGeometricTransfer

/-!
# Real points and local lifting of sheaf curves

Every local isomorphism is a bijection at the real stage. On a
represented time interval it is locally surjective on curves.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Formal Set
universe u v
variable {X : Space.{u}} {Y : Space.{1}} {f : Morph X Y}
  {I : Type} [Fintype I] {U : Domain I} {J : Set ℝ} {o : IsOpen J}

def scalarArrow (U : Domain I) : Arrow body (chartStage U) where
  hom := C U
  real _ := rfl
  faces _ h := by
    obtain ⟨x,rfl⟩ := h
    exact Set.mem_singleton_iff.mpr (RingHom.ext fun _ => rfl)
  natural h g := by
    apply GR.Smooth.ext
    intro x
    refine Eq.trans ?_ ((chartStage U).reduce _ (eval x) ⟨x,rfl⟩ g).symm
    rfl

theorem truth_at_body {S : Truth body} (h : Covers S) : S.holds (Arrow.id body) := by
  let U := time isOpen_univ
  let t : Point U := ⟨fun _ => 0,mem_univ _⟩
  obtain ⟨V,i,m,k⟩ := h (basic U) (scalarArrow U) t
  let j := face (A:=chartStage V) (eval ⟨t.val,m⟩) ⟨⟨_,m⟩,rfl⟩
  have e : j.comp (((basic U).res i).comp (scalarArrow U)) = Arrow.id body := by
    refine Arrow.ext fun a => ?_
    exact (j.comp (((basic U).res i).comp (scalarArrow U))).real a
  rw [← e]
  exact S.stable _ _ k

def realEquiv (h : LocalIso f) : X.obj body ≃ Y.obj body := by
  apply Equiv.ofBijective (f.app (A:=body))
  constructor
  · intro x y e
    have a : X.map (Arrow.id _) x = X.map (Arrow.id _) y := truth_at_body (h.reflect e)
    rwa [X.identity,X.identity] at a
  intro y
  obtain ⟨x,k⟩ := truth_at_body (h.onto y)
  exact ⟨x,k.trans (Y.identity _)⟩

theorem lift_open (h : LocalIso f) (c : Morph (openSpace U) Y) (t : Point U) :
    ∃ (V : Domain I) (i : V.carrier ⊆ U.carrier), t.val ∈ V.carrier ∧
      ∃ d : Morph (openSpace V) X, f.comp d = c.comp (includeOpen i) := by
  obtain ⟨V,i,m,z,k⟩ := h.onto (sections U Y c) (basic U) (Arrow.id _) t
  let d := (sections V X).symm z
  exact ⟨V,i,m,d,(sections V Y).injective
    ((congrArg f.app ((sections V X).apply_symm_apply z)).trans (k.trans (map_res i c)))⟩

theorem lift_time (h : LocalIso f) (c : LineOf o Y) {a : ℝ} (m : a ∈ J) :
    ∃ (D : Set ℝ) (l : IsOpen D) (i : D ⊆ J), a ∈ D ∧
      ∃ d : LineOf l X, f.comp d = c.comp (Motion.cut o l i) := by
  obtain ⟨V,i,p,d,e⟩ := lift_open h c ⟨fun _ => a,m⟩
  let D : Set ℝ := (fun t => fun _ : Unit => t) ⁻¹' V.carrier
  have l : IsOpen D := V.isOpen.preimage (continuous_pi fun _ => continuous_id)
  have s : (time l).carrier ⊆ V.carrier := fun _ b => b
  have k : D ⊆ J := fun _ b => i b
  exact ⟨D,l,k,p,d.comp (includeOpen s),congrArg (fun g => g.comp (includeOpen s)) e⟩

end GR.Synthetic.Motion
