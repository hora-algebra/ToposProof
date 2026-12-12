import GR.EinsteinLocal

/-!
# Étale chart probes and restriction to smaller opens
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth
universe u v w
variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}
  {I J : Type} [Fintype I] [Fintype J] {U V : Domain I} {W : Domain J}

theorem Etale.id (X : Space.{u}) : Etale (Morph.id X) :=
  fun _ => Function.bijective_id

theorem Etale.cancel {f : Morph X Y} {g : Morph Y Z} (e : Etale g)
    (h : Etale (g.comp f)) : Etale f := by
  intro A x
  constructor
  · intro v w hv
    exact (h x).injective (congrArg (push g) hv)
  · intro v
    obtain ⟨u,hu⟩ := (h x).surjective (push g v)
    exact ⟨u,(e (f.app x)).injective hu⟩

private theorem fibre_bijective {A : Stage} {x : X.obj A} (f : Morph X Y) (g : Morph Y X)
    (h : g.comp f = Morph.id X) (k : f.comp g = Morph.id Y) :
    Function.Bijective (push f (x:=x)) := by
  have he {B : Stage} (b : X.obj B) : g.app (f.app b) = b := congrArg (fun i => i.app b) h
  have ke {B : Stage} (b : Y.obj B) : f.app (g.app b) = b := congrArg (fun i => i.app b) k
  constructor
  · intro v w hv
    apply Subtype.ext
    exact (he v.val).symm.trans ((congrArg g.app (congrArg Subtype.val hv)).trans (he w.val))
  · intro w
    exact ⟨⟨g.app w.val,(g.natural _ _).trans
      ((congrArg g.app w.property).trans (he x))⟩,Subtype.ext (ke w.val)⟩

theorem Etale.of_inverse (f : Morph X Y) (g : Morph Y X) (h : g.comp f = Morph.id X)
    (k : f.comp g = Morph.id Y) : Etale f :=
  fun _ => fibre_bijective f g h k

theorem include_etale (h : V.carrier ⊆ U.carrier) : Etale (includeOpen h) := by
  intro A x
  constructor
  · intro v w hv
    exact Subtype.ext (incl_inj h (congrArg Subtype.val hv))
  · intro v
    exact ⟨(coords x).symm (coords _ v),
      (coords ((includeOpen h).app x)).injective rfl⟩

theorem body_map (F : Map U W) (x : Point U) :
    (realizeMap F).app (bodyPoint x) = bodyPoint (F.atPt x) :=
  Subtype.ext (map_val F (bodyPoint x) (RingHom.id ℝ) rfl)

theorem chart_ext {f g : Morph (openSpace U) (openSpace W)}
    (h : ∀ x : Point U, f.app (bodyPoint x) = g.app (bodyPoint x)) : f = g := by
  obtain ⟨F,rfl⟩ := full f
  obtain ⟨G,rfl⟩ := full g
  apply (faithful _ _).mpr
  intro x
  specialize h x
  rw [body_map,body_map] at h
  exact (chartBody W).injective h

theorem restrict_probe {f : Morph (openSpace W) (openSpace U)}
    (e : Etale f) (h : V.carrier ⊆ U.carrier) (x : Point W)
    (hx : (f.app (bodyPoint x)).val ∈ V.carrier) :
    ∃ (D : Domain J) (sub : D.carrier ⊆ W.carrier), x.val ∈ D.carrier ∧
      ∃ g : Morph (openSpace D) (openSpace V), Etale g ∧
        (includeOpen h).comp g = f.comp (includeOpen sub) := by
  obtain ⟨F,rfl⟩ := full f
  let D : Domain J :=
    ⟨W.carrier ∩ F.fn ⁻¹' V.carrier, F.smooth.continuousOn.isOpen_inter_preimage W.isOpen V.isOpen⟩
  have sub : D.carrier ⊆ W.carrier := fun _ a => a.1
  let G : Map D V := ⟨F.fn,F.smooth.mono sub,fun _ a => a.2⟩
  have eq : (includeOpen h).comp (realizeMap G) = (realizeMap F).comp (includeOpen sub) := by
    rw [← inclusion_eq,← inclusion_eq,realize_comp,realize_comp]
    exact realization_congr _ _ fun _ => rfl
  rw [body_map] at hx
  refine ⟨D,sub,⟨x.property,hx⟩,realizeMap G,?_,eq⟩
  apply Etale.cancel (include_etale h)
  rw [eq]
  exact Etale.comp e (include_etale sub)

end GR.Synthetic
