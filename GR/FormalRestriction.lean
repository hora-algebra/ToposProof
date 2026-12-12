import GR.FormalOpen

/-!
# Restriction and inverse images of formal opens

A map into a formal open factors through a smaller open precisely when
all its real reductions land there. Constants and all infinitesimal
parameters of an arbitrary stage arrow are accounted for in the lift.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
variable {I J : Type} [Fintype I] [Fintype J] {U V : Domain I} {W : Domain J}
  {A : Stage} {s t : Shape}

def underlying (φ : Arrow (stage s U) A) : I → A.ring :=
  tuple (φ.comp (embed (chartStage U) s))

theorem factor (h : V.carrier ⊆ U.carrier) (φ : Arrow (stage s U) A)
    (m : A.In V (underlying φ)) : ∃ ψ : Arrow (stage s V) A, ψ.comp (cut s h) = φ := by
  induction s with
  | nil =>
    refine ⟨classify m,(represent U A).injective ?_⟩
    apply Subtype.ext
    funext i
    change (classify m).hom ((subArrow h).hom (coord U i)) = _
    rw [sub_coord]
    exact A.projections m i
  | cons E s ih =>
    obtain ⟨g,hg⟩ := ih (φ.comp (E.includeConst _)) m
    exact E.factor (cut s h) φ g hg

theorem cut_cancel (s : Shape) (h : V.carrier ⊆ U.carrier)
    (φ ψ : Arrow (stage s V) A) (e : φ.comp (cut s h) = ψ.comp (cut s h)) : φ = ψ := by
  induction s with
  | nil =>
    apply (represent V A).injective
    apply Subtype.ext
    funext i
    have a : φ.hom ((subArrow h).hom (coord U i)) = ψ.hom ((subArrow h).hom (coord U i)) :=
      congrArg (fun w => w.hom (coord U i)) e
    rw [sub_coord] at a
    exact a
  | cons E s ih => exact E.cancel (cut s h) ih φ ψ e

def reductionMap (φ : Arrow (stage s U) (stage t W)) : Map W U :=
  asMap (tuple_in ((project (chartStage W) t).comp (φ.comp (embed (chartStage U) s))))

theorem reduction_eval (φ : Arrow (stage s U) (stage t W)) (y : Point W) (i : I) :
    (reductionMap φ).fn y.val i = value t y (underlying φ i) :=
  asMap_eval (tuple_in ((project (chartStage W) t).comp (φ.comp (embed (chartStage U) s)))) y i

theorem reduction_face (φ : Arrow (stage s U) (stage t W)) (y : Point W) :
    (value t y).comp φ.hom = value s ((reductionMap φ).atPt y) := by
  obtain ⟨x,hx⟩ := faces _ _ _ (φ.faces _ (value_face t y))
  have e : x = (reductionMap φ).atPt y := by
    apply Subtype.ext
    funext i
    refine Eq.trans ?_ (reduction_eval φ y i).symm
    change _ = ((value t y).comp φ.hom) ((embed _ s).hom (coord U i))
    rw [hx]
    change _ = eval x ((project (chartStage U) s).hom ((embed _ s).hom (coord U i)))
    rw [retract]
    rfl
  rw [hx,e]

theorem factor_iff (h : V.carrier ⊆ U.carrier) (φ : Arrow (stage s U) (stage t W)) :
    (∃ ψ : Arrow (stage s V) (stage t W), ψ.comp (cut s h) = φ) ↔
      Set.MapsTo (reductionMap φ).fn W.carrier V.carrier := by
  constructor
  · rintro ⟨ψ,rfl⟩ y hy
    let x : Point W := ⟨y,hy⟩
    have e : (reductionMap (ψ.comp (cut s h))).fn y = (reductionMap ψ).fn y := by
      funext i
      refine (reduction_eval _ x i).trans (Eq.trans ?_ (reduction_eval ψ x i).symm)
      change value t x (ψ.hom ((prolongMap s (subArrow h)).hom
        ((embed (chartStage U) s).hom (coord U i)))) = _
      rw [embed_map,sub_coord]
      rfl
    rw [e]
    exact (reductionMap ψ).into hy
  · intro k
    apply factor h
    intro a ha
    obtain ⟨y,rfl⟩ := faces _ _ a ha
    have e : (fun i => value t y (underlying φ i)) = (reductionMap φ).fn y.val :=
      funext fun i => (reduction_eval _ y i).symm
    rw [e]
    exact k y.property

def inverseOpen (φ : Arrow (stage s U) (stage t W)) (V : Domain I) : Domain J :=
  ⟨W.carrier ∩ (reductionMap φ).fn ⁻¹' V.carrier,
    (reductionMap φ).smooth.continuousOn.isOpen_inter_preimage W.isOpen V.isOpen⟩

theorem shrink (φ : Arrow (stage s U) (stage t W)) (h : V.carrier ⊆ U.carrier)
    (x : Point W) (hx : (reductionMap φ).fn x.val ∈ V.carrier) :
    ∃ (L : Domain J) (k : L.carrier ⊆ W.carrier), x.val ∈ L.carrier ∧
      ∃ ψ : Arrow (stage s V) (stage t L), ψ.comp (cut s h) = (cut t k).comp φ := by
  let L := inverseOpen φ V
  let k : L.carrier ⊆ W.carrier := fun _ h => h.1
  refine ⟨L,k,⟨x.property,hx⟩,factor h _ ?_⟩
  intro a ha
  obtain ⟨z,rfl⟩ := faces _ _ a ha
  let b : Point W := ⟨z.val,k z.property⟩
  have e : (fun i => value t z (underlying ((cut t k).comp φ) i)) =
      (reductionMap φ).fn b.val :=
    funext fun i => (cut_value t k z (underlying φ i)).trans (reduction_eval φ b i).symm
  rw [e]
  exact z.property.2

end GR.Synthetic.Formal
