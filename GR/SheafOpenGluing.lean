import GR.SheafComparison

/-!
# Gluing on a cover of a formal open

Every sheaf admits ordinary gluing on each formal test. A substitution
belonging to two opens admits a unique factor through the intersection,
even if its target is an arbitrary test algebra.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
universe u
variable {X : Space.{u}} {A B : Stage} {I : Type} [Fintype I] {U V W : Domain I}

theorem underlying_cut (s : Shape) (h : V.carrier ⊆ U.carrier) (ψ : Arrow (stage s V) A) :
    underlying (ψ.comp (cut s h)) = underlying ψ := by
  funext i
  change ψ.hom ((prolongMap s (subArrow h)).hom ((embed (chartStage U) s).hom (coord U i))) = _
  rw [embed_map,sub_coord]
  rfl

theorem common_lift (s : Shape) (i : V.carrier ⊆ U.carrier) (j : W.carrier ⊆ U.carrier)
    (φ : Arrow (stage s V) A) (ψ : Arrow (stage s W) A)
    (e : φ.comp (cut s i) = ψ.comp (cut s j)) :
    ∃ ρ : Arrow (stage s (meet V W)) A,
      ρ.comp (cut s (V:=meet V W) (fun _ h => h.1)) = φ ∧
      ρ.comp (cut s (V:=meet V W) (fun _ h => h.2)) = ψ := by
  have eq : underlying φ = underlying ψ :=
    (underlying_cut s i φ).symm.trans ((congrArg underlying e).trans (underlying_cut s j ψ))
  have hx : A.In (meet V W) (underlying φ) := by
    intro p hp
    refine ⟨tuple_in (φ.comp (embed _ s)) p hp,?_⟩
    rw [eq]
    exact tuple_in (ψ.comp (embed _ s)) p hp
  obtain ⟨ρ,hρ⟩ := factor (V:=meet V W) (U:=V) (fun _ h => h.1) φ hx
  refine ⟨ρ,hρ,cut_cancel s j _ _ ?_⟩
  have k : (cut s (V:=meet V W) (U:=W) (fun _ h => h.2)).comp (cut s j) =
      (cut s (V:=meet V W) (U:=V) (fun _ h => h.1)).comp (cut s i) :=
    (cut_comp _ _ _).trans (cut_comp _ _ _).symm
  exact (congrArg (fun g => ρ.comp g) k).trans ((congrArg (fun g => g.comp (cut s i)) hρ).trans e)

theorem IsSheaf.glue (h : IsSheaf X) : Gluing X := by
  intro T V k m z eq
  let S : Truth T.alg := {
    holds {A} φ := ∃ t, ∃ g : Arrow (T.sub (V t)).alg A, g.comp (T.res (k t)) = φ
    stable φ ψ a := by
      obtain ⟨t,g,rfl⟩ := a
      exact ⟨t,ψ.comp g,rfl⟩ }
  have c : Covers S := (covering_iff T S).mpr fun t =>
    ⟨V t,k t,m t,t,Arrow.id _,rfl⟩
  let part {A : Stage} (φ : Arrow T.alg A) (a : S.holds φ) :=
    X.map a.choose_spec.choose (z a.choose)
  have val {A : Stage} (φ : Arrow T.alg A) (a : S.holds φ) (t : Point T.dom)
      (g : Arrow (T.sub (V t)).alg A) (hg : g.comp (T.res (k t)) = φ) :
      part φ a = X.map g (z t) := by
    let b := a.choose
    let f := a.choose_spec.choose
    obtain ⟨ρ,hρ,kρ⟩ := common_lift T.shape (k b) (k t) f g
      (a.choose_spec.choose_spec.trans hg.symm)
    change X.map f (z b) = _
    erw [← hρ,← kρ,X.composition,X.composition,eq]
  let F : FamilyOn X S := {
    val := part
    natural φ a ψ := by
      unfold part
      rw [← X.composition]
      exact (val _ _ a.choose (ψ.comp a.choose_spec.choose)
        (congrArg (fun g => ψ.comp g) a.choose_spec.choose_spec)).symm }
  obtain ⟨x,hx,u⟩ := h S c F
  refine ⟨x,fun t => ?_,fun w hw => u w ?_⟩
  · let a : S.holds (T.res (k t)) := ⟨t,Arrow.id _,rfl⟩
    exact (hx _ a).trans ((val _ a t (Arrow.id _) rfl).trans (X.identity _))
  · intro A φ a
    obtain ⟨t,g,rfl⟩ := a
    rw [X.composition,hw]
    exact (val _ _ t g rfl).symm

end GR.Synthetic.Formal
