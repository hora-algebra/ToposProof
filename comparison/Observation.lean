import comparison.Along

/-! A candidate curvature can live over any family of points of the chart.
The internal square observation determines it there, including on
infinitesimal stages, without assuming multilinearity of the candidate. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal Four Coordinates Chart Base Model Koszul
noncomputable section

variable {X Y : Sheaf} {G : Hom X ΓSpace} {N : Hom X Nearby} {C : Hom X Rate}

private def other : Ren Measured.params (rateTy :: Forced.params)
  | _, .z => .z
  | _, .s v => .s (.s v)

theorem measured_pull (h : Measured.valid G N C) (p : Hom Y X) :
    Measured.valid (G.comp p) (N.comp p) (C.comp p) := by
  unfold Measured.valid at *
  have k := Base.pull h p
  rw [reindex] at k
  have e : (Measured.data G N C).pull p = Measured.data (G.comp p) (N.comp p) (C.comp p) := by
    apply Env.ext
    intro i v
    repeat' first | rfl | cases ‹Var _ _›
  rw [e] at k
  exact k

theorem forced_at (h : Forced.valid G N C) (p : Hom Y X) {B : Hom Y Rate}
    (k : Measured.valid (G.comp p) (N.comp p) B) : B = C.comp p := by
  have same : Forced.term = .bind (.all (a := rateTy))
      (.bin .imp (ren other Measured.term) (.bin .eq (.var .z) (.var (.s .z)))) := rfl
  unfold Forced.valid at h
  rw [same] at h
  have a := all_at.mp h p B
  let env := ((Forced.data G N C).pull p).cons (a := rateTy) B
  have b : Holds (eval (ren other Measured.term) env) := by
    rw [eval_ren]
    suffices env.renamed other = Measured.data (G.comp p) (N.comp p) B by
      rw [this]
      exact k
    apply Env.ext
    intro i v
    repeat' first | rfl | cases ‹Var _ _›
  have e : Holds (eval (.bin .eq (.var .z) (.var (.s .z))) env) := imply_mp a b
  exact eq_eval.mp e

variable {U : GR.Smooth.Domain K}

theorem curvature_iff (c : Certified) (g h : Array₂ U)
    (L : Hom (Region U) Nearby) (along : AlongShift (symbols g h) L)
    (p : Hom X (Region U)) (B : Hom X Rate) :
    Measured.valid ((connection g h).comp p) (L.comp p) B ↔ B = (riemann g h).comp p := by
  rw [(edge_unique _ _).mp along]
  have k := on_curvature c g h
  refine ⟨fun m => forced_at k.2 p m, ?_⟩
  rintro rfl
  exact measured_pull k.1.2.2.2 p

#print axioms curvature_iff
end
end ToposProof.Gravity.Jet
