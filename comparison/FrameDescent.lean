import comparison.Signature
import comparison.Normalize

/-! Four nested internal existentials yield a single open-local frame.
The reconstruction clause quantifies over all changes of parameter. -/
namespace ToposProof.Gravity.Lorentz
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul Chart
noncomputable section

variable {X : Sheaf} {U W : Domain K}

theorem has_frame {q : Hom X Form₂} {e : K → Hom X V} (h : Valid q e) :
    HasFrame q := by
  unfold HasFrame
  rw [binders]
  exact exists_here (e 0) (exists_here (e 1) (exists_here (e 2) (exists_here (e 3) h)))

theorem local_frame (q : Hom (Region U) Form₂) :
    HasFrame q ↔ ∀ x : Point U, ∃ (W : Domain K) (i : W.carrier ⊆ U.carrier),
      x.val ∈ W.carrier ∧ ∃ e, Valid (q.comp (Chart.restrict i)) e := by
  unfold HasFrame
  constructor
  · rw [binders]
    intro h x
    obtain ⟨A,i,ha,a,h₁⟩ := local_exists.mp h x
    obtain ⟨B,j,hb,b,h₂⟩ := local_exists.mp h₁ ⟨x.val,ha⟩
    obtain ⟨C,k,hc,c,h₃⟩ := local_exists.mp h₂ ⟨x.val,hb⟩
    obtain ⟨W,l,hw,d,h₄⟩ := local_exists.mp h₃ ⟨x.val,hc⟩
    let e : K → Hom (Region W) V := ![a.comp (Chart.restrict ((l.trans k).trans j)),
      b.comp (Chart.restrict (l.trans k)), c.comp (Chart.restrict l), d]
    refine ⟨W, ((l.trans k).trans j).trans i, hw, e, ?_⟩
    unfold Valid
    refine Eq.mp (congrArg (fun ρ => Holds (eval Conditions.frame ρ)) ?_) h₄
    apply Env.ext
    intro t v
    repeat' first | cases ‹Var _ _› | rfl
  · intro h
    apply (local_holds _).mpr
    intro x
    obtain ⟨W,i,hx,e,he⟩ := h x
    refine ⟨W,i,hx,?_⟩
    rw [reindex]
    have eq : (formEnv q).pull (Chart.restrict i) = formEnv (q.comp (Chart.restrict i)) := by
      apply Env.ext
      intro t v
      cases v <;> rfl
    rw [eq]
    exact has_frame he

theorem display_cut (i : W.carrier ⊆ U.carrier) (f : Functions U) :
    (display U f).comp (Chart.restrict i) = display W (cutScalar i f) := rfl

theorem gram_cut (i : W.carrier ⊆ U.carrier) (g : Array₂ U) :
    (gram g).comp (Chart.restrict i) = gram (map (cutScalar i) g) := by
  apply Coordinates.ext
  intro j
  apply Coordinates.ext
  intro k
  rw [← read_reindex, ← read_reindex]
  change (entry₂ (gram g) j k).comp _ = entry₂ _ j k
  rw [gram_entry, gram_entry]
  exact display_cut i (g j k)

theorem rows (g e : Array₂ U) :
    Valid (form (gram g)) (read (gram e)) ↔ Frame g e := by
  have values_eq (f : Array₂ U) {A : Stage} (x : (Region U).space.obj A) :
      entries (gram f) x = map (atPlot x) f :=
    funext fun i => funext fun j => gram_values f x i j
  rw [at_stages]
  change (∀ A (x : (Region U).space.obj A), Frame (entries (gram g) x) (entries (gram e) x)) ↔ _
  simp only [values_eq]
  constructor
  · intro h i j
    apply (display U).injective
    apply Morph.ext
    intro A x
    change atPlot x _ = atPlot x _
    rw [map_gram, apply_ite (atPlot x), map_sign, map_zero]
    exact h A x i j
  · exact fun h A x => h.map (atPlot x)

theorem global_frame (g : Array₂ U) :
    (∃ e, Valid (form (gram g)) e) ↔ ∃ e, Frame g e := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨t, et⟩ := gram_onto (tabulate e)
    refine ⟨t, (rows g t).mp ?_⟩
    rw [et, show read (tabulate e) = e from funext (entry e)]
    exact h
  · exact fun ⟨e,h⟩ => ⟨_, (rows g e).mpr h⟩

theorem locally_framed (g : Array₂ U) :
    HasFrame (form (gram g)) ↔ LocallyFramed g := by
  rw [local_frame]
  unfold LocallyFramed
  refine forall_congr' fun x => exists_congr fun W => exists_congr fun i =>
    and_congr Iff.rfl ?_
  rw [form_pull, gram_cut, global_frame]

theorem frame_iff {g : Array₂ U} (symm : ∀ i j, g i j = g j i) :
    HasFrame (form (gram g)) ↔ Cubical.LorentzChart g :=
  (locally_framed g).trans (classic_iff symm).symm

theorem chart_signature (g : Array₂ U) :
    Signature (gram g) ↔ (∃ h, GR.Metric g h) ∧ Cubical.LorentzChart g := by
  rw [signature_iff, perfect_chart]
  constructor
  · rintro ⟨⟨h,m⟩,f⟩
    exact ⟨⟨h,m⟩,(frame_iff m.symm).mp f⟩
  · rintro ⟨⟨h,m⟩,f⟩
    exact ⟨⟨h,m⟩,(frame_iff m.symm).mpr f⟩

theorem signature_metric {g h : Array₂ U} (m : GR.Metric g h) :
    Signature (gram g) ↔ Cubical.LorentzChart g :=
  (chart_signature g).trans ⟨And.right, fun f => ⟨⟨h,m⟩,f⟩⟩

#print axioms local_frame
#print axioms global_frame
#print axioms chart_signature
end
end ToposProof.Gravity.Lorentz
