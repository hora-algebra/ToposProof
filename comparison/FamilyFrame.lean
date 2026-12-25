import comparison.FamilyLocal
import comparison.FamilyNormal
import comparison.FrameDescent
import comparison.SignTest

/-! The interpreted frame and sign conditions over an open subset of any finite
coordinate space are the Lorentz signature and strict negativity at each
ordinary point. Both conditions are invariant under isomorphisms of sheaves. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul
noncomputable section

section naturality
variable {X Y : Sheaf}

theorem formEnv_pull (q : Hom X Form₂) (s : Hom Y X) :
    (Lorentz.formEnv q).pull s = Lorentz.formEnv (q.comp s) := by
  apply Env.ext
  intro t v
  cases v <;> rfl

theorem has_frame_pull {q : Hom X Form₂} (h : Lorentz.HasFrame q) (s : Hom Y X) :
    Lorentz.HasFrame (q.comp s) := by
  have k := pull h s
  rw [reindex, formEnv_pull] at k
  exact k

theorem strict_pull {f : Hom X line} (h : Order.Strict f) (s : Hom Y X) :
    Order.Strict (f.comp s) :=
  (Order.reductions _).mpr fun A x => (Order.reductions f).mp h A (s.app x)

/-- A map with a section, in particular an isomorphism, detects the frame condition. -/
theorem has_frame_iso (s : Hom Y X) (t : Hom X Y) (e : s.comp t = Morph.id _)
    (q : Hom X Form₂) : Lorentz.HasFrame (q.comp s) ↔ Lorentz.HasFrame q := by
  refine ⟨fun h => ?_, fun h => has_frame_pull h s⟩
  have k : Lorentz.HasFrame (q.comp (s.comp t)) := has_frame_pull h t
  rw [e] at k
  exact k

theorem strict_iso (s : Hom Y X) (t : Hom X Y) (e : s.comp t = Morph.id _)
    (f : Hom X line) : Order.Strict (f.comp s) ↔ Order.Strict f := by
  refine ⟨fun h => ?_, fun h => strict_pull h s⟩
  have k : Order.Strict (f.comp (s.comp t)) := strict_pull h t
  rw [e] at k
  exact k
end naturality

variable {L : Type} [Fintype L] {U W : Domain L}

theorem local_frame (q : Hom (Plain U) Form₂) :
    Lorentz.HasFrame q ↔ ∀ x : Point U, ∃ (W : Domain L) (i : W.carrier ⊆ U.carrier),
      x.val ∈ W.carrier ∧ ∃ e, Lorentz.Valid (q.comp (restrict i)) e := by
  constructor
  · unfold Lorentz.HasFrame
    rw [Lorentz.binders]
    intro h x
    obtain ⟨A,i,ha,a,h₁⟩ := local_exists.mp h x
    obtain ⟨B,j,hb,b,h₂⟩ := local_exists.mp h₁ ⟨x.val,ha⟩
    obtain ⟨C,k,hc,c,h₃⟩ := local_exists.mp h₂ ⟨x.val,hb⟩
    obtain ⟨W,l,hw,d,h₄⟩ := local_exists.mp h₃ ⟨x.val,hc⟩
    let e : K → Hom (Plain W) V := ![a.comp (restrict ((l.trans k).trans j)),
      b.comp (restrict (l.trans k)), c.comp (restrict l), d]
    refine ⟨W, ((l.trans k).trans j).trans i, hw, e, ?_⟩
    unfold Lorentz.Valid
    refine Eq.mp (congrArg (fun ρ => Holds (eval Conditions.frame ρ)) ?_) h₄
    apply Env.ext
    intro t v
    repeat' first | cases ‹Var _ _› | rfl
  · intro h
    apply (local_holds _).mpr
    intro x
    obtain ⟨W,i,hx,e,he⟩ := h x
    refine ⟨W,i,hx,?_⟩
    rw [reindex, formEnv_pull]
    exact Lorentz.has_frame he

theorem display_cut (i : W.carrier ⊆ U.carrier) (f : Functions U) :
    (display U f).comp (restrict i) = display W (cutScalar i f) := rfl

theorem gram_cut (i : W.carrier ⊆ U.carrier) (g : Matrix₂ U) :
    (gram g).comp (restrict i) = gram (Lorentz.map (cutScalar i) g) := by
  apply Coordinates.ext
  intro j
  apply Coordinates.ext
  intro k
  rw [← read_reindex, ← read_reindex]
  change (entry₂ (gram g) j k).comp _ = entry₂ _ j k
  rw [gram_entry, gram_entry]
  exact display_cut i (g j k)

theorem rows (g e : Matrix₂ U) :
    Lorentz.Valid (form (gram g)) (read (gram e)) ↔ Lorentz.Frame g e := by
  have values_eq (f : Matrix₂ U) {A : Stage} (x : (Plain U).space.obj A) :
      entries (gram f) x = Lorentz.map (atPlot x) f :=
    funext fun i => funext fun j => gram_values f x i j
  rw [Lorentz.at_stages]
  change (∀ A (x : (Plain U).space.obj A),
    Lorentz.Frame (entries (gram g) x) (entries (gram e) x)) ↔ _
  simp only [values_eq]
  constructor
  · intro h i j
    apply (display U).injective
    apply Morph.ext
    intro A x
    change atPlot x _ = atPlot x _
    rw [Lorentz.map_gram, apply_ite (atPlot x), Lorentz.map_sign, map_zero]
    exact h A x i j
  · exact fun h A x => h.map (atPlot x)

theorem global_frame (g : Matrix₂ U) :
    (∃ e, Lorentz.Valid (form (gram g)) e) ↔ ∃ e, Lorentz.Frame g e := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨t, et⟩ := gram_onto (tabulate e)
    refine ⟨t, (rows g t).mp ?_⟩
    rw [et, show read (tabulate e) = e from funext (entry e)]
    exact h
  · exact fun ⟨e,h⟩ => ⟨_, (rows g e).mpr h⟩

theorem near_framed (g : Matrix₂ U) :
    Lorentz.HasFrame (form (gram g)) ↔ NearFramed g := by
  rw [local_frame]
  unfold NearFramed
  refine forall_congr' fun x => exists_congr fun W => exists_congr fun i =>
    and_congr Iff.rfl ?_
  rw [Lorentz.form_pull, gram_cut, global_frame]

/-- The interpreted frame condition is the Lorentz signature at each point. -/
theorem frame_iff {g : Matrix₂ U} (symm : ∀ i j, g i j = g j i) :
    Lorentz.HasFrame (form (gram g)) ↔
      ∀ x : Point U, GR.Synthetic.Signature (fun ij => value x (g ij.1 ij.2)) :=
  (near_framed g).trans (near_framed_iff symm)

/-- An observation of a smooth function is its value at an ordinary point. -/
theorem observe_display (f : Functions U) {A : Stage} (x : (Plain U).space.obj A)
    (T : Test) (φ : Arrow A T.alg) (p : Point T.dom) :
    ∃ y : Point U, observe T φ p ((display U f).app x) = value y f := by
  obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective f
  let z : Pt U T.alg := x.val T φ
  refine ⟨⟨_, z.property _ (value_face T.shape p)⟩, ?_⟩
  rw [value_smooth]
  exact T.alg.reduce z.property _ (value_face T.shape p) f

theorem observe_generic (f : Functions U) (x : Point U) :
    observe (basic U) (Arrow.id _) x ((display U f).app (genericSection U)) = value x f := by
  obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective f
  rw [value_smooth]
  exact congrArg (eval x) (act_generic f)

/-- The interpreted sign condition is strict negativity at each point. -/
theorem strict_iff {U : Domain L} (f : Functions U) :
    Order.Strict (display U f) ↔ ∀ x : Point U, value x f < 0 := by
  rw [Order.reductions]
  constructor
  · intro h x
    rw [← observe_generic f x]
    exact h _ (genericSection U) (basic U) (Arrow.id _) x
  · intro h A x T φ p
    obtain ⟨y,e⟩ := observe_display f x T φ p
    exact e.trans_lt (h y)

#print axioms frame_iff
#print axioms strict_iff
#print axioms has_frame_iso
#print axioms strict_iso
end
end ToposProof.Gravity.Families
