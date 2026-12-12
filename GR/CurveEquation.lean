import GR.CurveComponents

/-!
# The chart equation for intrinsic parallelism

Horizontality for every generalized instant is equivalent to a
classical linear equation on the open interval. This is an equivalence
of predicates on actual maps into the tangent space.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Fan Set
open scoped ContDiff
variable {I : Type} [Fintype I] {U : Domain I} {J : Set ℝ}
  {o : IsOpen J} {c : LineOf o (openSpace U)} {A : Stage}
  {w : Along c}

def Along.fromComponents (c : LineOf o (openSpace U))
    (v : I → Functions (time o)) : Along c :=
  ⟨{
    app s := liftPoint (c.app s) (fun i => (v i).val _ s)
    natural φ s := by
      apply Subtype.ext
      funext i
      refine (φ.tangent_apply _).trans ?_
      exact TrivSqZeroExt.ext (congrArg (fun p => p.val i) (c.natural φ s))
        ((v i).property _ _ φ s) },fun _ => rfl⟩

def liftField (c : LineOf o (openSpace U)) {v : ℝ → Vec I}
    (h : ContDiffOn ℝ ∞ v J) : Along c :=
  Along.fromComponents c fun i =>
    smoothEquiv _ (mk _ (fun t => v (t ()) i) ((contDiffOn_pi.mp h i).comp
      (contDiff_apply ℝ (fun _ : Unit => ℝ) ()).contDiffOn (fun _ m => m)))

theorem liftField_eq (c : LineOf o (openSpace U)) {v : ℝ → Vec I}
    (h : ContDiffOn ℝ ∞ v J) : EqOn (liftField c h).field v J := by
  intro t ht
  rw [Along.field_eq _ ht]
  rfl

def acceleration (K : Connector (openSpace U)) (w : Along c) : Along c :=
  ⟨K.map.comp (velocity o w.val),fun s => (K.covers _).trans (w.square s).origin⟩

theorem horizontal_real (K : Connector (openSpace U)) :
    Horizontal K w ↔ ∀ t, ∀ m : t ∈ J, K.Horizontal (w.square (instant o m)) := by
  refine ⟨fun h _ m => horizontal_iff.mp h _,fun h => ?_⟩
  have e : acceleration K w = Along.fromComponents c 0 := by
    apply Along.field_ext
    intro t m
    rw [Along.field_eq _ m,Along.field_eq _ m]
    exact congrArg (coords _) (h t m)
  intro B s
  exact congrArg (fun z : Along c => z.val.app s) e

theorem read_value (f : Functions U) (p : Pt U body) :
    Grid.read p f = value f p.val := by
  obtain ⟨g,rfl⟩ := (smoothEquiv _).surjective f
  unfold value
  rw [RingEquiv.symm_apply_apply]
  exact (ext_val g.val (realPoint p)).symm

theorem horizontal_equation (Γ : Symbols U) (w : Along c) :
    Horizontal (Grid.connect Γ) w ↔ Parallel Γ (track c) w.field := by
  rw [horizontal_real]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [Grid.horizontal_iff]
  have d := w.field_deriv ht
  rw [track_eq c ht, (track_deriv c ht).deriv, w.field_eq ht]
  have b (f : Functions U) := read_value f (c.app (instant o ht))
  unfold force
  simp_rw [← b]
  exact ⟨fun e => e ▸ d,fun h => d.unique h⟩

theorem freeFall_equation (Γ : Symbols U) (c : LineOf o (openSpace U)) :
    FreeFall (Grid.connect Γ) c ↔ Geodesic Γ J (track c).path (speed c).field := by
  rw [FreeFall,horizontal_equation]
  constructor
  · intro h t ht
    have d : HasDerivAt (track c).path ((speed c).field t) t := by
      rw [Along.field_eq _ ht]
      exact track_deriv c ht
    specialize h t ht
    rw [d.deriv] at h
    exact ⟨(track c).maps ht,d,h⟩
  intro h t ht
  rw [(h t ht).2.1.deriv]
  exact (h t ht).2.2

end GR.Synthetic.Motion
