import GR.SheafVectors

/-!
# Lorentz signature and strict inequalities

Signature is tested on four tangent paths at formal points. Strict
inequalities are tested on all plots after every substitution to a
formal open and reduction at an ordinary point. They also descend
through open covers.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime Fan
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {M : Type u} [TopologicalSpace M] [ChartedSpace (Four → ℝ) M]
  [IsManifold 𝓘(ℝ, Four → ℝ) ∞ M]

def Lorentz (G : Pairing X) : Prop :=
  ∀ (W : Test) (x : X.obj W.alg) (p : Point W.dom),
    ∃ (h : Preserves X (Fan.diagram W.alg Four)) (v : Four → TangentAt X x),
      ∀ s t : Four → ℝ, value W.shape p (pairingAt G W (combine h (W.alg.scalar ∘ s) v)
        (combine h (W.alg.scalar ∘ t) v)) = minkowski s t

theorem lorentz_iff (g : Bilinear (glued Four M)) :
    Lorentz (tensorOf g) ↔ LorentzSignature g := by
  simp only [Lorentz,pairingOf]
  refine ⟨?_,fun h W x p => h W.alg x _ (value_face _ _)⟩
  intro h A y a ha
  obtain ⟨p,x,rfl⟩ := representatives y
  let U := Smooth.Manifold.patch Four p
  let z : Here Four p (chartStage U) := genericPoint U
  let φ : Arrow (chartStage U) A := classify x.property
  let b := a.comp φ.hom
  have hb : b ∈ (chartStage U).faces := φ.faces a ha
  obtain ⟨t,ht⟩ := faces [] U b hb
  have f : HasLorentzFrame g ((into Four p).app z) b := by
    rw [ht]
    exact h (basic U) _ t
  have e := (signature_criterion (localFrame z) g _ (local_gram g z) b hb (glued_fan Four M _ _)).mp f
  apply (signature_criterion (localFrame x) g _ (local_gram g x) a ha (glued_fan Four M _ _)).mpr
  have eq (i j : Four) : b (atMatrix g z i j) = a (atMatrix g x i j) := by
    have d := ((bilinear Four M g).val p i j).property _ _ (classify x.property) z
    erw [reindex_generic] at d
    exact congrArg a d
  simp only [eq] at e
  exact e

def Negative (F : FunctionOn X) : Prop :=
  ∀ (A : Stage) (y : (complete X).obj A) (W : Test) (φ : Arrow A W.alg) (p : Point W.dom),
    observe W φ p (F.app y) < 0

theorem negative_iff (F : FunctionOn X) :
    Negative F ↔ ∀ W (x : X.obj W.alg) (p : Point W.dom), value W.shape p (scalarAt F W x) < 0 := by
  refine ⟨fun h W x p => h _ ((unitMap X).app x) W (Arrow.id _) p,?_⟩
  intro h A y W φ p
  obtain ⟨V,i,m,x,e⟩ := (unit_local X).onto y W φ p
  let q : Point V := ⟨p.val,m⟩
  have k := h (W.sub V) x q
  unfold scalarAt at k
  rw [e,← F.natural] at k
  exact (observe_cut W φ (F.app y) i q) ▸
    (show observe (W.sub V) ((W.res i).comp φ) q (F.app y) < 0 from k)

end GR.Synthetic.Formal
