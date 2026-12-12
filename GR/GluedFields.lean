import GR.GluedSpace
import GR.GlobalFunctions

/-!
# Global vector fields on the glued object

An actual section of the tangent projection is equivalent to a family
of chart sections whose restrictions are related to the same field on
each intersection. The scalar action and the Lie bracket commute with
this identification.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold VectorField
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A : Stage}
  (v : VectorField (glued I M)) (p q : M)

def lifted (x : Here I p A) : Here I p A.tangent :=
  (lift_tangent x (v.sectionMap.app ((into I p).app x)) (v.foot _)).choose

theorem lifted_spec (x : Here I p A) :
    (into I p).app (lifted v p x) = v.sectionMap.app ((into I p).app x) :=
  (lift_tangent x _ (v.foot _)).choose_spec.1

def localField : VectorField (chartSpace I p) where
  sectionMap := {
    app := lifted v p
    natural {A B} φ x := by
      apply into_injective p
      change (into I p).app ((chartSpace I p).map φ.tangent (lifted v p x)) = _
      rw [← (into I p).natural, lifted_spec, lifted_spec, ← (into I p).natural φ x]
      exact v.sectionMap.natural φ _ }
  foot {A} x := by
    apply into_injective p
    change (into I p).app ((chartSpace I p).map (reduceBase A) (lifted v p x)) = _
    rw [← (into I p).natural, lifted_spec]
    exact v.foot _

theorem local_related : (localField v p).Related v (into I p) :=
  fun x => lifted_spec v p x

theorem local_unique (w : VectorField (chartSpace I p)) (h : w.Related v (into I p)) :
    w = localField v p := by
  apply VectorField.ext
  intro A x
  exact into_injective p ((h x).trans (lifted_spec v p x).symm)

theorem local_injective : Function.Injective (fun z : VectorField (glued I M) => localField z) := by
  intro s t h
  apply VectorField.ext
  intro A x
  obtain ⟨q,y,rfl⟩ := representatives x
  rw [← lifted_spec, ← lifted_spec]
  exact congrArg (fun f : ∀ p : M, VectorField (chartSpace I p) =>
    (into I q).app ((f q).sectionMap.app y)) h

variable [DecidableEq I]

/-- The inverse Jacobian in a matching family is forced by the section law. -/
theorem local_match :
    ((atlas I M).left (p,q)).vec (components _ (localField v p)) =
    ((atlas I M).right (p,q)).vec (components _ (localField v q)) := by
  let l : Restriction (Synthetic.patch (Smooth.Manifold.patch I p))
      (Synthetic.patch (common I p q)) := (atlas I M).left (p,q)
  let r : Restriction (Synthetic.patch (Smooth.Manifold.patch I q))
      (Synthetic.patch (common I p q)) := (atlas I M).right (p,q)
  let z := VectorField.pull l (localField v p)
  have h : z.Related (localField v p) (leg I p q) := pull_related l _ (left_subst I p q) (localField v p)
  have k : z.Related (localField v q) (other I p q) := by
    intro A x
    apply into_injective q
    change (into I q).app ((other I p q).app (z.sectionMap.app x)) =
      (into I q).app (lifted v q _)
    rw [← joined, lifted_spec, ← joined]
    have e : (leg I p q).app (z.sectionMap.app x) = lifted v p ((leg I p q).app x) := h x
    rw [e, lifted_spec]
  have e := pull_unique r _ (right_subst I p q) _ _ k
  have c := congrArg (components (common I p q)) e
  simp only [z, VectorField.pull, Equiv.apply_symm_apply] at c
  exact c

def readFields : (atlas I M).Vector :=
  ⟨fun p => components _ (localField v p), fun e => local_match v e.1 e.2⟩

variable (a : (atlas I M).Vector)

def onChart : VectorField (chartSpace I p) :=
  (components (Smooth.Manifold.patch I p)).symm (a.val p)

theorem onChart_join {A : Stage} (x : Pt (common I p q) A) :
    (into I p).app ((onChart p a).sectionMap.app ((leg I p q).app x)) =
    (into I q).app ((onChart q a).sectionMap.app ((other I p q).app x)) := by
  let l : Restriction (Synthetic.patch (Smooth.Manifold.patch I p))
      (Synthetic.patch (common I p q)) := (atlas I M).left (p,q)
  let r : Restriction (Synthetic.patch (Smooth.Manifold.patch I q))
      (Synthetic.patch (common I p q)) := (atlas I M).right (p,q)
  have e : VectorField.pull l (onChart p a) = VectorField.pull r (onChart q a) := by
    unfold VectorField.pull onChart
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg (components (common I p q)).symm (a.property (p,q))
  have h := pull_related l _ (left_subst I p q) (onChart p a) x
  have k := pull_related r _ (right_subst I p q) (onChart q a) x
  rw [← h, ← k, e]
  exact joined _

def writeFields : VectorField (glued I M) where
  sectionMap := descend (fun p => (T.map (into I p)).comp (onChart p a).sectionMap)
    (fun p q _ x => onChart_join p q a x)
  foot {A} x := by
    obtain ⟨p,y,rfl⟩ := representatives x
    change (glued I M).map (reduceBase A)
      ((into I p).app ((onChart p a).sectionMap.app y)) = _
    rw [(into I p).natural]
    exact congrArg (into I p).app ((onChart p a).foot y)

theorem write_onChart : localField (writeFields a) p = onChart p a :=
  (local_unique (writeFields a) p (onChart p a) (fun _ => rfl)).symm

variable (I M)

/-- Every chartwise smooth field is recovered as an actual D-path section. -/
def vectorFields : VectorField (glued I M) ≃ (atlas I M).Vector where
  toFun z := readFields z
  invFun := writeFields
  left_inv z := by
    apply local_injective
    funext p
    change localField (writeFields (readFields z)) p = localField z p
    rw [write_onChart]
    exact (components _).symm_apply_apply (localField z p)
  right_inv a := by
    apply Subtype.ext
    funext p
    change components _ (localField (writeFields a) p) = _
    rw [write_onChart]
    exact (components _).apply_symm_apply (a.val p)

def manifoldScalars : Scalar (glued I M) ≃ Smooth.Manifold.RealFunctions I M :=
  (globalScalars I M).trans (syntheticFunctions I M)

def manifoldFields : VectorField (glued I M) ≃ (classicalAtlas I M).Vector :=
  (vectorFields I M).trans (presentation I M).vector.symm

variable {I M}

theorem action (f : Scalar (glued I M)) :
    globalScalars I M (v.operate f) =
    Atlas.along (vectorFields I M v) (globalScalars I M f) := by
  apply Subtype.ext
  funext p
  change Synthetic.restrict (into I p) (v.operate f) = _
  rw [← VectorField.natural _ (local_related v p), coordinates]
  rfl

def globalLie (v w : VectorField (glued I M)) : VectorField (glued I M) :=
  (vectorFields I M).symm (Atlas.lie (vectorFields I M v) (vectorFields I M w))

theorem globalLie_operate (w : VectorField (glued I M)) (f : Scalar (glued I M)) :
    (globalLie v w).operate f = v.operate (w.operate f) - w.operate (v.operate f) := by
  apply (globalScalars I M).injective
  rw [action, globalLie, Equiv.apply_symm_apply]
  apply Subtype.ext
  funext p
  rw [Atlas.lie_operates]
  rw [← action, ← action, ← action, ← action]
  rfl

end GR.Synthetic.Spacetime
