import GR.ProbeAtlas

/-!
# Gluing timelike-field candidates and perfect path pairings

These descent statements are independent of a metric signature. They
apply to every manifold of the indicated finite model dimension.
-/
noncomputable section
namespace GR.Synthetic
open Fan
universe u v

theorem Etale.atMetric {X : Space.{u}} {Y : Space.{v}} {A : Stage} {x : X.obj A}
    {f : Morph X Y} (e : Etale f) (hy : Fans Y) {g : Bilinear X} {k : Bilinear Y}
    (iso : Isometry f g k) (m : AtMetric g x) : AtMetric k (f.app x) := by
  constructor
  · intro v w
    obtain ⟨b,rfl⟩ := (e x).surjective v
    obtain ⟨c,rfl⟩ := (e x).surjective w
    rw [iso,iso,m.1]
  intro a ha
  have h : IsCovector x (fun v => a (push f v)) := by
    intro L _ t c v
    exact (congrArg a (Fan.linear t (hy A L) f c v)).trans (ha (hy A L) _ _)
  obtain ⟨w,hw,uniq⟩ := m.2 (fun v => a (push f v)) (fun j => h j)
  refine ⟨push f w,?_,?_⟩
  · intro v
    obtain ⟨b,rfl⟩ := (e x).surjective v
    rw [iso,hw]
  · intro v hv
    obtain ⟨b,rfl⟩ := (e x).surjective v
    exact congrArg (push f) (uniq b fun t => (iso t b).symm.trans (hv (push f t)))

namespace Spacetime
open GR.Smooth GR.Smooth.Manifold FieldKind
open scoped ContDiff _root_.Manifold
variable (I : Type) [Fintype I] (M : Type) [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem metric_descent : AtlasDescent I M metric := by
  intro z h
  let b := fun p : M => (z p : MetricTensor _).val
  have c : Consistent (I:=I) (M:=M) (K:=Bool) b := fun p q => congrArg Subtype.val (h p q)
  let g := glueTensor b c
  have m : IsMetric g := by
    intro A y
    obtain ⟨p,x,rfl⟩ := representatives y
    apply Etale.atMetric (preferred I p).etale (glued_fans I M)
      (pull_isometry (glued_fans I M) _ g)
    change AtMetric (localTensor g p) x
    rw [show localTensor g p = b p from glue_local b c p]
    exact (z p : MetricTensor _).property A x
  refine ⟨(⟨g,m⟩ : MetricTensor _),fun p => Subtype.ext (glue_local b c p),?_⟩
  intro t ht
  apply Subtype.ext
  apply (tensorDescent I M Bool).injective
  exact Subtype.ext (funext fun p => (congrArg Subtype.val (ht p)).trans (glue_local b c p).symm)

private theorem fields_match
    (z : ∀ p : M, VectorField (chartSpace I p))
    (h : ∀ p q : M, vector.onProbe (firstProbe I p q) (z p) =
      vector.onProbe (nextProbe I p q) (z q)) :
    CompatibleMaps (Y:=T (glued I M)) (fun p => (T.map (into I p)).comp (z p).sectionMap) := by
  intro p q A x
  let b := firstProbe I p q
  let c := nextProbe I p q
  let v : VectorField (intersection I p q) := vector.onProbe b (z p)
  have l : v.Related (z p) b.map := Etale.field_related b.etale (z p)
  have r : v.Related (z q) c.map := by
    have e : v = Etale.field c.etale (z q) := h p q
    rw [e]
    intro B y
    exact Etale.field_related c.etale (z q) y
  exact (congrArg (into I p).app (l x).symm).trans
    ((joined (v.sectionMap.app x)).trans (congrArg (into I q).app (r x)))

theorem vector_descent : AtlasDescent I M vector := by
  intro z h
  let F := fun p => (T.map (into I p)).comp ((z p : VectorField _).sectionMap)
  let v : VectorField (glued I M) := {
    sectionMap := descend F (fields_match I M z h)
    foot := by
      intro A x
      obtain ⟨p,t,rfl⟩ := representatives x
      exact ((into I p).natural (reduceBase A) _).trans
        (congrArg (into I p).app ((z p : VectorField _).foot t)) }
  have e (p : M) : (z p : VectorField _).Related v (into I p) := fun _ => rfl
  refine ⟨v,fun p => (Etale.field_unique (preferred I p).etale (e p)).symm,?_⟩
  intro t ht
  apply local_injective
  funext p
  have a : (Etale.field (preferred I p).etale (t : VectorField _)).Related t (into I p) :=
    fun y => Etale.field_related (preferred I p).etale t y
  have b : Etale.field (preferred I p).etale (t : VectorField _) = (z p : VectorField _) := ht p
  rw [b] at a
  exact (local_unique _ p _ a).symm.trans (local_unique _ p _ (e p))

theorem metrics_ready : metric.Ready (glued_fans I M) := ready I M _ glues_metric (metric_descent I M)

theorem vectors_ready : vector.Ready (glued_fans I M) := ready I M _ glues_vector (vector_descent I M)

end Spacetime
end GR.Synthetic
