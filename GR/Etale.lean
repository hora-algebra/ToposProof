import GR.IsometricTrace

/-!
# Restricting geometric objects along an étale map

An étale map is bijective on tangent fibres at all stages. Both the
map and its inverse on a fibre respect finite infinitesimal combinations
when the corresponding fans exist. This transports perfect pairings.
-/
noncomputable section
namespace GR.Synthetic
open Fan
universe u v w
variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} {A : Stage} {x : X.obj A}
  {f : Morph X Y} {g : Morph Y Z} {I : Type}

namespace Etale
variable (e : Etale f)

theorem comp (k : Etale g) (h : Etale f) : Etale (g.comp f) :=
  fun x => (k (f.app x)).comp (h x)

def tangent (e : Etale f) (x : X.obj A) : TangentAt X x ≃ TangentAt Y (f.app x) :=
  Equiv.ofBijective _ (e x)

theorem apply (a : TangentAt X x) : e.tangent x a = push f a := rfl

theorem inverse (v : TangentAt Y (f.app x)) :
    push f ((e.tangent x).symm v) = v := (e.tangent x).apply_symm_apply v

theorem lift_push (a : TangentAt X x) : (e.tangent x).symm (push f a) = a :=
  (e.tangent x).symm_apply_apply a

theorem linear [Fintype I] (hx : Fans X) (k : Preserves Y (Fan.diagram A I))
    (c : I → A.ring) (v : I → TangentAt Y (f.app x)) :
    (e.tangent x).symm (combine k c v) =
      combine (hx A I) c (fun i => (e.tangent x).symm (v i)) := by
  apply (e x).injective
  rw [e.inverse, Fan.linear _ k f]
  simp only [e.inverse]

def forward (e : Etale f) (hx : Fans X) (F : Frame (X:=X) x I) :
    Frame (X:=Y) (f.app x) I where
  basis := (e.tangent x).symm.trans F.basis
  linear h c v i := by
    simp only [Equiv.trans_apply,e.linear hx h,F.linear]

include e in
theorem trace_back (hx : Fans X)
    {L : TangentAt X x → TangentAt X x} {R : TangentAt Y (f.app x) → TangentAt Y (f.app x)}
    {a : A.ring} (h : HasTrace R a) (eq : ∀ w, push f (L w) = R (push f w)) :
    HasTrace L a := by
  intro I _ _ E
  let F := e.forward hx E
  apply Eq.trans _ (h I F)
  apply Finset.sum_congr rfl
  intro i _
  change _ = E.basis ((e.tangent x).symm (R (push f (E.basisVector i)))) i
  rw [← eq,e.lift_push]

include e in
theorem reflect_metric (hx : Fans X) {b : Bilinear X} {k : MetricTensor Y}
    (iso : Isometry f b k.val) : IsMetric b := by
  intro A x
  constructor
  · intro v w
    rw [← iso,← iso, (k.property A _).1]
  intro a ha
  let c := fun v => a ((e.tangent x).symm v)
  have hc : IsCovector (f.app x) c := by
    intro I _ h t v
    unfold c
    rw [e.linear hx h,ha]
  obtain ⟨u,hu,uniq⟩ := (k.property A (f.app x)).2 c (fun t => hc t)
  refine ⟨(e.tangent x).symm u,?_,?_⟩
  · intro v
    rw [← iso, e.inverse, hu]
    exact congrArg a (e.lift_push v)
  · intro w hw
    apply (e x).injective
    rw [e.inverse]
    apply uniq
    intro v
    obtain ⟨t,rfl⟩ := (e x).surjective v
    rw [iso,hw]
    exact congrArg a (e.lift_push t).symm

def metric (e : Etale f) (hx : Fans X) (hy : Fans Y) (k : MetricTensor Y) :
    MetricTensor X := ⟨Tensor.pull hy f k.val, e.reflect_metric hx (pull_isometry hy f k.val)⟩

include e in
theorem frames (hy : Fans Y) (h : Framed Y) : Framed X := by
  intro A x
  obtain ⟨I,i,⟨F⟩⟩ := h (f.app x)
  exact ⟨I,i,⟨F.back hy e⟩⟩

include e in
theorem squares (h : HasSquares Y) : HasSquares X := by
  intro A x a b
  obtain ⟨z⟩ := h (f.app x) (push f a) (push f b)
  exact ⟨(Square.lift e z).choose⟩

include e in
theorem eq_of_fibre {s t : X.obj A.tangent}
    (base : X.map (reduceBase A) s = X.map (reduceBase A) t) (h : f.app s = f.app t) :
    s = t := by
  let v : TangentAt X (X.map (reduceBase A) t) := ⟨s,base⟩
  let w : TangentAt X (X.map (reduceBase A) t) := ⟨t,rfl⟩
  have a : push f v = push f w := Subtype.ext h
  exact congrArg Subtype.val ((e _).injective a)

end Etale
end GR.Synthetic
