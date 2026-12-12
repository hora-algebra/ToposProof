import GR.EtaleConnection

/-!
# The Einstein predicate restricts along étale maps

This result works for arbitrary spaces with infinitesimal fans, before
any smooth realization is provided. It includes the horizontal-lift,
curvature and contraction witnesses, not only the last balance test.
-/
noncomputable section
namespace GR.Synthetic
open Fan
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage}
  {f : Morph X Y} {g : MetricTensor X} {j : MetricTensor Y}

namespace Etale
variable (e : Etale f) (hx : Fans X) (hy : Fans Y)

include hx in
theorem ricci (K : Connector Y) (h : K.Complete) {b : Bilinear X} {c r : Bilinear Y}
    (iso : Isometry f b c) (hR : K.Ricci h c r) :
    (e.connection K).Ricci (e.complete K h) b (Tensor.pull hy f r) := by
  intro A x v w
  obtain ⟨L,hL,t⟩ := hR A (f.app x) (push f v) (push f w)
  let P := fun a => (e.tangent x).symm (L (push f a))
  have eq (a : TangentAt X x) : push f (P a) = L (push f a) := e.inverse _
  refine ⟨P,?_,?_⟩
  · intro a s u
    rw [← iso, eq, hL _ (s.through f)]
    exact (e.connection K).observation_through (e.complete K h) b K h f e c iso
      (e.intertwines K) s v u
  · rw [← pull_isometry hy f r]
    exact e.trace_back hx t eq

include e hx in
theorem contraction {b : Bilinear X} {c r : Bilinear Y} {s : Scalar Y}
    (iso : Isometry f b c) (h : Contraction c r s) :
    Contraction b (Tensor.pull hy f r) (restrict f s) := by
  intro A x
  obtain ⟨L,hL,t⟩ := h A (f.app x)
  let P := fun a => (e.tangent x).symm (L (push f a))
  have eq (a : TangentAt X x) : push f (P a) = L (push f a) := e.inverse _
  refine ⟨P,?_,e.trace_back hx t eq⟩
  intro v w
  rw [← iso,eq,hL,pull_isometry hy f r]

def data (e : Etale f) (hx : Fans X) (hy : Fans Y) (iso : Isometry f g.val j.val)
    (d : IntrinsicData j) : IntrinsicData g where
  connection := e.connection d.connection
  leviCivita := e.leviCivita _ iso d.leviCivita
  lifts := e.complete _ d.lifts
  ricci := Tensor.pull hy f d.ricci
  measured := e.ricci hx hy _ _ iso d.measured
  scalar := restrict f d.scalar
  contracted := e.contraction hx hy iso d.contracted

end Etale

theorem Einstein.localize {Λ κ : Scalar Y} {S : Bilinear Y} (h : Einstein j Λ κ S)
    (hx : Fans X) (hy : Fans Y) (e : Etale f) (iso : Isometry f g.val j.val) :
    Einstein g (restrict f Λ) (restrict f κ) (Tensor.pull hy f S) := by
  obtain ⟨d,k⟩ := h
  refine ⟨e.data hx hy iso d,?_⟩
  intro A x v w
  have b := k A (f.app x) (push f v) (push f w)
  rw [pull_isometry hy f d.ricci, iso, pull_isometry hy f S] at b
  exact b

theorem Einstein.pull {Λ κ : Scalar Y} {S : Bilinear Y} (h : Einstein j Λ κ S)
    (hx : Fans X) (hy : Fans Y) (e : Etale f) :
    Einstein (e.metric hx hy j) (restrict f Λ) (restrict f κ) (Tensor.pull hy f S) :=
  h.localize hx hy e (pull_isometry hy f j.val)

end GR.Synthetic
