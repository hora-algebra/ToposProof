import GR.Connector

/-!
# Trace on an infinitesimal tangent fibre

The trace condition is tested in every finite frame. A single matrix
description suffices to prove it in all frames, even when the index types
differ. The proof uses both resolutions of the identity and finite sums.
-/
noncomputable section
namespace GR.Synthetic
open Fan
universe u
variable {X : Space.{u}} {I J : Type} {A : Stage} {x : X.obj A}

def HasTrace (L : TangentAt X x → TangentAt X x) (t : A.ring) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : Frame (X:=X) x I),
    ∑ i, F.basis (L (F.basisVector i)) i = t

def Contraction (g r : Bilinear X) (s : Scalar X) : Prop :=
  ∀ (A : Stage) (x : X.obj A), ∃ L : TangentAt X x → TangentAt X x,
    (∀ v w, g.value v (L w) = r.value v w) ∧ HasTrace L (s.val A x)

theorem HasTrace.unique (frame : Framed X) {L : TangentAt X x → TangentAt X x}
    {t s : A.ring} (h : HasTrace L t) (k : HasTrace L s) : t = s := by
  classical
  obtain ⟨I,_fin,⟨F⟩⟩ := frame x
  exact (h I F).symm.trans (k I F)

namespace Frame
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (E : Frame (X:=X) x I) (F : Frame (X:=X) x J)

omit [Fintype J] [DecidableEq J] in
theorem change_basis (h : Fans X) (v : TangentAt X x) (j : J) :
    F.basis v j = ∑ i, E.basis v i * F.basis (E.basisVector i) j := by
  have e := F.linear (h A I) (E.basis v) E.basisVector j
  rw [E.resolve] at e
  exact e

omit [Fintype I] in
theorem change_inverse (h : Fans X) (i k : I) :
    ∑ j, F.basis (E.basisVector i) j * E.basis (F.basisVector j) k =
      if k = i then 1 else 0 := by
  rw [← change_basis F E h]
  simp [basisVector, GR.axis]

theorem trace_matrix (h : Fans X) (L : TangentAt X x → TangentAt X x)
    (P : I → I → A.ring)
    (rep : ∀ v i, E.basis (L v) i = ∑ j, E.basis v j * P i j) :
    HasTrace L (∑ i, P i i) := by
  intro J _ _ F
  have val (j : J) :
      F.basis (L (F.basisVector j)) j =
      ∑ i, ∑ k, F.basis (E.basisVector i) j * E.basis (F.basisVector j) k * P i k := by
    rw [change_basis E F h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rep, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,change_inverse E F h]
  simp

end Frame

theorem contraction_unique (frame : Framed X) {g : MetricTensor X}
    {r : Bilinear X} {s t : Scalar X}
    (hs : Contraction g.val r s) (ht : Contraction g.val r t) : s = t := by
  apply Subtype.ext
  funext A x
  obtain ⟨L,hL,h⟩ := hs A x
  obtain ⟨K,hK,k⟩ := ht A x
  have e : L = K := by
    funext v
    apply separates g frame
    intro w
    exact ((g.property A x).1 _ _).trans ((hL w v).trans
      ((hK w v).symm.trans ((g.property A x).1 _ _)))
  subst K
  exact HasTrace.unique frame h k

end GR.Synthetic
