import GR.DoublePaths

/-!
# Levi-Civita uniqueness without coordinates

A connector assigns one vector over the centre of each double path.
Symmetry exchanges the two infinitesimal directions. The metric law is
the first coefficient of a pairing of two vectors along the same path.
Three squares with sides (a,b), (a,c), (b,c) determine the pairing of
the connector with c. This argument needs neither linearity of a candidate
connector nor a previously constructed covariant derivative.
-/

noncomputable section
namespace GR.Synthetic
open Fan TrivSqZeroExt
open scoped DualNumber

universe u
variable {X : Space.{u}} {A : Stage} {x : X.obj A}
  {a b c : TangentAt X x}

structure Connector (X : Space.{u}) where
  map : Morph (T (T X)) (T X)
  covers {A : Stage} (z : X.obj A.tangent.tangent) :
    (T.projection X).app (map.app z) = (center X).app z

def Separates (g : Bilinear X) : Prop :=
  ∀ {A : Stage} {x : X.obj A} (v w : TangentAt X x),
    (∀ t, g.value v t = g.value w t) → v = w

def Framed (X : Space.{u}) : Prop :=
  ∀ {A : Stage} (x : X.obj A), ∃ (I : Type) (_ : Fintype I), Nonempty (Frame (X:=X) x I)

theorem separates (g : MetricTensor X) (frame : Framed X) : Separates g.val := by

  intro A x v w h
  obtain ⟨I,_fin,⟨F⟩⟩ := frame x
  apply F.basis.injective
  funext i
  have cov : IsCovector x (fun z => F.basis z i) := fun h c u => F.linear h c u i
  obtain ⟨t,ht,_⟩ := (g.property A x).2 (fun z => F.basis z i) (fun h => cov h)
  rw [← ht, ← ht, h]

namespace Connector

variable (K : Connector X) (g : Bilinear X)

def eval (z : Square a b) : TangentAt X x :=
  ⟨K.map.app z.point, (K.covers _).trans z.origin⟩

def Symmetric : Prop :=
  ∀ {A : Stage} (z : X.obj A.tangent.tangent), K.map.app ((flip X).app z) = K.map.app z

def Compatible : Prop :=
  ∀ {A : Stage} {x : X.obj A} {a b c : TangentAt X x} (y : Square a b) (z : Square a c),
    (g.value y.leg z.leg).snd = g.value (K.eval y) c + g.value b (K.eval z)

def LeviCivita : Prop := K.Symmetric ∧ K.Compatible g

theorem symmetric_eval (h : K.Symmetric) (z : Square a b) :
    K.eval z.transpose = K.eval z := Subtype.ext (h _)

theorem polarization (h : K.LeviCivita g)
    (sym : ∀ v w : TangentAt X x, g.value v w = g.value w v)
    (y : Square a b) (z : Square a c) (s : Square b c) :
    g.value (K.eval y) c + g.value (K.eval y) c =
      (g.value y.leg z.leg).snd + (g.value y.transpose.leg s.leg).snd -
        (g.value z.transpose.leg s.transpose.leg).snd := by
  rw [h.2 y z,h.2 y.transpose s,h.2 z.transpose s.transpose,
      K.symmetric_eval h.1 y,K.symmetric_eval h.1 z,K.symmetric_eval h.1 s,
      sym b (K.eval z)]
  ring

theorem eval_unique (L : Connector X) (hK : K.LeviCivita g) (hL : L.LeviCivita g)
    (metric : IsMetric g) (sep : Separates g) (squares : HasSquares X) (y : Square a b) :
    K.eval y = L.eval y := by
  apply sep
  intro c
  obtain ⟨z⟩ := squares x a c
  obtain ⟨s⟩ := squares x b c
  have e := (K.polarization g hK (metric A x).1 y z s).trans
    (L.polarization g hL (metric A x).1 y z s).symm
  apply sub_eq_zero.mp
  apply A.halve
  rw [sub_add_sub_comm, e, sub_self]

theorem unique (L : Connector X) (hK : K.LeviCivita g) (hL : L.LeviCivita g)
    (metric : IsMetric g) (sep : Separates g) (squares : HasSquares X) : K = L := by
  have e : K.map = L.map := by
    apply Morph.ext
    intro A z
    let v : TangentAt X ((center X).app z) := ⟨(row X).app z,rfl⟩
    let w : TangentAt X ((center X).app z) := ⟨(col X).app z,(same_center z).symm⟩
    let s : Square v w := ⟨z,rfl,rfl⟩
    exact congrArg Subtype.val (K.eval_unique g L hK hL metric sep squares s)
  cases K
  cases L
  congr

end Connector
end GR.Synthetic
