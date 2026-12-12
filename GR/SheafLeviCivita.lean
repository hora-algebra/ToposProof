import GR.SheafConnection

/-!
# Uniqueness of the sheaf connector

Three squares give a polarization identity directly on formal tests.
Separation of the metric and locality of double paths turn this into
uniqueness as a morphism on the full sheaf of double paths.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Fan
universe u
variable {X : Space.{u}} (G : Pairing X)

def Separates : Prop :=
  ∀ (W : Test) {x : X.obj W.alg} (v w : TangentAt X x),
    (∀ t, pairingAt G W v t = pairingAt G W w t) → v = w

theorem separating (metric : Perfect G) (frame : Framed X) : Separates G := by
  intro W x v w h
  obtain ⟨I,_fin,⟨F⟩⟩ := frame x
  apply F.basis.injective
  funext i
  have cov : IsCovector x (fun z => F.basis z i) := fun h c u => F.linear h c u i
  obtain ⟨t,ht,_⟩ := (metric W x).2 (fun z => F.basis z i) (fun h => cov h)
  rw [← ht,← ht,h]

namespace Connection
variable (K : Connection X)

theorem polarization (h : K.LeviCivita G) (m : Perfect G)
    (W : Test) {x : X.obj W.alg} {a b c : TangentAt X x}
    (y : Square a b) (z : Square a c) (s : Square b c) :
    pairingAt G W (K.eval W y) c + pairingAt G W (K.eval W y) c =
      (pairingAt G W.tangent y.leg z.leg).snd +
        (pairingAt G W.tangent y.transpose.leg s.leg).snd -
        (pairingAt G W.tangent z.transpose.leg s.transpose.leg).snd := by
  erw [h.2 W y z,h.2 W y.transpose s,h.2 W z.transpose s.transpose,h.1,h.1,h.1,
    (m W x).1 b (K.eval W z)]
  have k (r s t : W.alg.ring) : r + r = r + s + (r + t) - (s + t) := by ring
  exact k _ _ _

theorem unique (L : Connection X) (h : K.LeviCivita G) (j : L.LeviCivita G)
    (m : Perfect G) (fr : Framed X) (sq : HasSquares X) : K = L := by
  apply Connection.ext
  intro W x a b y
  apply separating G m fr W
  intro c
  obtain ⟨z⟩ := sq x a c
  obtain ⟨s⟩ := sq x b c
  have e := (K.polarization G h m W y z s).trans (L.polarization G j m W y z s).symm
  apply sub_eq_zero.mp
  apply W.alg.halve
  rw [sub_add_sub_comm,e,sub_self]

end Connection

structure Transport (K : Connection X) where
  lift (W : Test) {x : X.obj W.alg} (a b : TangentAt X x) : Square a b
  horizontal (W : Test) {x : X.obj W.alg} (a b : TangentAt X x) :
    K.eval W (lift W a b) = zeroPath x
  uniq (W : Test) {x : X.obj W.alg} {a b : TangentAt X x} (s : Square a b) :
    K.eval W s = zeroPath x → s = lift W a b

instance {K : Connection X} : Subsingleton (Transport K) where
  allEq h j := by
    have e : @h.lift = @j.lift := by
      funext W x a b
      exact j.uniq W _ (h.horizontal W a b)
    cases h
    cases j
    congr

def transportOf (K : Connector X) (h : K.Complete) : Transport (connectionOf K) where
  lift _ {_} a b := K.lift h a b
  horizontal _ {_} a b := K.lift_horizontal h a b
  uniq _ {_ a b} s e := (h a b).choose_spec.2 s e

end GR.Synthetic.Formal
