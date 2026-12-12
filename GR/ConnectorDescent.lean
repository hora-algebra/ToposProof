import GR.IsometricPaths

/-!
# Local-to-global construction of the connector

For an étale family covering all generalized points, take local symmetric
metric connectors. The three-square test ensures that any two local
answers agree after mapping into the common space. The proof works
before a choice of coordinates or finite dimension.
-/
noncomputable section
namespace GR.Synthetic
open Fan TrivSqZeroExt
open scoped DualNumber
universe u v w
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {g : Bilinear X}

def Answer (g : Bilinear X) (z : X.obj A.tangent.tangent) (r : X.obj A.tangent) : Prop :=
  ∃ (x : X.obj A) (a b : TangentAt X x) (s : Square a b) (v : TangentAt X x),
    s.point = z ∧ v.val = r ∧ PairingTest g s v

namespace Answer
variable {z : X.obj A.tangent.tangent} {r t : X.obj A.tangent}

theorem unique (sep : Separates g) (sq : HasSquares X) (h : Answer g z r) (k : Answer g z t) :
    r = t := by
  obtain ⟨x,a,b,s,v,rfl,rfl,hv⟩ := h
  obtain ⟨y,c,d,u,w,e,rfl,hw⟩ := k
  have ex : y = x := u.origin.symm.trans ((congrArg (center X).app e).trans s.origin)
  subst y
  have ac : c = a := Subtype.ext (u.horizontal.symm.trans
    ((congrArg (row X).app e).trans s.horizontal))
  have bd : d = b := Subtype.ext (u.vertical.symm.trans
    ((congrArg (col X).app e).trans s.vertical))
  subst c d
  have us : u = s := Square.ext e
  subst u
  exact congrArg Subtype.val (PairingTest.unique sep sq hv hw)

theorem foot (h : Answer g z r) : X.map (reduceBase A) r = (center X).app z := by
  obtain ⟨x,a,b,s,v,rfl,rfl,_⟩ := h
  exact v.property.trans s.origin.symm

theorem local_result (f : Morph Y X) (e : Etale f) (m : IsMetric g)
    (k : Bilinear Y) (iso : Isometry f k g) (K : Connector Y) (lc : K.LeviCivita k)
    (s : Y.obj A.tangent.tangent) :
    Answer g (f.app s) (f.app (K.map.app s)) := by
  let x := (center Y).app s
  let a : TangentAt Y x := ⟨(row Y).app s,rfl⟩
  let b : TangentAt Y x := ⟨(col Y).app s,(same_center s).symm⟩
  let t : Square a b := ⟨s,rfl,rfl⟩
  have sym (u v : TangentAt Y x) : k.value u v = k.value v u := by
    rw [← iso u v, ← iso v u, (m A _).1]
  exact ⟨_,_,_,t.through f,push f (K.eval t),rfl,rfl,
    PairingTest.forward e iso (fun z w => K.test lc sym t z w)⟩

end Answer

structure LocalConnectors (g : Bilinear X) (P : Type w) where
  domain : P → Space.{v}
  leg (p : P) : Morph (domain p) X
  etale (p : P) : Etale (leg p)
  cover {A : Stage} (x : X.obj A) : ∃ (p : P) (v : (domain p).obj A), (leg p).app v = x
  tensor (p : P) : Bilinear (domain p)
  isometry (p : P) : Isometry (leg p) (tensor p) g
  connector (p : P) : Connector (domain p)
  leviCivita (p : P) : (connector p).LeviCivita (tensor p)

namespace LocalConnectors
variable {P : Type w} (F : LocalConnectors.{u,v,w} g P) (m : IsMetric g)
  (sep : Separates g) (sq : HasSquares X)

include F m in
theorem exists_answer (z : X.obj A.tangent.tangent) : ∃ t, Answer g z t := by
  obtain ⟨p,s,rfl⟩ := F.cover z
  exact ⟨_, Answer.local_result _ (F.etale p) m _ (F.isometry p) _ (F.leviCivita p) s⟩

def chosen (F : LocalConnectors g P) (m : IsMetric g) (z : X.obj A.tangent.tangent) :
    X.obj A.tangent := (F.exists_answer m z).choose

include sep sq in
theorem local_eq (p : P) (s : (F.domain p).obj A.tangent.tangent) :
    F.chosen m ((F.leg p).app s) = (F.leg p).app ((F.connector p).map.app s) :=
  Answer.unique sep sq (F.exists_answer m _).choose_spec
    (Answer.local_result _ (F.etale p) m _ (F.isometry p) _ (F.leviCivita p) s)

def global (F : LocalConnectors g P) (m : IsMetric g) (sep : Separates g)
    (sq : HasSquares X) : Connector X where
  map := {
    app := F.chosen m
    natural {A B} φ z := by
      obtain ⟨p,t,rfl⟩ := F.cover z
      change X.map φ.tangent (F.chosen m ((F.leg p).app t)) =
        F.chosen m (X.map φ.tangent.tangent ((F.leg p).app t))
      rw [F.local_eq m sep sq, (F.leg p).natural, (F.leg p).natural, F.local_eq m sep sq]
      exact congrArg (F.leg p).app ((F.connector p).map.natural φ t) }
  covers z := (F.exists_answer m z).choose_spec.foot

theorem global_symmetric :
    (F.global m sep sq).Symmetric := by
  intro A z
  obtain ⟨p,t,rfl⟩ := F.cover z
  change F.chosen m (X.map (swapAxes A) ((F.leg p).app t)) =
    F.chosen m ((F.leg p).app t)
  rw [(F.leg p).natural, F.local_eq m sep sq, F.local_eq m sep sq]
  exact congrArg (F.leg p).app ((F.leviCivita p).1 t)

theorem along {p : P} {x : (F.domain p).obj A} {a b : TangentAt (F.domain p) x}
    (y : Square a b) :
    (F.global m sep sq).eval (y.through (F.leg p)) = push (F.leg p) ((F.connector p).eval y) :=
  Subtype.ext (F.local_eq m sep sq p y.point)

theorem global_compatible : (F.global m sep sq).Compatible g := by
  intro A x a b c s t
  obtain ⟨p,z,rfl⟩ := F.cover x
  obtain ⟨a',rfl⟩ := (F.etale p z).surjective a
  obtain ⟨b',rfl⟩ := (F.etale p z).surjective b
  obtain ⟨c',rfl⟩ := (F.etale p z).surjective c
  obtain ⟨y,rfl,_⟩ := Square.lift (F.etale p) s
  obtain ⟨w,rfl,_⟩ := Square.lift (F.etale p) t
  rw [F.along, F.along, F.isometry p, F.isometry p]
  exact (congrArg snd (F.isometry p y.leg w.leg)).trans ((F.leviCivita p).2 y w)

theorem global_lc : (F.global m sep sq).LeviCivita g :=
  ⟨F.global_symmetric m sep sq,F.global_compatible m sep sq⟩

end LocalConnectors
end GR.Synthetic
