import GR.LocalProbe

/-!
# A descent criterion for natural field operations

A type of fields has restriction maps along étale morphisms. Its two
descent tests are ordinary gluing on open covers and recovery from
compatible probes into the chosen presentation. We keep those proofs
separate from the abstract change-of-presentation argument.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth

structure FieldKind where
  obj : Space.{0} → Type 1
  pull {X Y : Space.{0}} (hx : Fans X) (hy : Fans Y) (f : Morph X Y) (e : Etale f) :
    obj Y → obj X
  identity {X : Space.{0}} (hx : Fans X) (z : obj X) :
    pull hx hx (.id X) (Etale.id X) z = z
  compose {X Y Z : Space.{0}} (hx : Fans X) (hy : Fans Y) (hz : Fans Z)
      (f : Morph X Y) (g : Morph Y Z) (e : Etale f) (k : Etale g) (z : obj Z) :
    pull hx hy f e (pull hy hz g k z) = pull hx hz (g.comp f) (Etale.comp k e) z

namespace FieldKind
variable (P : FieldKind) {X Y : Space.{0}} {I J : Type} [Fintype I] [Fintype J]
  {U V : Domain I} {W : Domain J}

abbrev At (U : Domain I) := P.obj (openSpace U)

def test (h : Fans X) (p : Probe U X) : P.obj X → P.At U :=
  P.pull (Tensor.chart_fans U) h p.map p.etale

def onProbe (p : Probe W (openSpace U)) : P.At U → P.At W :=
  P.test (Tensor.chart_fans U) p

def cut (s : V.carrier ⊆ U.carrier) : P.At U → P.At V :=
  P.onProbe (.inc s)

theorem test_pre (h : Fans X) (p : Probe U X) (q : Probe W (openSpace U)) (z : P.obj X) :
    P.onProbe q (P.test h p z) = P.test h (p.pre q) z :=
  P.compose _ _ _ _ _ _ _ _

theorem on_pre {K : Type} [Fintype K] {D : Domain K} (p : Probe W (openSpace U))
    (q : Probe D (openSpace W)) (z : P.At U) :
    P.onProbe q (P.onProbe p z) = P.onProbe (p.pre q) z :=
  P.test_pre _ _ _ _

theorem cut_pre (h : Fans X) (p : Probe U X) (s : V.carrier ⊆ U.carrier) (z : P.obj X) :
    P.cut s (P.test h p z) = P.test h (p.pre (.inc s)) z := P.test_pre h _ _ _

def Agree (V : Point U → Domain I) (z : ∀ x, P.At (V x)) : Prop :=
  ∀ x y : Point U,
    P.cut (V:=meet (V x) (V y)) (fun _ h => h.1) (z x) =
    P.cut (V:=meet (V x) (V y)) (fun _ h => h.2) (z y)

def Glues : Prop :=
  ∀ {I : Type} [Fintype I] {U : Domain I} (V : Point U → Domain I)
    (sub : ∀ x, (V x).carrier ⊆ U.carrier) (_ : ∀ x : Point U, x.val ∈ (V x).carrier)
    (z : ∀ x, P.At (V x)), P.Agree V z → ∃! t : P.At U, ∀ x, P.cut (sub x) t = z x

theorem local_eq (h : P.Glues) {s t : P.At U}
    (eq : ∀ x : Point U, ∃ (V : Domain I) (k : V.carrier ⊆ U.carrier),
      x.val ∈ V.carrier ∧ P.cut k s = P.cut k t) : s = t := by
  choose V sub mem hs using eq
  let z := fun x => P.cut (sub x) t
  have c : P.Agree V z := by
    intro x y
    unfold z cut
    rw [P.on_pre,P.on_pre]
    rfl
  exact (h V sub mem z c).unique hs (fun _ => rfl)

def Descends (h : Fans X) : Prop :=
  ∀ (z : ∀ {I : Type} [Fintype I] {U : Domain I}, Probe U X → P.At U),
    (∀ {I J : Type} [Fintype I] [Fintype J] {U : Domain I} {V : Domain J}
      (p : Probe U X) (q : Probe V (openSpace U)), P.onProbe q (z p) = z (p.pre q)) →
    ∃! w : P.obj X, ∀ {I : Type} [Fintype I] {U : Domain I} (p : Probe U X), P.test h p w = z p

theorem test_ext {h : Fans X} (d : P.Descends h) {s t : P.obj X}
    (p : ∀ {I : Type} [Fintype I] {U : Domain I} (a : Probe U X), P.test h a s = P.test h a t) :
    s = t := by
  exact (d (fun a => P.test h a t) (fun a b => P.test_pre h a b t)).unique
    (fun a => p a) (fun _ => rfl)

theorem descends_open (U : Domain I) : P.Descends (Tensor.chart_fans U) := by
  intro z h
  refine ⟨z (.id U),fun p => h (.id U) p,fun w hw => ?_⟩
  exact (P.identity _ w).symm.trans (hw (.id U))

end FieldKind
end GR.Synthetic
