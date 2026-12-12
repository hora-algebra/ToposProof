import GR.SheafObserver

/-!
# A connector on double internal paths

The source is the iterated exponential by the sheaf of infinitesimals.
We test it using formal squares and require that the result be a path
at their common centre. For a smooth manifold the formal path lift
exists uniquely by the fibre equivalence.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Fan
universe u
variable {X : Space.{u}} {A : Stage}

abbrev sheafTT (X : Space.{u}) := exponential Delta (sheafT X)

def doubleUnit (X : Space.{u}) : Morph (T (T X)) (sheafTT X) :=
  (sheafPaths (path_sheaf X)).inv.comp
    ((sample (T (sheafT X))).comp (T.map (pathUnit X)))

theorem double_local (X : Space.{u}) : LocalIso (doubleUnit X) :=
  (local_inv _).comp ((sample_local _).comp (path_local X).tangent)

def doubleComparison (X : Space.{u}) : Iso (complete (T (T X))) (sheafTT X) :=
  comparison (unit_local _) (double_local X) (complete_sheaf _) (IsSheaf.exp (path_sheaf X) _)

structure Connection (X : Space.{u}) where
  map : Morph (sheafTT X) (sheafT X)
  eval (W : Test) {x : X.obj W.alg} {a b : TangentAt X x} : Square a b → TangentAt X x
  reads (W : Test) {x : X.obj W.alg} {a b : TangentAt X x} (z : Square a b) :
    map.app ((doubleUnit X).app z.point) = (pathUnit X).app (eval W z).val

def connectionOf (K : Connector X) : Connection X where
  map := (double_local X).extend (path_sheaf X) ((pathUnit X).comp K.map)
  eval _ {_ _ _} z := K.eval z
  reads _ {_ _ _} z := (double_local X).extend_app (path_sheaf X) ((pathUnit X).comp K.map) z.point

theorem formal_ext {Z : Space.{v}} (s : IsSheaf Z) {f g : Morph X Z}
    (h : ∀ (W : Test) (x : X.obj W.alg), f.app x = g.app x) : f = g := by
  apply Morph.ext
  intro A x
  apply ((sampleIso s).component A).injective
  apply Sample.ext
  intro W φ
  exact (f.natural φ x).trans ((h W _).trans (g.natural φ x).symm)

namespace Connection
variable (K : Connection X) (G : Pairing X)

def Symmetric :=
  ∀ (W : Test) {x : X.obj W.alg} {a b : TangentAt X x} (z : Square a b),
    K.eval W z.transpose = K.eval W z

def Compatible :=
  ∀ (W : Test) {x : X.obj W.alg} {a b c : TangentAt X x} (y : Square a b) (z : Square a c),
    (pairingAt G W.tangent y.leg z.leg).snd =
      pairingAt G W (K.eval W y) c + pairingAt G W b (K.eval W z)

def LeviCivita := K.Symmetric ∧ K.Compatible G

theorem of_leviCivita {L : Connector X} {g : Bilinear X} (h : L.LeviCivita g) :
    (connectionOf L).LeviCivita (tensorOf g) := by
  refine ⟨fun _ {_ _ _} z => L.symmetric_eval h.1 z,?_⟩
  intro W x a b c y z
  erw [pairingOf,pairingOf,pairingOf]
  exact h.2 y z

theorem ext {K L : Connection X} (e : ∀ (W : Test) {x : X.obj W.alg}
    {a b : TangentAt X x} (s : Square a b), K.eval W s = L.eval W s) : K = L := by
  have m : K.map = L.map := by
    apply (double_local X).ext (path_sheaf X)
    apply formal_ext (path_sheaf X)
    intro W z
    let v : TangentAt X ((center X).app z) := ⟨(row X).app z,rfl⟩
    let w : TangentAt X ((center X).app z) := ⟨(col X).app z,(same_center z).symm⟩
    let s : Square v w := ⟨z,rfl,rfl⟩
    have h := K.reads W s
    rw [e] at h
    exact h.trans (L.reads W s).symm
  have r : @K.eval = @L.eval := by
    funext W x a b s
    exact e W s
  cases K
  cases L
  congr

end Connection
end GR.Synthetic.Formal
