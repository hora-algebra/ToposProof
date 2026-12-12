import GR.LocalTangent

/-!
# Tuples in the fibres of a map

For any index type the based tuple construction preserves sheaves.
For finite index types it also preserves local isomorphisms of maps.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v w z
variable {A B : Stage} {X : Space.{u}} {P : Space.{v}} {Y : Space.{w}} {Q : Space.{z}} {K : Type}

structure Fibre (p : Morph P X) (K : Type) (A : Stage) where
  base : X.obj A
  leg : K → P.obj A
  origin (k : K) : p.app (leg k) = base

namespace Fibre
variable {p : Morph P X} {q : Morph Q Y}

@[ext] theorem ext {x y : Fibre p K A} (b : x.base = y.base)
    (e : ∀ k, x.leg k = y.leg k) : x = y := by
  cases x
  cases y
  congr
  exact funext e

def change (φ : Arrow A B) (x : Fibre p K A) : Fibre p K B where
  base := X.map φ x.base
  leg k := P.map φ (x.leg k)
  origin k := (p.natural φ _).symm.trans (congrArg (X.map φ) (x.origin k))

abbrev space (p : Morph P X) (K : Type) : Space where
  obj := Fibre p K
  map := change
  identity _ := ext (X.identity _) fun _ => P.identity _
  composition φ ψ _ := ext (X.composition φ ψ _) fun _ => P.composition φ ψ _

def baseMap (p : Morph P X) (K : Type) : Morph (space p K) X :=
  ⟨fun x => x.base,fun _ _ => rfl⟩

def legMap (p : Morph P X) (k : K) : Morph (space p K) P :=
  ⟨fun x => x.leg k,fun _ _ => rfl⟩

theorem sheaf (hx : IsSheaf X) (hp : IsSheaf P) (p : Morph P X) (K : Type) :
    IsSheaf (space p K) := by
  intro A S c m
  obtain ⟨x,hx',ux⟩ := hx _ c ⟨fun φ a => (m.val φ a).base,
    fun φ a ψ => congrArg Fibre.base (m.natural φ a ψ)⟩
  let L (k : K) : FamilyOn P S := ⟨fun φ a => (m.val φ a).leg k,
    fun φ a ψ => congrArg (fun t => t.leg k) (m.natural φ a ψ)⟩
  let z := fun k => (hp _ c (L k)).choose
  have e (k : K) {B : Stage} (φ : Arrow A B) (a : S.holds φ) :
      P.map φ (z k) = (m.val φ a).leg k := (hp _ c (L k)).choose_spec.1 φ a
  have b (k : K) : p.app (z k) = x := by
    apply hx.separated c
    intro B φ a
    rw [p.natural,e k φ a,hx' φ a]
    exact (m.val φ a).origin k
  refine ⟨⟨x,z,b⟩,fun φ a => ext (hx' φ a) (fun k => e k φ a),fun t ht => ?_⟩
  exact ext (ux t.base fun φ a => congrArg base (ht φ a)) fun k =>
    (hp _ c (L k)).choose_spec.2 (t.leg k) fun φ a => congrArg (fun r => r.leg k) (ht φ a)

def map (K : Type) (f : Morph X Y) (g : Morph P Q) (e : q.comp g = f.comp p) :
    Morph (space p K) (space q K) where
  app x := ⟨f.app x.base,fun k => g.app (x.leg k),fun k =>
    (congrArg (fun m => m.app (x.leg k)) e).trans (congrArg f.app (x.origin k))⟩
  natural _ _ := ext (f.natural _ _) fun _ => g.natural _ _

end Fibre

def every (U : K → Truth A) : Truth A where
  holds φ := ∀ k, (U k).holds φ
  stable φ ψ h k := (U k).stable φ ψ (h k)

theorem covers_every [Fintype K] {U : K → Truth A} (c : ∀ k, Covers (U k)) :
    Covers (every U) := by
  classical
  let partialCover (s : Finset K) : Truth A :=
    ⟨fun φ => ∀ k ∈ s, (U k).holds φ,fun φ ψ h k m => (U k).stable φ ψ (h k m)⟩
  have cover (s : Finset K) : Covers (partialCover s) := by
    induction s using Finset.induction_on with
    | empty => exact fun _ _ => local_of_mem (fun _ a => (Finset.notMem_empty _ a).elim)
    | @insert k s _ h =>
      refine (h.both (c k)).mono ?_
      intro B φ a j m
      rcases Finset.mem_insert.mp m with rfl|hj
      · exact a.2
      · exact a.1 j hj
  exact (cover Finset.univ).mono fun _ h k => h k (Finset.mem_univ _)

end GR.Synthetic.Formal
