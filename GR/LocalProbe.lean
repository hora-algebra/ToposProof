import GR.RealPoints

/-!
# Locally represented maps between smooth presentations

The glued presheaf uses a single chart for each generalized point.
A smooth change of atlas need only become representable after covering
the parameter open. We use étale probes and permit precisely this
locality. A lift must act on all stages of its smaller open.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth
universe u v w
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {U V : Domain I} {W : Domain J} {D : Domain K}
  {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

structure Probe (U : Domain I) (X : Space.{u}) where
  map : Morph (openSpace U) X
  etale : Etale map

namespace Probe
@[ext] theorem ext {p q : Probe U X} (h : p.map = q.map) : p = q := by
  cases p
  cases q
  congr

def id (U : Domain I) : Probe U (openSpace U) := ⟨Morph.id _, Etale.id _⟩

def inc (h : V.carrier ⊆ U.carrier) : Probe V (openSpace U) :=
  ⟨includeOpen h, include_etale h⟩

def pre (p : Probe U X) (q : Probe W (openSpace U)) : Probe W X :=
  ⟨p.map.comp q.map, Etale.comp p.etale q.etale⟩

def value (p : Probe U X) (x : Point U) : X.obj body := p.map.app (bodyPoint x)

theorem pre_value (p : Probe U X) (q : Probe W (openSpace U)) (x : Point W) :
    (p.pre q).value x = p.value (realPoint (q.value x)) := rfl

theorem shrink (p : Probe W (openSpace U)) (h : V.carrier ⊆ U.carrier) (x : Point W)
    (hx : (p.value x).val ∈ V.carrier) :
    ∃ (L : Domain J) (sub : L.carrier ⊆ W.carrier), x.val ∈ L.carrier ∧
      ∃ q : Probe L (openSpace V), (inc h).pre q = p.pre (inc sub) := by
  obtain ⟨L,sub,mem,g,e,k⟩ := restrict_probe p.etale h x hx
  exact ⟨L,sub,mem,⟨g,e⟩,ext k⟩

end Probe

def Matches (a : X.obj body → Y.obj body) (p : Probe U X) (q : Probe U Y) : Prop :=
  ∀ x : Point U, a (p.value x) = q.value x

theorem Matches.pre {a : X.obj body → Y.obj body} {p : Probe U X} {q : Probe U Y}
    (h : Matches a p q) (r : Probe W (openSpace U)) :
    Matches a (p.pre r) (q.pre r) := fun x => h (realPoint (r.value x))

structure LocalMap (X : Space.{u}) (Y : Space.{v}) where
  act : X.obj body → Y.obj body
  localize {I : Type} [Fintype I] {U : Domain I} (p : Probe U X) (x : Point U) :
    ∃ (V : Domain I) (h : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
      ∃ q : Probe V Y, Matches act (p.pre (.inc h)) q

namespace LocalMap

def ofEtale (f : Morph X Y) (e : Etale f) : LocalMap X Y where
  act := f.app
  localize p x := ⟨_,Set.Subset.rfl,x.property,
    ⟨f.comp p.map,Etale.comp e p.etale⟩,fun _ => rfl⟩

def comp (b : LocalMap Y Z) (a : LocalMap X Y) : LocalMap X Z where
  act := b.act ∘ a.act
  localize p x := by
    obtain ⟨V,h,hx,q,hq⟩ := a.localize p x
    obtain ⟨W,k,hx,r,hr⟩ := b.localize q ⟨x.val,hx⟩
    refine ⟨W,k.trans h,hx,r,fun t => ?_⟩
    exact (congrArg b.act (Matches.pre hq (.inc k) t)).trans (hr t)

end LocalMap

structure LocalEquiv (X : Space.{u}) (Y : Space.{v}) where
  toMap : LocalMap X Y
  invMap : LocalMap Y X
  left : Function.LeftInverse invMap.act toMap.act
  right : Function.RightInverse invMap.act toMap.act

def LocalEquiv.symm (e : LocalEquiv X Y) : LocalEquiv Y X :=
  ⟨e.invMap,e.toMap,e.right,e.left⟩

theorem LocalEquiv.reverse (e : LocalEquiv X Y) {p : Probe U X} {q : Probe U Y}
    (h : Matches e.toMap.act p q) : Matches e.invMap.act q p := by
  intro x
  rw [← h x,e.left]

end GR.Synthetic
