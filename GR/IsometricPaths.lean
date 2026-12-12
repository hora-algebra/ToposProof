import GR.Connector

/-!
# Étale isometries preserve the metric law for double paths

A map bijective on every tangent fibre lifts double paths uniquely, with
both sides specified. The three-square characterization can therefore be
checked before or after an étale isometric change of presentation.
-/
noncomputable section
namespace GR.Synthetic
open Fan TrivSqZeroExt
open scoped DualNumber
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {x : X.obj A}
  {a b c : TangentAt X x} {g : Bilinear X} {k : Bilinear Y} {f : Morph X Y}

def Etale (f : Morph X Y) : Prop :=
  ∀ {A : Stage} (x : X.obj A), Function.Bijective (push f (x:=x))

def Isometry (f : Morph X Y) (g : Bilinear X) (k : Bilinear Y) : Prop :=
  ∀ {A : Stage} {x : X.obj A} (a b : TangentAt X x), k.value (push f a) (push f b) = g.value a b

theorem pull_isometry (h : Fans Y) (f : Morph X Y) (k : Bilinear Y) :
    Isometry f (Tensor.pull h f k) k := by
  intro A x v w
  change _ = k.val.val A (PathTuple.along f (.of x (Tensor.two v w)))
  rw [PathTuple.along_of]
  exact congrArg (fun b => k.val.val A (PathTuple.of (f.app x) b))
    (funext fun b => by cases b <;> rfl)

namespace Square

@[ext] theorem ext {y z : Square a b} (e : y.point = z.point) : y = z := by
  cases y
  cases z
  congr

theorem transpose_through (y : Square a b) (f : Morph X Y) :
    (y.through f).transpose = y.transpose.through f :=
  ext (f.natural (swapAxes A) y.point)

theorem lift (h : Etale f) (z : Square (push f a) (push f b)) :
    ∃! y : Square a b, y.through f = z := by
  obtain ⟨t,ht⟩ := (h a.val).surjective z.leg
  have e : f.app t.val = z.point := congrArg Subtype.val ht
  let w : TangentAt X x := ⟨(col X).app t.val, by
    refine (same_center (X:=X) (A:=A) t.val).symm.trans ?_
    exact (congrArg (T.projection X).app t.property).trans a.property⟩
  have hb : w = b := by
    apply (h x).injective
    apply Subtype.ext
    exact (f.natural (reduceBase A).tangent t.val).symm.trans
      ((congrArg (col Y).app e).trans z.vertical)
  refine ⟨⟨t.val,t.property,congrArg Subtype.val hb⟩,ext e,?_⟩
  intro s hs
  have ht' : push f s.leg = push f t :=
    Subtype.ext ((congrArg Square.point hs).trans e.symm)
  exact ext (congrArg Subtype.val ((h a.val).injective ht'))

end Square

def PairingTest (g : Bilinear X) (y : Square a b) (w : TangentAt X x) : Prop :=
  ∀ {c : TangentAt X x} (z : Square a c) (s : Square b c),
    g.value w c + g.value w c =
      (g.value y.leg z.leg).snd + (g.value y.transpose.leg s.leg).snd -
        (g.value z.transpose.leg s.transpose.leg).snd

theorem PairingTest.unique (sep : Separates g) (squares : HasSquares X)
    {y : Square a b} {v w : TangentAt X x} (hv : PairingTest g y v)
    (hw : PairingTest g y w) : v = w := by
  apply sep
  intro c
  obtain ⟨z⟩ := squares x a c
  obtain ⟨s⟩ := squares x b c
  apply sub_eq_zero.mp
  apply A.halve
  rw [sub_add_sub_comm, hv z s, hw z s, sub_self]

theorem PairingTest.forward (e : Etale f) (h : Isometry f g k) {y : Square a b}
    {v : TangentAt X x} (test : PairingTest g y v) :
    PairingTest k (y.through f) (push f v) := by
  intro t z s
  obtain ⟨c,rfl⟩ := (e x).surjective t
  obtain ⟨w,rfl,_⟩ := Square.lift e z
  obtain ⟨u,rfl,_⟩ := Square.lift e s
  rw [Square.transpose_through,Square.transpose_through,Square.transpose_through,h]
  have he {a b c : TangentAt X x} (t : Square a b) (k' : Square a c) :
      k.value (t.through f).leg (k'.through f).leg = g.value t.leg k'.leg := h t.leg k'.leg
  rw [he,he,he]
  exact test w u

theorem Connector.test (K : Connector X) (lc : K.LeviCivita g)
    (sym : ∀ v w : TangentAt X x, g.value v w = g.value w v) (y : Square a b) :
    PairingTest g y (K.eval y) :=
  fun z s => K.polarization g lc sym y z s

theorem Connector.isometry {K : Connector X} {L : Connector Y}
    (hK : K.LeviCivita g) (hL : L.LeviCivita k) (m : IsMetric k)
    (sep : Separates k) (sq : HasSquares Y) (e : Etale f) (h : Isometry f g k)
    (y : Square a b) : push f (K.eval y) = L.eval (y.through f) := by
  have sym (v w : TangentAt X x) : g.value v w = g.value w v := by
    rw [← h v w, ← h w v, (m A _).1]
  exact PairingTest.unique sep sq (PairingTest.forward e h (fun z s => K.test hK sym y z s))
    (fun z s => L.test hL (m A _).1 _ z s)

end GR.Synthetic
