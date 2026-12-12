import GR.Horizontal

/-!
# Two routes across an infinitesimal square

Parallel transport along a path is the horizontal lift over the generic
infinitesimal. An evaluated step is obtained by substitution. Two lifts in
succession yield a vector at the far corner of a double path, including
its mixed coefficient. The reverse route uses the canonical flip.
-/
noncomputable section
namespace GR.Synthetic
open Fan TrivSqZeroExt
open scoped DualNumber
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {x : X.obj A}
    {a b c : TangentAt X x}

def PairsZero (g : Bilinear X) : Prop :=
  ∀ {A : Stage} {x : X.obj A} (v : TangentAt X x),
    g.value (zeroPath x) v = 0 ∧ g.value v (zeroPath x) = 0

theorem open_zero {I : Type} [Fintype I] [DecidableEq I] {U : Smooth.Domain I}
    (g : Bilinear (openSpace U)) : PairsZero g := by
  intro A x v
  have e (i : I) : coords x (zeroPath x) i = 0 := rfl
  simp only [Bilinear.components, e, zero_mul, mul_zero, Finset.sum_const_zero, and_self]

theorem Square.first_term (g : Bilinear X) (s : Square a b) (t : Square a c) :
    (g.value s.leg t.leg).fst = g.value b c := by
  refine (g.val.property _ _ (reduceBase A) (.of a.val (Tensor.two s.leg t.leg))).trans ?_
  refine congrArg (g.val.val A) (PathTuple.ext a.property ?_)
  intro k
  cases k
  · exact t.vertical
  · exact s.vertical

def pathAt (a : TangentAt X x) (d : Inf A) : X.obj A :=
  X.map ((Arrow.id A).evaluate d) a.val

namespace Connector
variable (K : Connector X) (h : K.Complete) (g : Bilinear X)

def parallel (a b : TangentAt X x) : TangentAt X a.val := (K.lift h a b).leg

theorem pair_parallel (co : K.Compatible g) (hz : PairsZero g) (a b c : TangentAt X x) :
    g.value (K.parallel h a b) (K.parallel h a c) = inl (g.value b c) := by
  apply TrivSqZeroExt.ext
  · exact Square.first_term g _ _
  · change (g.value (K.lift h a b).leg (K.lift h a c).leg).snd = 0
    rw [co,show K.eval (K.lift h a b) = _ from K.lift_horizontal h a b,
      show K.eval (K.lift h a c) = _ from K.lift_horizontal h a c,
      (hz c).1,(hz b).2,zero_add]

def step (a : TangentAt X x) (d : Inf A) (b : TangentAt X x) : TangentAt X (pathAt a d) :=
  T.change ((Arrow.id A).evaluate d) (K.parallel h a b)

theorem pair_step (co : K.Compatible g) (hz : PairsZero g)
    (a b c : TangentAt X x) (d : Inf A) :
    g.value (K.step h a d b) (K.step h a d c) = g.value b c := by
  unfold step
  erw [Bilinear.change, K.pair_parallel h g co hz]
  exact (Arrow.id A).evaluate_inl d _

def route (s : Square a b) (r : TangentAt X x) : TangentAt X s.point :=
  K.parallel h s.leg (K.parallel h a r)

theorem flip_twice (z : X.obj A.tangent.tangent) :
    X.map (swapAxes A) ((flip X).app z) = z := by
  change X.map (swapAxes A) (X.map (swapAxes A) z) = z
  rw [← X.composition,swap_twice,X.identity]

def reverseRoute (s : Square a b) (r : TangentAt X x) : TangentAt X s.point :=
  ⟨X.map (swapAxes A).tangent (K.route h s.transpose r).val, by
    have e := (T.change (swapAxes A) (K.route h s.transpose r)).property
    exact e.trans (flip_twice (X:=X) s.point)⟩

theorem pair_route (co : K.Compatible g) (hz : PairsZero g)
    (s : Square a b) (r t : TangentAt X x) :
    g.value (K.route h s r) (K.route h s t) = inl (inl (g.value r t)) := by
  unfold route
  erw [K.pair_parallel h g co hz,K.pair_parallel h g co hz]

/-- The reverse-route vector is tested against the direct-route vector.
The sign convention gives the commutator in the order (a,b). -/
def observation (s : Square a b) (r t : TangentAt X x) : A.ring :=
  (g.value (K.reverseRoute h s r) (K.route h s t)).snd.snd

theorem route_through (L : Connector Y) (k : L.Complete) (f : Morph X Y) (e : Etale f)
    (eq : (T.map f).comp K.map = L.map.comp (T.map (T.map f)))
    (s : Square a b) (r : TangentAt X x) :
    push f (K.route h s r) = L.route k (s.through f) (push f r) := by
  have ht {B : Stage} {u : X.obj B} (v w : TangentAt X u) :
      push f (K.parallel h v w) = L.parallel k (push f v) (push f w) :=
    Subtype.ext (congrArg Square.point (K.lift_through h L k f e eq v w))
  unfold route
  erw [ht,ht]
  rfl

theorem reverse_through (L : Connector Y) (k : L.Complete) (f : Morph X Y) (e : Etale f)
    (eq : (T.map f).comp K.map = L.map.comp (T.map (T.map f)))
    (s : Square a b) (r : TangentAt X x) :
    push f (K.reverseRoute h s r) = L.reverseRoute k (s.through f) (push f r) := by
  have h0 := congrArg Subtype.val (K.route_through h L k f e eq s.transpose r)
  have hh : f.app (K.route h s.transpose r).val =
      (L.route k (s.through f).transpose (push f r)).val := by
    rw [Square.transpose_through]
    exact h0
  exact Subtype.ext ((f.natural (swapAxes A).tangent _).symm.trans
    (congrArg (Y.map (swapAxes A).tangent) hh))

theorem observation_through (L : Connector Y) (k : L.Complete)
    (f : Morph X Y) (e : Etale f) (j : Bilinear Y) (iso : Isometry f g j)
    (eq : (T.map f).comp K.map = L.map.comp (T.map (T.map f)))
    (s : Square a b) (r t : TangentAt X x) :
    L.observation k j (s.through f) (push f r) (push f t) = K.observation h g s r t := by
  unfold observation
  erw [← K.reverse_through h L k f e eq, ← K.route_through h L k f e eq, iso]

end Connector

namespace Spacetime
open scoped ContDiff Manifold
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem pairs_zero (g : Bilinear (glued I M)) : PairsZero g := by
  intro A y v
  obtain ⟨p,x,rfl⟩ := representatives y
  obtain ⟨u,rfl⟩ := (push_bijective x).surjective v
  rw [← push_zero]
  have h : Isometry (into I p) (localTensor g p) g := pull_isometry (glued_fans I M) _ _
  rw [h,h]
  exact open_zero _ u

end Spacetime
end GR.Synthetic
