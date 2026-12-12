import GR.ConnectorDerivative

/-!
# Horizontal double paths and infinitesimal parallel transport

A double path extends a vector along a displacement. Horizontality
means that the connector gives the constant path at the origin. The
solution with any two initial sides exists and is unique.
-/
noncomputable section
namespace GR.Synthetic
open Fan TrivSqZeroExt
open scoped DualNumber
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A B : Stage} {x : X.obj A}
  {a b : TangentAt X x}

def zeroPath (x : X.obj A) : TangentAt X x :=
  ⟨X.map (includeBase A) x, by
    rw [← X.composition, show (reduceBase A).comp (includeBase A) = Arrow.id A from
      Arrow.ext fun _ => rfl, X.identity]⟩

theorem push_zero (f : Morph X Y) (x : X.obj A) :
    push f (zeroPath x) = zeroPath (f.app x) := Subtype.ext (f.natural _ _).symm

def T.change (φ : Arrow A B) (v : TangentAt X x) : TangentAt X (X.map φ x) :=
  ⟨X.map φ.tangent v.val, ((T.projection X).natural φ v.val).symm.trans
    (congrArg (X.map φ) v.property)⟩

theorem Bilinear.change (g : Bilinear X) (φ : Arrow A B) (v w : TangentAt X x) :
    g.value (T.change φ v) (T.change φ w) = φ.hom (g.value v w) := by
  refine Eq.trans ?_ (g.val.property _ _ φ (.of x (Tensor.two v w))).symm
  refine congrArg (g.val.val B) (PathTuple.ext ?_ ?_)
  · rfl
  intro k
  cases k <;> rfl

namespace Connector
variable (K : Connector X)

def Horizontal (s : Square a b) : Prop := K.eval s = zeroPath x

def Complete : Prop :=
  ∀ {A : Stage} {x : X.obj A} (a b : TangentAt X x), ∃! s : Square a b, K.Horizontal s

def lift (h : K.Complete) (a b : TangentAt X x) : Square a b := (h a b).choose

theorem lift_horizontal (h : K.Complete) (a b : TangentAt X x) :
    K.Horizontal (K.lift h a b) := (h a b).choose_spec.1

theorem horizontal_through (L : Connector Y) (f : Morph X Y) (e : Etale f)
    (eq : (T.map f).comp K.map = L.map.comp (T.map (T.map f))) (s : Square a b) :
    L.Horizontal (s.through f) ↔ K.Horizontal s := by
  have he : push f (K.eval s) = L.eval (s.through f) :=
    Subtype.ext (congrArg (fun t => t.app s.point) eq)
  unfold Horizontal
  rw [← he,← push_zero]
  exact (e x).injective.eq_iff

theorem lift_through (h : K.Complete) (L : Connector Y) (hL : L.Complete)
    (f : Morph X Y) (e : Etale f)
    (eq : (T.map f).comp K.map = L.map.comp (T.map (T.map f))) (a b : TangentAt X x) :
    (K.lift h a b).through f = L.lift hL (push f a) (push f b) :=
  (hL _ _).unique ((K.horizontal_through L f e eq _).mpr (K.lift_horizontal h a b))
    (L.lift_horizontal hL _ _)

end Connector

namespace Grid
open GR.Smooth
variable {I : Type} [Fintype I] {U : Domain I} {x : Pt U A}
    (Γ : I → I → I → Functions U) {a b : TangentAt (openSpace U) x}

theorem horizontal_iff (s : Square a b) :
    (connect Γ).Horizontal s ↔ mixed s.point =
      fun k => -PerfectPairing.gram (fun i j => read x (Γ k i j)) (coords x a) (coords x b) := by
  unfold Connector.Horizontal
  rw [← (coords x).injective.eq_iff, funext_iff, funext_iff (f:=mixed s.point)]
  apply forall_congr'
  intro i
  change result Γ s.point i = 0 ↔ _
  unfold result
  rw [foot s, left_side s, right_side s]
  exact eq_neg_iff_add_eq_zero.symm

theorem square_ext {s t : Square a b} (h : mixed s.point = mixed t.point) : s = t := by
  apply Square.ext
  rw [← decompose s.point,← decompose t.point,foot s,foot t,left_side s,left_side t,
      right_side s,right_side t,h]

theorem complete : (connect Γ).Complete := by
  intro A x a b
  let v := fun k => -PerfectPairing.gram (fun i j => read x (Γ k i j)) (coords x a) (coords x b)
  refine ⟨square a b v, (horizontal_iff _ _).mpr rfl, fun s hs => ?_⟩
  exact square_ext ((horizontal_iff _ _).mp hs)

end Grid

namespace Spacetime
open scoped ContDiff Manifold
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M))

abbrev chartK (p : M) := Grid.connect (U:=GR.Smooth.Manifold.patch I p) ((fromPaths g).gamma p)

theorem chartK_intertwines (p : M) :
    (T.map (into I p)).comp (chartK g p).map =
      (connection g).map.comp (T.map (T.map (into I p))) :=
  Morph.ext fun _ z => (local_connection g p z).symm

theorem horizontal_exists : (connection g).Complete := by
  intro A y a b
  obtain ⟨p,x,rfl⟩ := representatives y
  obtain ⟨v,rfl⟩ := (push_bijective x).surjective a
  obtain ⟨w,rfl⟩ := (push_bijective x).surjective b
  have e := (chartK g p).horizontal_through (connection g) (into I p) (fun t => push_bijective t)
    (chartK_intertwines g p) (a:=v) (b:=w)
  obtain ⟨s,hs,uniq⟩ := Grid.complete (U:=GR.Smooth.Manifold.patch I p)
    ((fromPaths g).gamma p) v w
  refine ⟨s.through (into I p),(e s).mpr hs,?_⟩
  intro t ht
  obtain ⟨u,rfl,_⟩ := Square.lift (fun z => push_bijective z) t
  rw [uniq u ((e u).mp ht)]

end Spacetime
end GR.Synthetic
