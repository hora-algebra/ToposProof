import GR.InfinitesimalFan

/-!
# Linear combinations of tangent vectors from infinitesimal gluing

The construction only uses a universal extension and a weighted diagonal.
Every morphism between spaces with this gluing property preserves it.
In the coordinates of a smooth open it is the familiar linear combination.
-/
noncomputable section
namespace GR.Synthetic.Fan
open GR.Smooth TrivSqZeroExt
open scoped DualNumber

universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {K I : Type}

def TangentAt (X : Space.{u}) {A : Stage} (x : X.obj A) :=
  {v : X.obj A.tangent // X.map (reduceBase A) v = x}

variable {x : X.obj A}

def push (f : Morph X Y) (v : TangentAt X x) : TangentAt Y (f.app x) :=
  ⟨f.app v.val, by rw [f.natural, v.property]⟩

def data (v : K → TangentAt X x) : (j : Option K) → X.obj ((diagram A K).obj j)
  | none => x
  | some k => (v k).val

def Glues (v : K → TangentAt X x) (z : X.obj (stage A K)) : Prop :=
  X.map (base A K) z = x ∧ ∀ k, X.map (ray A k) z = (v k).val

theorem extension (h : Preserves X (diagram A K)) (v : K → TangentAt X x) :
    ∃! z, Glues v z := by
  obtain ⟨z,hz,uniq⟩ := h (data v) fun k => (v k).property
  refine ⟨z, ⟨hz none, fun k => hz (some k)⟩, ?_⟩
  intro y hy
  refine uniq y ?_
  rintro (_ | k)
  · exact hy.1
  · exact hy.2 k

def glue (h : Preserves X (diagram A K)) (v : K → TangentAt X x) : X.obj (stage A K) :=
  (extension h v).exists.choose

theorem glue_ok (h : Preserves X (diagram A K)) (v : K → TangentAt X x) :
    Glues v (glue h v) := (extension h v).exists.choose_spec

theorem natural_glue (h : Preserves X (diagram A K)) (k : Preserves Y (diagram A K))
    (f : Morph X Y) (v : K → TangentAt X x) :
    f.app (glue h v) = glue k (fun i => push f (v i)) := by
  apply (extension k (fun i => push f (v i))).unique _ (glue_ok _ _)
  constructor
  · rw [f.natural, (glue_ok h v).1]
  · intro i
    rw [f.natural, (glue_ok h v).2]
    rfl

variable [Fintype K]

def combine (h : Preserves X (diagram A K)) (c : K → A.ring)
    (v : K → TangentAt X x) : TangentAt X x :=
  ⟨X.map (diagonal c) (glue h v), by
    rw [← X.composition]
    exact (glue_ok h v).1⟩

theorem linear (h : Preserves X (diagram A K)) (k : Preserves Y (diagram A K))
    (f : Morph X Y) (c : K → A.ring) (v : K → TangentAt X x) :
    push f (combine h c v) = combine k c (fun i => push f (v i)) := by
  apply Subtype.ext
  change f.app (X.map (diagonal c) (glue h v)) =
    Y.map (diagonal c) (glue k (fun i => push f (v i)))
  rw [← f.natural, natural_glue h k]

variable [Fintype I] {U : Domain I}

def toTangent (x : Pt U A) (v : I → A.ring) : TangentAt (openSpace U) x :=
  ⟨liftPoint x v, rfl⟩

def coords (x : Pt U A) : TangentAt (openSpace U) x ≃ (I → A.ring) where
  toFun v i := (v.val.val i).snd
  invFun := toTangent x
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact TrivSqZeroExt.ext (congrArg (fun y : Pt U A => y.val i) v.property.symm) rfl
  right_inv _ := rfl

theorem combine_coords (x : Pt U A) (c : K → A.ring)
    (v : K → TangentAt (openSpace U) x) (i : I) :
    coords x (combine (chart_limits U _) c v) i = ∑ k, c k * coords x (v k) i := by
  let z := glue (chart_limits U _) v
  change (∑ k, c k * ((ray A k).hom (z.val i)).snd) = _
  refine Finset.sum_congr rfl fun k _ => congrArg (c k * ·) ?_
  exact congrArg (fun y : Pt U A.tangent => (y.val i).snd) ((glue_ok (chart_limits U _) v).2 k)

end GR.Synthetic.Fan
