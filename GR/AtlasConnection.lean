import GR.AtlasVector
import GR.FieldCalculus
import GR.EdgeChart

/-!
# Intrinsic differential operators on a matching family

Sections are compared in the overlap frame. The curvature operator below
is built out of the connection and the Lie bracket of arbitrary sections.
The final identity evaluates it via infinitesimal squares in any patch.
-/
namespace GR
open LocalFields
universe u v w x y
variable {I : Type u} [Fintype I] [DecidableEq I]
  {L : Patch.{u,v} I} {N : Patch.{u,y} I}
  {U : Type w} {W : Type x} {X : Atlas.{u,v,w,x} I U W}

namespace Restriction
variable (r : Restriction L N) (u v : I → L.ring)

theorem vec_nabla (Γ : I → I → I → L.ring) :
    r.vec (nabla L.d Γ u v) =
    nabla N.d (pullConnection N.d r.f r.J r.K Γ) (r.vec u) (r.vec v) := by
  let p := curve N.partials (r.vec u)
  have frame (z : I → L.ring) : p.frame r.J (r.vec z) = (fun i => r.f (z i)) :=
    funext (r.vec_push z)
  rw [← LocalFields.along _ _ _ N.partials, ← LocalFields.along _ _ _ L.partials]
  have h : p.frame r.J (p.along (pullConnection N.d r.f r.J r.K Γ) (r.vec v)) =
      (fun i => r.f ((curve L.partials u).along Γ v i)) := by
    rw [p.along_frame r.chart (pullConnection_transforms r.chart Γ), frame]
    funext i
    rw [Curve.along_components, Curve.along_components]
    have vel : (p.through r.chart).v = (fun i => r.f (u i)) := frame u
    have D (x : L.ring) : (p.through r.chart).dt (r.f x) =
        r.f ((curve L.partials u).dt x) := r.direction u x
    simp only [vel, D, map_add, map_sum, map_mul]
    rfl
  exact (congrArg (p.frame r.K) h.symm).trans (p.frame_inverse r.chart _)

theorem vec_sub : r.vec (u - v) = r.vec u - r.vec v := by
  funext i
  simp only [vec, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem vec_bracket :
    r.vec (bracket L.d u v) = bracket N.d (r.vec u) (r.vec v) := by
  have h : TorsionFree (0 : I → I → I → L.ring) := fun _ _ _ => rfl
  rw [← torsion _ _ _ _ h, vec_sub, vec_nabla, vec_nabla,
    torsion _ _ _ _ (pullConnection_torsionFree r.chart h)]

end Restriction

namespace Atlas

def difference (u v : X.Vector) : X.Vector :=
  ⟨fun p => u.val p - v.val p, by
    intro e
    rw [Restriction.vec_sub, Restriction.vec_sub, u.property, v.property]⟩

def lie (u v : X.Vector) : X.Vector :=
  ⟨fun p => bracket (X.patch p).d (u.val p) (v.val p), by
    intro e
    rw [Restriction.vec_bracket, Restriction.vec_bracket, u.property, v.property]⟩

theorem lie_operates (u v : X.Vector) (f : X.Scalar) (p : U) :
    (along (lie u v) f).val p =
    (along u (along v f)).val p - (along v (along u f)).val p :=
  commutator _ _ (X.patch p).partials _

theorem lie_jacobi (u v w : X.Vector) (p : U) :
    (lie u (lie v w)).val p + (lie v (lie w u)).val p + (lie w (lie u v)).val p = 0 :=
  jacobi _ _ _ (X.patch p).partials

namespace Geometry
variable (m : X.Geometry) (u v w : X.Vector)

def covariant : X.Vector :=
  ⟨fun p => nabla (X.patch p).d (m.gamma p) (u.val p) (v.val p), by
    intro e
    rw [Restriction.vec_nabla, Restriction.vec_nabla, u.property, v.property,
      m.connection_match]⟩

theorem torsionFree : difference (m.covariant u v) (m.covariant v u) = lie u v :=
  Subtype.ext <| funext fun p => torsion _ _ _ _
    (christoffel_torsionFree (m.metric p) _ _)

theorem compatible (p : U) :
    (Atlas.along u (pair m.g v w)).val p =
    (pair m.g (m.covariant u v) w).val p + (pair m.g v (m.covariant u w)).val p := by
  let c := curve (X.patch p).partials (u.val p)
  have h := c.pairing_along (christoffel_compatible (m.metric p) (X.patch p).d (m.two p))
    (v.val p) (w.val p)
  have e (a b : I → (X.patch p).ring) :
      c.pairing (m.g.val p) a b = ∑ i, ∑ j, a i * b j * m.g.val p i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change m.g.val p i j * a i * b j = _
    ring
  rw [e, e, e] at h
  unfold c at h
  rw [LocalFields.along, LocalFields.along] at h
  exact h

def curvatureOp : X.Vector :=
  difference (difference (m.covariant u (m.covariant v w)) (m.covariant v (m.covariant u w)))
    (m.covariant (lie u v) w)

theorem curvatureOp_loop (p : U) :
    (m.curvatureOp u v w).val p =
      Riemann (u.val p) (v.val p) (w.val p) (m.holonomyTensor p) :=
  holonomy_commutator _ _ _ _ (X.patch p).partials

end Geometry

namespace Presentation
variable (P : X.Presentation) (m : X.Geometry) (u v w : X.Vector)

theorem preserve_covariant :
    (P.geometry m).covariant (P.vector u) (P.vector v) = P.vector (m.covariant u v) := by
  apply Subtype.ext
  funext p a
  let e := P.onPatch p
  change nabla (P.patch p).d ((P.geometry m).gamma p)
    (fun i => e.ring (u.val p i)) (fun i => e.ring (v.val p i)) a =
    e.ring (nabla (X.patch p).d (m.gamma p) (u.val p) (v.val p) a)
  simp only [nabla, Connection.nabla, P.connection, e.comm, map_sum, map_mul, map_add]
  rfl

theorem preserve_lie :
    lie (P.vector u) (P.vector v) = P.vector (lie u v) := by
  apply Subtype.ext
  funext p a
  let e := P.onPatch p
  change bracket (P.patch p).d (fun i => e.ring (u.val p i))
    (fun i => e.ring (v.val p i)) a =
    e.ring (bracket (X.patch p).d (u.val p) (v.val p) a)
  simp only [bracket, der, e.comm, map_sub, map_sum, map_mul]

theorem preserve_difference :
    difference (P.vector u) (P.vector v) = P.vector (difference u v) :=
  Subtype.ext <| funext fun p => funext fun _ => (map_sub (P.onPatch p).ring _ _).symm

theorem preserve_curvatureOp :
    (P.geometry m).curvatureOp (P.vector u) (P.vector v) (P.vector w) =
    P.vector (m.curvatureOp u v w) := by
  simp only [Geometry.curvatureOp, preserve_lie, preserve_covariant, preserve_difference]

end Presentation
end Atlas
end GR
