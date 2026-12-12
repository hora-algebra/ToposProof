import GR.AtlasEquiv

/-!
# Contravariant fields in two presentations of one atlas

An overlap vector is expressed in the overlap frame, using the inverse
Jacobian. Both metric contraction and directional differentiation yield
matching scalar fields.
-/
namespace GR
universe u v w x y
variable {I : Type u} [Fintype I] [DecidableEq I]
  {U : Type w} {W : Type x} {X : Atlas.{u,v,w,x} I U W}

def Restriction.vec {L : Patch.{u,v} I} {N : Patch.{u,y} I} (r : Restriction L N)
    (z : I → L.ring) (i : I) : N.ring := ∑ a, r.K i a * r.f (z a)

section
variable {L : Patch.{u,v} I} {N : Patch.{u,y} I} (r : Restriction L N)
    (z : I → L.ring)

theorem Restriction.vec_push (a : I) :
    ∑ i, r.J a i * r.vec z i = r.f (z a) := by
  simp only [vec, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, r.chart.jk]
  simp

theorem Restriction.direction (f : L.ring) :
    (∑ i, r.vec z i * N.d i (r.f f)) = r.f (∑ i, z i * L.d i f) := by
  simp only [r.chart.chain, Finset.mul_sum, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← r.vec_push z a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Restriction.pair (t : I → I → L.ring) (v : I → L.ring) :
    (∑ i, ∑ j, r.vec z i * r.vec v j * pull r.f r.J t i j) =
    r.f (∑ a, ∑ b, z a * v b * t a b) := by
  simp only [pull, Finset.mul_sum, map_sum, map_mul]
  let C (i j a b : I) := r.vec z i * r.vec v j * (r.J a i * r.J b j * r.f (t a b))
  have exchange (B : I → I → I → N.ring) :
      ∑ i, ∑ j, ∑ a, B i j a = ∑ a, ∑ i, ∑ j, B i j a := by
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change ∑ i, ∑ j, ∑ a, ∑ b, C i j a b = _
  rw [exchange]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [exchange]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← r.vec_push z a, ← r.vec_push v b]
  simp only [Finset.sum_mul, Finset.mul_sum, C]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
end

namespace Atlas

abbrev Vector (X : Atlas I U W) := {z : (p : U) → I → (X.patch p).ring //
  ∀ e, (X.left e).vec (z (X.src e)) = (X.right e).vec (z (X.dst e))}

def pair (g : X.Tensor) (z v : X.Vector) : X.Scalar :=
  ⟨fun p => ∑ i, ∑ j, z.val p i * v.val p j * g.val p i j, by
   intro e
   rw [← Restriction.pair, ← Restriction.pair, z.property, v.property, g.property]⟩

def along (z : X.Vector) (f : X.Scalar) : X.Scalar :=
  ⟨fun p => ∑ i, z.val p i * (X.patch p).d i (f.val p), by
   intro e
   rw [← Restriction.direction, ← Restriction.direction, z.property, f.property]⟩

namespace Presentation

variable (P : X.Presentation)

private theorem change_vec {L N : Patch.{u,v} I} {B C : Patch.{u,y} I}
    (r : Restriction L N) (s : DifferentialEquiv L B) (t : DifferentialEquiv N C)
    (z : I → L.ring) :
    (s.change t r).vec (fun i => s.ring (z i)) = fun i => t.ring (r.vec z i) := by
  funext i
  simp only [Restriction.vec, DifferentialEquiv.change_apply, map_sum, map_mul]
  rfl

def vector : X.Vector ≃ P.atlas.Vector where
  toFun z := ⟨fun p i => (P.onPatch p).ring (z.val p i), by
    intro e
    change ((P.onPatch _).change (P.onOverlap e) (X.left e)).vec _ =
      ((P.onPatch _).change (P.onOverlap e) (X.right e)).vec _
    rw [change_vec, change_vec, z.property]⟩
  invFun z := ⟨fun p i => (P.onPatch p).ring.symm (z.val p i), by
    intro e
    funext i
    apply (P.onOverlap e).ring.injective
    have eq := congrFun (z.property e) i
    change ((P.onPatch _).change (P.onOverlap e) (X.left e)).vec _ i =
      ((P.onPatch _).change (P.onOverlap e) (X.right e)).vec _ i at eq
    simp only [Restriction.vec, DifferentialEquiv.change, DifferentialEquiv.tensor,
      RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      map_sum, map_mul] at eq ⊢
    exact eq⟩
  left_inv z := Subtype.ext <| funext fun p => funext fun i =>
    (P.onPatch p).ring.symm_apply_apply (z.val p i)
  right_inv z := Subtype.ext <| funext fun p => funext fun i =>
    (P.onPatch p).ring.apply_symm_apply (z.val p i)

theorem preserve_pair (g : X.Tensor) (z v : X.Vector) :
    pair (P.tensor g) (P.vector z) (P.vector v) = P.scalar (pair g z v) := by
  apply Subtype.ext
  funext p
  change ∑ i, ∑ j, (P.onPatch p).ring (z.val p i) * (P.onPatch p).ring (v.val p j) *
    (P.onPatch p).ring (g.val p i j) = (P.onPatch p).ring (∑ i, ∑ j, z.val p i * v.val p j * g.val p i j)
  simp only [map_sum, map_mul]

theorem preserve_along (z : X.Vector) (f : X.Scalar) :
    along (P.vector z) (P.scalar f) = P.scalar (along z f) := by
  apply Subtype.ext
  funext p
  change ∑ i, (P.onPatch p).ring (z.val p i) * (P.patch p).d i
    ((P.onPatch p).ring (f.val p)) = (P.onPatch p).ring (∑ i, z.val p i * (X.patch p).d i (f.val p))
  simp only [map_sum, map_mul, (P.onPatch p).comm]

end Presentation
end Atlas
end GR
