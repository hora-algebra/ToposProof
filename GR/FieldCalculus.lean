import GR.LoopCurvature
import GR.CurvatureChart

/-!
# Noncommuting fields

Extend the coordinate formulas to arbitrary vector fields. The Lie
bracket correction in the curvature commutator is essential, even
though the derivations defining our chart commute.
-/
namespace GR.LocalFields

variable {I R : Type*} [Fintype I] [CommRing R] (d : I → R → R)
  (Γ : I → I → I → R) (u v w : I → R)

def der (f : R) := ∑ i, u i * d i f

def bracket (a : I) := der d u (v a) - der d v (u a)

def nabla (a : I) := ∑ i, u i * Connection.nabla d Γ i v a

def Riemann (A : I → I → I → I → R) (a : I) :=
  ∑ i, ∑ j, u i * v j * (∑ b, A a b i j * w b)

variable {d} (hd : Partial d)

def curve (hd : Partial d) (u : I → R) : Curve d R where
  pull := RingHom.id _
  dt := {
    toFun := der d u
    map_zero' := by simp [der, hd.zero]
    map_add' := by intros; simp only [der, hd.add, mul_add, Finset.sum_add_distrib] }
  prod x y := by
    change der d u (x*y) = der d u x * y + x * der d u y
    simp only [der, hd.mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, mul_left_comm x]
  v := u
  chain f := Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem along (hd : Partial d) : (curve hd u).along Γ v = nabla d Γ u v := by
  funext a
  change (∑ i, u i * d i (v a)) + ∑ b, (∑ i, Γ a i b * u i) * v b = _
  simp only [nabla, Connection.nabla, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable (d) in
theorem torsion (tf : TorsionFree Γ) :
    nabla d Γ u v - nabla d Γ v u = bracket d u v := by
  funext a
  have h : ∑ i, ∑ j, u i * (Γ a i j * v j) = ∑ i, ∑ j, v i * (Γ a i j * u j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [tf a i j]
    ring
  simp only [Pi.sub_apply, nabla, Connection.nabla, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, h, bracket, der]
  ring

include hd

private theorem second (f : R) :
    der d u (der d v f) = der d (fun i => der d u (v i)) f +
      ∑ i, ∑ j, u i * v j * d i (d j f) := by
  simp only [der, hd.sum, hd.mul, Finset.sum_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, mul_assoc]
  congr 1
  rw [Finset.sum_comm]

theorem commutator (f : R) :
    der d (bracket d u v) f = der d u (der d v f) - der d v (der d u f) := by
  have h : ∑ i, ∑ j, u i * v j * d i (d j f) = ∑ i, ∑ j, v i * u j * d i (d j f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hd.comm i j, mul_comm (u j)]
  rw [second u v hd, second v u hd, h]
  simp only [der, bracket, sub_mul, Finset.sum_sub_distrib]
  ring

theorem jacobi :
    bracket d u (bracket d v w) + bracket d v (bracket d w u) +
      bracket d w (bracket d u v) = 0 := by
  have sub (z : I → R) (x y : R) : der d z (x-y) = der d z x - der d z y := by
    simp only [der, hd.sub, mul_sub, Finset.sum_sub_distrib]
  funext a
  simp only [Pi.add_apply, Pi.zero_apply]
  have br (x y : I → R) : bracket d x y a = der d x (y a) - der d y (x a) := rfl
  simp only [br, commutator _ _ hd, sub]
  ring

private theorem nabla_second (a : I) :
    nabla d Γ u (nabla d Γ v w) a =
      nabla d Γ (fun j => der d u (v j)) w a +
      ∑ i, ∑ j, u i * v j * Connection.nabla d Γ i (Connection.nabla d Γ j w) a := by
  have product (Y : I → I → R) (i : I) :
      Connection.nabla d Γ i (fun a => ∑ j, v j * Y j a) a =
      (∑ j, d i (v j) * Y j a) + ∑ j, v j * Connection.nabla d Γ i (Y j) a := by
    simp only [Connection.nabla, hd.sum, hd.mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_add, add_assoc]
    rw [Finset.sum_comm (f:=fun b j => Γ a i b * (v j * Y j b))]
    simp only [mul_left_comm (Γ a i _) (v _)]
  have inner (i : I) :
      Connection.nabla d Γ i (nabla d Γ v w) a =
      (∑ j, d i (v j) * Connection.nabla d Γ j w a) +
      ∑ j, v j * Connection.nabla d Γ i (Connection.nabla d Γ j w) a :=
    product (fun j => Connection.nabla d Γ j w) i
  simp only [nabla, inner, der, Finset.sum_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, mul_assoc]
  congr 1
  rw [Finset.sum_comm]

theorem curvature_commutator :
    nabla d Γ u (nabla d Γ v w) - nabla d Γ v (nabla d Γ u w) -
      nabla d Γ (bracket d u v) w = Riemann u v w (curvature d Γ) := by
  funext a
  simp only [Pi.sub_apply, nabla_second Γ _ _ w hd, Riemann, ← Connection.commutator hd,
    mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => v i * u j *
    Connection.nabla d Γ i (Connection.nabla d Γ j w) a)]
  simp only [nabla, bracket, sub_mul, Finset.sum_sub_distrib, mul_comm (v _ ) (u _)]
  ring

theorem holonomy_commutator [DecidableEq I] :
    nabla d Γ u (nabla d Γ v w) - nabla d Γ v (nabla d Γ u w) -
      nabla d Γ (bracket d u v) w = Riemann u v w (loopR hd Γ) := by
  rw [loopR_eq, curvature_commutator Γ _ _ _ hd]

end GR.LocalFields
