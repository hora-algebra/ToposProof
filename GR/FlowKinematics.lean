import GR.EdgeMetric
import GR.FieldCalculus
import GR.PerfectPairing
import GR.Skew

/-!
# Kinematics of a timelike congruence

Lowering commutes with covariant differentiation. Constant squared
speed gives orthogonality to the acceleration. All identities are
over the function ring, before passing to a real point.
-/
namespace GR.Flow
open LocalFields PerfectPairing
variable {I R : Type*} [Fintype I] [CommRing R] {d : I → R → R}
  {Γ : I → I → I → R} {g : I → I → R} {half : R}

def expansion (d : I → R → R) (Γ : I → I → I → R) (u : I → R) :=
  ∑ i, Connection.nabla d Γ i u i

def covector (d : I → R → R) (Γ : I → I → I → R) (w : I → R) (i j : I) :=
  d i (w j) - ∑ a, Γ a i j * w a

theorem nabla_lower (hd : Partial d) (co : Compatible d g Γ) (u : I → R) (i j : I) :
    covector d Γ (lower g u) i j = lower g (Connection.nabla d Γ i u) j := by
  change d i (Lowering.lower g j u) - Lowering.pair g (Lowering.col Γ i j) u = _
  rw [Lowering.diff_lower hd co,add_sub_cancel_right]
  simp only [Lowering.lower,Lowering.act,lower,Connection.nabla,mul_add,Finset.sum_add_distrib]

theorem gram_der (hd : Partial d) (co : Compatible d g Γ) (u v w : I → R) :
    der d u (gram g v w) = gram g (nabla d Γ u v) w + gram g v (nabla d Γ u w) := by
  have h := (curve hd u).pairing_along co v w
  have e (a b : I → R) : (curve hd u).pairing g a b = gram g a b :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      show g i j * a i * b j = _ from by ring
  rw [e,e,e,along,along] at h
  exact h

theorem orthogonal (hd : Partial d) (co : Compatible d g Γ)
    (sym : ∀ i j, g i j = g j i) (two : half + half = 1)
    {u : I → R} (unit : gram g u u = -1) (v : I → R) :
    gram g u (nabla d Γ v u) = 0 := by
  have h := gram_der hd co v u u
  rw [unit,PerfectPairing.symmetric g sym _ u] at h
  have z : der d v (-1) = 0 := by simp [der,hd.neg,hd.one]
  rw [z] at h
  conv => lhs; rw [← one_mul (gram _ _ _),← two,add_mul,← mul_add,← h,mul_zero]

theorem lower_nabla (d : I → R → R) (Γ : I → I → I → R) (g : I → I → R)
    (u v : I → R) (j : I) :
    lower g (nabla d Γ u v) j = ∑ i, u i * lower g (Connection.nabla d Γ i v) j :=
  Lowering.weighted_lower g j u (fun c i => Connection.nabla d Γ i v c)

end GR.Flow
