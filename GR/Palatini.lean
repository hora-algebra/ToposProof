import GR.Tensor

/-! A variation is an additional commuting derivation, for instance the
derivative in a parameter. No compatibility is assumed for the varied
connection in the Palatini identity. -/

namespace GR

variable {A I : Type*} [CommRing A]

structure Variation (d : I → A → A) (D : A → A) : Prop where
  add : ∀ x y, D (x+y) = D x + D y
  mul : ∀ x y, D (x*y) = D x * y + x * D y
  comm : ∀ i x, D (d i x) = d i (D x)

namespace Variation

variable {d : I → A → A} {D : A → A}

def additive (v : Variation d D) : A →+ A where
  toFun := D
  map_add' := v.add
  map_zero' := by
    have h := v.add 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem sub (v : Variation d D) (x y : A) : D (x-y) = D x - D y :=
  map_sub v.additive x y

theorem sum (v : Variation d D) {J : Type*} [Fintype J] (f : J → A) :
    D (∑ j, f j) = ∑ j, D (f j) := map_sum v.additive f Finset.univ

variable [Fintype I] {Γ : I → I → I → A}

/-- Covariant derivative of a (1,2) tensor. -/
def nabla (d : I → A → A) (Γ C : I → I → I → A) (k a i j : I) : A :=
  d k (C a i j) + ∑ c, (Γ a k c * C c i j - Γ c k i * C a c j - Γ c k j * C a i c)

theorem palatini (v : Variation d D) (ht : TorsionFree Γ) (a b i j : I) :
    D (curvature d Γ a b i j) =
      nabla d Γ (fun a i j => D (Γ a i j)) i a j b -
      nabla d Γ (fun a i j => D (Γ a i j)) j a i b := by
  simp only [curvature, v.add, v.sub, v.sum, v.mul, v.comm, nabla]
  rw [show ∀ (x y p q : A), x + p - (y + q) = x - y + (p - q) by intros; ring,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [ht c i j]
  ring

/-- Endomorphism trace of the connection variation. -/
def contraction (C : I → I → I → A) (b : I) : A := ∑ a, C a a b

theorem nabla_contraction (hd : Partial d) (Γ C : I → I → I → A) (j b : I) :
    ∑ a, nabla d Γ C j a a b =
      d j (contraction C b) - ∑ c, Γ c j b * contraction C c := by
  simp only [nabla, contraction, hd.sum, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a c => Γ a j c * C c a b),
      Finset.sum_comm (f := fun a c => Γ c j b * C a a c)]
  ring

variable [DecidableEq I]

/-- Trace adjustment of a connection variation, keeping the input slot first. -/
def adjust (C : I → I → I → A) (a b j : I) : A :=
  C a j b - if j = a then contraction C b else 0

theorem nabla_adjust (hd : Partial d) (Γ C : I → I → I → A) (b j : I) :
    (∑ a, (cov2 d Γ (adjust C a) a b j + ∑ c, Γ a a c * adjust C c b j)) =
      (∑ a, nabla d Γ C a a j b) - ∑ a, nabla d Γ C j a a b := by
  have dit (a : I) : d a (if j = a then contraction C b else 0) =
      if j = a then d a (contraction C b) else 0 := by
    split
    · rfl
    · exact hd.zero a
  rw [nabla_contraction hd]
  simp only [cov2, adjust, hd.sub, dit, mul_sub, mul_ite, mul_zero,
    nabla, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun a c => if j = a then Γ c a b * contraction C c else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem ricci_variation (v : Variation d D) (hd : Partial d) (ht : TorsionFree Γ)
    (b j : I) :
    D (ricci (curvature d Γ) b j) =
      ∑ a, (cov2 d Γ (adjust (fun a i j => D (Γ a i j)) a) a b j +
        ∑ c, Γ a a c * adjust (fun a i j => D (Γ a i j)) c b j) := by
  rw [nabla_adjust hd]
  simp only [ricci, v.sum, palatini v ht, Finset.sum_sub_distrib]

end Variation
end GR
