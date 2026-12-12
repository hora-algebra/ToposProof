import GR.Inverse

/-! Differential changes of frame. The columns of J express the new
coordinate vectors in the original frame, after extending scalars by f.
No inverse on the coefficient rings is required. -/

namespace GR

variable {A : Type*} {B : Type*} {I : Type*} [CommRing A] [CommRing B] [Fintype I]

structure Chart [DecidableEq I] (d : I → A → A) (D : I → B → B)
    (f : A →+* B) (J K : I → I → B) : Prop where
  chain : ∀ i x, D i (f x) = ∑ a, J a i * f (d a x)
  mixed : ∀ a i j, D i (J a j) = D j (J a i)
  jk : ∀ a b, ∑ k, J a k * K k b = if a = b then 1 else 0
  kj : ∀ a b, ∑ k, K a k * J k b = if a = b then 1 else 0

def pull (f : A →+* B) (J : I → I → B) (g : I → I → A) (i j : I) : B :=
  ∑ a, ∑ b, J a i * J b j * f (g a b)

def pullInv (f : A →+* B) (K : I → I → B) (h : I → I → A) (i j : I) : B :=
  ∑ a, ∑ b, K i a * K j b * f (h a b)

def Transforms (D : I → B → B) (f : A →+* B) (J : I → I → B)
    (Γ : I → I → I → A) (Γ' : I → I → I → B) : Prop :=
  ∀ a i j, ∑ l, J a l * Γ' l i j =
    D i (J a j) + ∑ b, ∑ c, J b i * J c j * f (Γ a b c)

end GR
