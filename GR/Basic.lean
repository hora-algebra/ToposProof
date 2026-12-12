import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Ring

/-! Local tensor calculus over a commutative ring of functions.
The derivative index precedes the input index in the connection. -/
namespace GR

variable {A : Type*} {I : Type*} [CommRing A]

structure Partial (d : I → A → A) : Prop where
  add : ∀ i x y, d i (x+y) = d i x + d i y
  mul : ∀ i x y, d i (x*y) = d i x * y + x * d i y
  comm : ∀ i j x, d i (d j x) = d j (d i x)

def TorsionFree (Γ : I → I → I → A) : Prop := ∀ a i j, Γ a i j = Γ a j i

variable [Fintype I]

structure Metric [DecidableEq I] (g h : I → I → A) : Prop where
  symm : ∀ i j, g i j = g j i
  invSymm : ∀ i j, h i j = h j i
  inv : ∀ i j, ∑ k, g i k * h k j = if i = j then 1 else 0

def christoffel (d : I → A → A) (g h : I → I → A) (half : A) (a i j : I) : A :=
  ∑ k, h a k * (half * (d i (g j k) + d j (g i k) - d k (g i j)))

def Compatible (d : I → A → A) (g : I → I → A) (Γ : I → I → I → A) : Prop :=
  ∀ i j k, d i (g j k) = ∑ a, (Γ a i j * g a k + Γ a i k * g j a)

def curvature (d : I → A → A) (Γ : I → I → I → A) (a b i j : I) : A :=
  d i (Γ a j b) - d j (Γ a i b) + ∑ c, (Γ a i c * Γ c j b - Γ a j c * Γ c i b)

def covR (d : I → A → A) (Γ : I → I → I → A) (R : I → I → I → I → A)
    (k a b i j : I) : A :=
  d k (R a b i j) + ∑ c, (Γ a k c * R c b i j - Γ c k b * R a c i j -
    Γ c k i * R a b c j - Γ c k j * R a b i c)

def ricci (R : I → I → I → I → A) (b j : I) : A := ∑ a, R a b a j

def trace (h t : I → I → A) : A := ∑ i, ∑ j, h i j * t i j

def einstein (g h r : I → I → A) (half Λ : A) (i j : I) : A :=
  r i j + (Λ - half * trace h r) * g i j

def Field (g h r t : I → I → A) (half Λ κ : A) : Prop :=
  ∀ i j, einstein g h r half Λ i j = κ * t i j

end GR
