import GR.TimeOrientation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Einstein solutions and their smooth families in ordinary coordinates. The
spacetime is ℝ⁴ and the parameter runs through an open subset P of a finite
coordinate space. Derivatives are partial derivatives in the four spacetime
variables. At each parameter the inverse metric is the matrix inverse. -/
namespace ToposProof.Gravity.Families
open GR.Smooth
open scoped ContDiff
noncomputable section

abbrev Label := Fin 4
abbrev Spacetime := Label → ℝ

/-- The partial derivative in the i-th spacetime coordinate. -/
def partialD (i : Label) (f : Spacetime → ℝ) : Spacetime → ℝ :=
  fun v => fderiv ℝ f v (Pi.single i 1)

def inverse (g : Label → Label → Spacetime → ℝ) (i j : Label) : Spacetime → ℝ :=
  fun v => (Matrix.of fun a b => g a b v)⁻¹ i j

/-- `christoffel g a i j` is ½ Σₖ gᵃᵏ (∂ᵢ gⱼₖ + ∂ⱼ gᵢₖ - ∂ₖ gᵢⱼ). -/
def christoffel (g : Label → Label → Spacetime → ℝ) : Label → Label → Label → Spacetime → ℝ :=
  GR.christoffel partialD g (inverse g) (fun _ => 1/2)

def ricci (g : Label → Label → Spacetime → ℝ) : Label → Label → Spacetime → ℝ :=
  GR.ricci (GR.curvature partialD (christoffel g))

def scalar (g : Label → Label → Spacetime → ℝ) : Spacetime → ℝ :=
  GR.trace (inverse g) (ricci g)

/-- A Lorentz metric with a timelike vector field and Ric + (Λ - Scal/2) g = κ S. -/
structure Solves (Λ κ : Spacetime → ℝ) (S g : Label → Label → Spacetime → ℝ)
    (u : Label → Spacetime → ℝ) : Prop where
  symm : ∀ i j v, g i j v = g j i v
  lorentz : ∀ v, GR.Synthetic.Signature fun ij => g ij.1 ij.2 v
  timelike : ∀ v, ∑ i, ∑ j, u i v * u j v * g i j v < 0
  einstein : ∀ i j v, ricci g i j v + (Λ v - 1/2 * scalar g v) * g i j v = κ v * S i j v

section families
variable {J : Type} [Fintype J]

/-- A function on P × ℝ⁴ that is jointly smooth. -/
def JointlySmooth (P : Domain J) (f : Point P → Spacetime → ℝ) : Prop :=
  ∃ F : (J → ℝ) × Spacetime → ℝ, ContDiffOn ℝ ∞ F (P.carrier ×ˢ Set.univ) ∧
    ∀ p v, F (p.val, v) = f p v

/-- The prescribed cosmological term, coupling and source, depending on parameters. -/
structure Prescribed (P : Domain J) where
  Λ : Point P → Spacetime → ℝ
  κ : Point P → Spacetime → ℝ
  S : Label → Label → Point P → Spacetime → ℝ
  smoothΛ : JointlySmooth P Λ
  smoothκ : JointlySmooth P κ
  smoothS : ∀ i j, JointlySmooth P (S i j)

/-- A jointly smooth family of Einstein solutions. The equation for the member
at p involves no derivative in the direction of the parameters. -/
def Family {P : Domain J} (D : Prescribed P) :=
  {z : (Label → Label → Point P → Spacetime → ℝ) × (Label → Point P → Spacetime → ℝ) //
    (∀ i j, JointlySmooth P (z.1 i j)) ∧ (∀ i, JointlySmooth P (z.2 i)) ∧
    ∀ p, Solves (D.Λ p) (D.κ p) (fun i j => D.S i j p) (fun i j => z.1 i j p)
      (fun i => z.2 i p)}
end families

/-- A smooth change of spacetime coordinates with a smooth inverse. -/
structure Change where
  map : Label → Spacetime → ℝ
  inv : Label → Spacetime → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (map i)
  smooth_inv : ∀ i, ContDiff ℝ ∞ (inv i)
  left : ∀ v i, inv i (fun a => map a v) = v i
  right : ∀ v i, map i (fun a => inv a v) = v i

namespace Change
variable (φ : Change)

def fn (v : Spacetime) : Spacetime := fun a => φ.map a v

/-- Pull back a function, a covariant two-tensor and a vector field. -/
def onScalar (f : Spacetime → ℝ) : Spacetime → ℝ := fun v => f (φ.fn v)

def onTensor (g : Label → Label → Spacetime → ℝ) (i j : Label) : Spacetime → ℝ :=
  fun v => ∑ a, ∑ b, partialD i (φ.map a) v * partialD j (φ.map b) v * g a b (φ.fn v)

def onVector (u : Label → Spacetime → ℝ) (i : Label) : Spacetime → ℝ :=
  fun v => ∑ a, partialD a (φ.inv i) (φ.fn v) * u a (φ.fn v)

def symm : Change where
  map := φ.inv
  inv := φ.map
  smooth := φ.smooth_inv
  smooth_inv := φ.smooth
  left := φ.right
  right := φ.left
end Change

end
end ToposProof.Gravity.Families
