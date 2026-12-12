import GR.MetricEquiv
import GR.TimeOrientation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Testing Lorentz signature with four infinitesimal paths

At every real reduction test four paths based at the same generalized
point, and pair all real linear combinations. No coordinates enter this
test. In a four-dimensional frame the resulting real matrix of columns is
automatically invertible by nondegeneracy of the Minkowski form.
-/
noncomputable section
namespace GR.Synthetic
open Fan
universe u
variable {A : Stage} {X : Space.{u}} {x : X.obj A}

theorem real_const (a : A.ring →+* ℝ) (ha : a ∈ A.faces) (r : ℝ) :
    a (A.scalar r) = r := by
  let U : Smooth.Domain Unit := ⟨Set.univ,isOpen_univ⟩
  have hx : A.In U (fun _ => 0) := fun _ _ => Set.mem_univ _
  rw [← A.real hx r, A.reduce hx a ha]
  rfl

def HasLorentzFrame (g : Bilinear X) (x : X.obj A) (a : A.ring →+* ℝ) : Prop :=
  ∃ (h : Preserves X (Fan.diagram A Four)) (v : Four → TangentAt X x),
    ∀ (s t : Four → ℝ), a (Bilinear.value g (combine h (A.scalar ∘ s) v)
      (combine h (A.scalar ∘ t) v)) = minkowski s t

def LorentzSignature (g : Bilinear X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (a : A.ring →+* ℝ), a ∈ A.faces → HasLorentzFrame g x a

def Observer (g : Bilinear X) (v : VectorField X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (a : A.ring →+* ℝ), a ∈ A.faces →
    a (Bilinear.value g (v.value x) (v.value x)) < 0

theorem minkowski_injective {v w : Four → ℝ}
    (h : ∀ t, minkowski v t = minkowski w t) : v = w := by
  have a := h (axis 0)
  have b := h (axis 1)
  have c := h (axis 2)
  have d := h (axis 3)
  norm_num [axis,minkowski] at a b c d
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

def columns (m : Four → Four → ℝ) : (Four → ℝ) →ₗ[ℝ] (Four → ℝ) where
  toFun v i := ∑ j, v j * m j i
  map_add' v w := by
    funext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp [Finset.mul_sum, mul_assoc]

theorem columns_apply (m : Four → Four → ℝ) (v : Four → ℝ) (i : Four) :
    columns m v i = ∑ j, v j * m j i := rfl

theorem columns_recover (E : (Four → ℝ) ≃ₗ[ℝ] (Four → ℝ)) :
    columns (fun j => E (axis j)) = E.toLinearMap := by
  apply LinearMap.ext
  intro v
  have e : (∑ j, v j • (axis j : Four → ℝ)) = v := by
    funext i
    simp [Finset.sum_apply, axis]
  change _ = E v
  conv => rhs; rw [← e, map_sum]
  funext i
  simp [columns_apply, Finset.sum_apply]

theorem signature_criterion (F : Frame (X:=X) x Four) (g : Bilinear X)
    (b : Four → Four → A.ring)
    (rep : ∀ v w, Bilinear.value g v w = PerfectPairing.gram b (F.basis v) (F.basis w))
    (a : A.ring →+* ℝ) (ha : a ∈ A.faces)
    (h : Preserves X (Fan.diagram A Four)) :
    HasLorentzFrame g x a ↔ Signature (fun ij => a (b ij.1 ij.2)) := by
  let C (v : Four → TangentAt X x) := columns (fun j i => a (F.basis (v j) i))
  have e (v : Four → TangentAt X x) (s t : Four → ℝ) :
      a (Bilinear.value g (combine h (A.scalar ∘ s) v) (combine h (A.scalar ∘ t) v)) =
      ∑ i, ∑ j, C v s i * C v t j * a (b i j) := by
    simp only [rep, PerfectPairing.gram, F.linear, map_sum, map_mul, Function.comp_apply,
      real_const _ ha, C, columns_apply]
  constructor
  · rintro ⟨_,v,hv⟩
    have law (s t : Four → ℝ) : ∑ i, ∑ j, C v s i * C v t j * a (b i j) =
        minkowski s t := (e v s t).symm.trans (hv s t)
    have inj : Function.Injective (C v) := by
      intro s t he
      exact minkowski_injective fun r => by rw [← law, ← law, he]
    exact ⟨LinearEquiv.ofBijective (C v)
      ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩, law⟩
  · rintro ⟨E,hE⟩
    let v (j : Four) := F.basis.symm (fun i => A.scalar (E (axis j) i))
    have eq : C v = E.toLinearMap := by
      simp only [C, v, Equiv.apply_symm_apply, real_const _ ha]
      exact columns_recover E
    refine ⟨h,v,fun s t => ?_⟩
    rw [e,eq]
    exact hE s t

end GR.Synthetic
