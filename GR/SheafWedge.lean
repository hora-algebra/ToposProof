import GR.ExteriorProduct
import GR.SheafExterior

/-!
# Exterior products on plots

The multiplication is defined directly on tuples of internal paths.
It is the normalized signed sum of the two evaluations on the blocks
of a permuted tuple. The formula is preserved under every plot,
without any assumption on the rank of its derivative.
-/
noncomputable section
namespace GR.Synthetic.Formal.Forms
open GR.Smooth Equiv
variable {X Y : Space.{0}} {m n : ℕ} {K L : Type} {A B : Stage}

def select (z : (based (complete X) K).obj A) (r : L → K) :
    (based (complete X) L).obj A :=
  ⟨z.base,z.leg ∘ r,fun k => z.origin (r k)⟩

def real (A : Stage) : ℝ →+* R.obj A := (constants A).comp A.scalar

theorem real_natural (φ : Arrow A B) (x : ℝ) : subst φ (real A x) = real B x := by
  apply Sample.ext
  intro W ψ
  exact ((ψ.comp φ).real x).trans (ψ.real x).symm

def product (a : OnPaths X (Fin m)) (b : OnPaths X (Fin n)) : OnPaths X (Fin (m+n)) where
  app {A} z := ∑ σ : Perm (Fin (m+n)),
    real A (Form.normalization m n * Form.parity σ) *
      (a.app (select z (σ ∘ Fin.castAdd n)) * b.app (select z (σ ∘ Fin.natAdd m)))
  natural {A B} φ z := by
    change subst φ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul (subst φ),map_mul (subst φ),real_natural]
    exact congrArg (real B (Form.normalization m n * Form.parity σ) * ·) (congrArg₂ (· * ·) (a.natural φ _) (b.natural φ _))

theorem product_paths (a : Form X m) (b : Form X n) :
    product (onPaths a) (onPaths b) = onPaths (Form.wedge a b) := by
  apply coefficient_ext
  intro W z
  rw [show coefficient (onPaths (Form.wedge a b)) W z = _ from
    tensorOf_read (Form.wedge a b).val W z,Form.wedge_apply]
  unfold coefficient product
  dsimp only
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul (read W (Arrow.id _)),map_mul (read W (Arrow.id _))]
  exact congrArg (W.alg.scalar (Form.normalization m n * Form.parity σ) * ·) (congrArg₂ (· * ·)
    (tensorOf_read a.val W (z.select (σ ∘ Fin.castAdd n)))
    (tensorOf_read b.val W (z.select (σ ∘ Fin.natAdd m))))

theorem pre_product (f : Morph (complete X) (complete Y)) (a : OnPaths Y (Fin m))
    (b : OnPaths Y (Fin n)) : pre f (product a b) = product (pre f a) (pre f b) := rfl

def wedge (a : DifferentialForm X m) (b : DifferentialForm X n) :
    DifferentialForm X (m+n) := by
  refine ⟨product a.val b.val,?_⟩
  intro I _ U p
  refine ⟨Form.wedge (param p a) (param p b),?_⟩
  rw [pre_product,param_spec,param_spec,product_paths]

theorem param_wedge {I : Type} [Fintype I] {U : Domain I} (p : Plot U X)
    (a : DifferentialForm X m) (b : DifferentialForm X n) :
    param p (wedge a b) = Form.wedge (param p a) (param p b) := by
  classical
  apply paths_injective
  rw [← param_spec]
  change pre p (product a.val b.val) = _
  rw [pre_product,param_spec,param_spec,product_paths]

theorem pull_wedge (f : Morph (complete X) (complete Y)) (a : DifferentialForm Y m)
    (b : DifferentialForm Y n) : pull f (wedge a b) = wedge (pull f a) (pull f b) :=
  Subtype.ext (pre_product f _ _)

theorem wedge_internal (h : Fans X) (a : Form X m) (b : Form X n) :
    wedge (internal h a) (internal h b) = internal h (Form.wedge a b) :=
  Subtype.ext (product_paths a b)

end GR.Synthetic.Formal.Forms
