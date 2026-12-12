import GR.PathOrientation

/-!
# The Einstein equation tested on pairs of infinitesimal paths

The two contractions of the square holonomy are first glued. All tests
in the resulting field equation use only scalars and pairs of paths at
a common point. The reverse implication uses a generic point, hence also
recovers the coefficient equations, including their nilpotent content.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.PerfectPairing GR.Smooth
open scoped ContDiff _root_.Manifold
universe u

def Balance {X : Space.{u}} (r g s : Bilinear X) (a b : Scalar X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (v w : TangentAt X x),
    Bilinear.value r v w + a.val A x * Bilinear.value g v w =
      b.val A x * Bilinear.value s v w

def half (X : Space.{u}) : Scalar X :=
  ⟨fun A _ => A.scalar (1/2), fun _ _ φ _ => φ.real _⟩

theorem half_add (X : Space.{u}) : half X + half X = 1 := by
  apply Subtype.ext
  funext A x
  change A.scalar (1/2) + A.scalar (1/2) = 1
  rw [← map_add, show (1/2:ℝ) + 1/2 = 1 by norm_num, map_one]

namespace Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A : Stage} {p : M}

omit [DecidableEq I] in
private theorem gram_add {R : Type*} [CommRing R] (r g s : I → I → R) (a b : R)
    (eq : ∀ i j, r i j + a * g i j = b * s i j) (v w : I → R) :
    gram r v w + a * gram g v w = b * gram s v w := by
  simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = v i * w j * (r i j + a * g i j) := by ring
    _ = _ := by rw [eq]; ring

theorem balance_iff (r g s : Bilinear (glued I M)) (a b : Scalar (glued I M)) :
    Balance r g s a b ↔ ∀ (p : M) (i j : I),
      (bilinear I M r).val p i j + (globalScalars I M a).val p * (bilinear I M g).val p i j =
      (globalScalars I M b).val p * (bilinear I M s).val p i j := by
  constructor
  · intro h p i j
    let U := Smooth.Manifold.patch I p
    let x : Here I p (chartStage U) := genericPoint U
    let F := localFrame x
    have e := h _ ((into I p).app x) (F.basis.symm (axis i)) (F.basis.symm (axis j))
    have eval_axis (t : Bilinear (glued I M)) :
        Bilinear.value t (F.basis.symm (axis i)) (F.basis.symm (axis j)) = atMatrix t x i j := by
      rw [local_gram]
      change gram _ (F.basis _) (F.basis _) = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, components]
    rw [eval_axis, eval_axis, eval_axis] at e
    apply (smoothEquiv U).symm.injective
    exact e
  · intro e A y v w
    obtain ⟨p,x,rfl⟩ := representatives y
    rw [local_gram, local_gram, local_gram]
    apply gram_add
    intro i j
    let f : ((atlas I M).patch p).ring →+* A.ring := character (X:=chartSpace I p) x
    have k := congrArg f (e p i j)
    rw [map_add, map_mul, map_mul] at k
    exact k

variable (g : MetricTensor (glued I M))

def ricciPaths : Bilinear (glued I M) := (bilinear I M).symm (fromPaths g).ricciTensor

def scalarPaths : Scalar (glued I M) := (globalScalars I M).symm (fromPaths g).scalarCurvature

theorem ricci_loop (p : M) :
    (bilinear I M (ricciPaths g)).val p = ricci ((fromPaths g).holonomyTensor p) := by
  rw [ricciPaths, Equiv.apply_symm_apply, (fromPaths g).loopRicci]

theorem scalar_loop (p : M) :
    (globalScalars I M (scalarPaths g)).val p =
      trace ((fromPaths g).h p) (ricci ((fromPaths g).holonomyTensor p)) := by
  rw [scalarPaths, Equiv.apply_symm_apply, (fromPaths g).loopScalar]

def Equation (Λ κ : Scalar (glued I M)) (S : Bilinear (glued I M)) : Prop :=
  Balance (ricciPaths g) g.val S (Λ - half _ * scalarPaths g) κ

theorem half_local (p : M) :
    (globalScalars I M (half _)).val p = (fromPaths g).half p := by
  let U := Smooth.Manifold.patch I p
  apply Subtype.ext
  funext A x
  exact (A.real (U:=U) x.property (1/2)).symm

theorem equation_loop (Λ κ : Scalar (glued I M)) (S : Bilinear (glued I M)) :
    Equation g Λ κ S ↔ LoopEquation (fromPaths g) (globalScalars I M Λ)
      (globalScalars I M κ) (bilinear I M S) := by
  rw [Equation, balance_iff]
  have eq (p : M) :
      (globalScalars I M (Λ - half _ * scalarPaths g)).val p =
      (globalScalars I M Λ).val p - (fromPaths g).half p *
        trace ((fromPaths g).h p) (ricci ((fromPaths g).holonomyTensor p)) := by
    rw [← scalar_loop, ← half_local g p]
    exact (map_sub (Synthetic.restrict (into I p)) Λ _).trans
      (congrArg (_ - ·) (map_mul (Synthetic.restrict (into I p)) _ _))
  simp only [eq, ricci_loop]
  rfl

end Spacetime
end GR.Synthetic
