import gravity.Koszul
import GR.SheafUnits
import GR.OpenScalars

/-! A smooth reciprocal square root on the positive locus. We apply the
operation to every formal plot and prove that the results commute with
arbitrary changes of stage. Positivity is tested only on residues. -/
namespace ToposProof.Gravity.Order
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
noncomputable section

def positiveRay : Domain Unit :=
  ⟨{x | 0 < x ()}, isOpen_lt continuous_const (continuous_apply ())⟩

def inverseRoot : Fn positiveRay :=
  mk positiveRay (fun x => (√(x ()))⁻¹)
    (((contDiff_apply ℝ (fun _ : Unit => ℝ) ()).contDiffOn.sqrt
      (fun x hx => (show 0 < x () from hx).ne')).inv
      (fun x hx => (Real.sqrt_pos_of_pos (show 0 < x () from hx)).ne'))

theorem inverseRoot_law : (inverseRoot * inverseRoot) * coord positiveRay () = 1 := by
  apply GR.Smooth.ext
  intro x
  have h : 0 < x.val () := x.property
  change ((√(x.val ()))⁻¹ * (√(x.val ()))⁻¹) * x.val () = 1
  rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

variable {A B : Stage}

def Positive (u : R.obj A) : Prop :=
  ∀ (T : Test) (φ : Arrow A T.alg) (p : Point T.dom), 0 < observe T φ p u

theorem Positive.reindex {u : R.obj A} (h : Positive u) (ψ : Arrow A B) :
    Positive (subst ψ u) := fun T φ p => h T (φ.comp ψ) p

theorem in_ray {u : R.obj A} (h : Positive u) (T : Test) (φ : Arrow A T.alg) :
    T.alg.In positiveRay (fun _ => read T φ u) := by
  intro q hq
  obtain ⟨p,rfl⟩ := faces T.shape T.dom q hq
  exact h T φ p

def scale (u : R.obj A) (h : Positive u) : R.obj A where
  val T φ := T.alg.act (in_ray h T φ) inverseRoot
  natural T W φ ψ := by
    refine (ψ.natural (in_ray h T φ) inverseRoot).trans ?_
    have e : ψ.hom (read T φ u) = read W (ψ.comp φ) u := u.natural T W φ ψ
    exact (show ∀ (b c : W.alg.ring)
      (l : W.alg.In positiveRay (fun _ => b)) (r : W.alg.In positiveRay (fun _ => c)),
      b = c → W.alg.act l inverseRoot = W.alg.act r inverseRoot from
        fun _ _ _ _ eq => by cases eq; rfl) _ _ _ _ e

theorem scale_law (u : R.obj A) (h : Positive u) : (scale u h * scale u h) * u = 1 := by
  apply Sample.ext
  intro T φ
  have e := congrArg (T.alg.act (in_ray h T φ)) inverseRoot_law
  rw [map_mul, map_mul, T.alg.projections, map_one] at e
  exact e

theorem scale_natural (u : R.obj A) (h : Positive u) (ψ : Arrow A B) :
    subst ψ (scale u h) = scale (subst ψ u) (h.reindex ψ) := rfl

#print axioms scale_law
#print axioms scale_natural
end
end ToposProof.Gravity.Order
