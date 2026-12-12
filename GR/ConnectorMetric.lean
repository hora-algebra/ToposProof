import GR.ChartConnector
import GR.PairingSlope

/-!
# The metric law for the chart connector

The definition of compatibility is intrinsic. Its verification here
uses the coefficient of the metric evaluated on two actual velocities
over the same infinitesimal displacement.
-/
noncomputable section
namespace GR.Synthetic.Grid
open GR.Smooth TrivSqZeroExt Fan GR.PerfectPairing
open scoped DualNumber

variable {I : Type} [Fintype I] {U : Domain I} {A : Stage} {x : Pt U A}
  {a b c : TangentAt (openSpace U) x}

theorem foot (z : Square a b) : base z.point = x := z.origin

theorem left_side (z : Square a b) : first z.point = coords x a := by
  funext i
  exact congrArg (fun y : Pt U A.tangent => (y.val i).snd) z.horizontal

theorem right_side (z : Square a b) : second z.point = coords x b := by
  funext i
  exact congrArg (fun y : Pt U A.tangent => (y.val i).snd)
    ((col_formula z.point).symm.trans z.vertical)

def coefficients (x : Pt U A) (Γ : I → I → I → Functions U) (v : I → A.ring)
    (k j : I) := ∑ i, read x (Γ k i j) * v i

theorem connector_value (Γ : I → I → I → Functions U) (z : Square a b) (i : I) :
    coords x ((connect Γ).eval z) i =
    mixed z.point i + mv (coefficients x Γ (coords x a)) (coords x b) i := by
  change result Γ z.point i = _
  unfold result coefficients
  rw [foot z,left_side z,right_side z]
  exact congrArg (mixed z.point i + ·) (mv_eq (fun k t j => read x (Γ k t j))
    (coords x a) (coords x b) i).symm

theorem vel_fst (z : Square a b) (i : I) :
    (coords a.val z.leg i).fst = coords x b i := congrFun (right_side z) i

theorem vel_snd (z : Square a b) (i : I) :
    (coords a.val z.leg i).snd = mixed z.point i := rfl

theorem path_const (a : TangentAt (openSpace U) x) (f : Functions U) :
    (f.val A.tangent a.val).fst = read x f := by
  have e := f.property _ _ (reduceBase A) a.val
  rw [a.property] at e
  exact e

variable [DecidableEq I]

theorem path_slope (a : TangentAt (openSpace U) x) (f : Functions U) :
    (f.val A.tangent a.val).snd = ∑ i, coords x a i * read x (diff i f) := by
  obtain ⟨v,rfl⟩ := (coords x).symm.surjective a
  obtain ⟨g,rfl⟩ := (smoothEquiv U).surjective f
  rw [Equiv.apply_symm_apply]
  simp only [diff_eq]
  exact slope_eq g x v

theorem compatible (Γ : I → I → I → Functions U) (g : Bilinear (openSpace U))
    (co : GR.Compatible diff (Tensor.matrix U g) Γ) :
    (connect Γ).Compatible g := by
  intro A x a b c y z
  let G := Tensor.matrix U g
  let t := fun i j => (G i j).val A.tangent a.val
  let l := fun i j => read x (G i j)
  let B := coefficients x Γ (coords x a)
  have h (i j : I) : (t i j).snd = ∑ k, (B k i * l k j + B k j * l i k) :=
    (path_slope a (G i j)).trans (compatible_dir co (read x) (coords x a) i j)
  have e := gram_slope B l t (fun i j => path_const a (G i j)) h
    (coords a.val y.leg) (coords a.val z.leg)
  simp only [vel_fst, vel_snd] at e
  rw [Bilinear.components, Bilinear.components, Bilinear.components]
  simp only [connector_value]
  exact e

theorem leviCivita {g : Bilinear (openSpace U)} {h : I → I → Functions U}
    (m : Metric (Tensor.matrix U g) h) {q : Functions U} (two : q+q=1) :
    (connect (christoffel diff (Tensor.matrix U g) h q)).LeviCivita g :=
  ⟨symmetric (christoffel_torsionFree m _ _), compatible _ _ (christoffel_compatible m _ two)⟩

end GR.Synthetic.Grid
