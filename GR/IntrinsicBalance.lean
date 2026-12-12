import GR.PathDivergence
import GR.Conservation

/-!
# Source conservation from the equation on pairs of paths

An infinitesimally constant coupling multiplies the divergence by a
scalar. The field equation then gives the differential of the
cosmological term. The zero-divergence conclusion uses an invertible
coupling, since a nonzero scalar need not cancel at an infinitesimal stage.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth GR.PerfectPairing
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {A : Stage}

def slopeOf (a : Scalar X) {x : X.obj A} (v : TangentAt X x) : A.ring :=
  (a.val A.tangent v.val).snd

def InfinitesimallyConstant (a : Scalar X) : Prop :=
  ∀ (A : Stage) (x : X.obj A) (v : TangentAt X x), slopeOf a v = 0

def scalarConstant (X : Space.{u}) : ℝ →+* Scalar X where
  toFun r := ⟨fun A _ => A.scalar r, fun _ _ φ _ => φ.real r⟩
  map_zero' := Subtype.ext (funext fun A => funext fun _ => map_zero A.scalar)
  map_one' := Subtype.ext (funext fun A => funext fun _ => map_one A.scalar)
  map_add' a b := Subtype.ext (funext fun A => funext fun _ => map_add A.scalar a b)
  map_mul' a b := Subtype.ext (funext fun A => funext fun _ => map_mul A.scalar a b)

theorem scalar_constant (X : Space.{u}) (r : ℝ) :
    InfinitesimallyConstant (scalarConstant X r) := fun _ _ _ => rfl

namespace Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {p : M}
  {g : MetricTensor (glued I M)} {t : Bilinear (glued I M)} {Λ κ : Scalar (glued I M)}

theorem constant_local (h : InfinitesimallyConstant Λ) (p : M) (i : I) :
    Synthetic.diff i ((globalScalars I M Λ).val p) = 0 := by
  apply Subtype.ext
  funext A x
  exact h A _ (push (into I p) ((coords x).symm (axis i)))

theorem balance_components (e : Einstein g Λ κ t) (c : InfinitesimallyConstant κ) (p : M) (j : I) :
    restrict (into I p) κ * chartDiv g t p j =
      Synthetic.diff j ((globalScalars I M Λ).val p) := by
  have eq := (intrinsic_loop g Λ κ t).mp e
  rw [LoopEquation, (fromPaths g).loop_field_iff,(fromPaths g).field_iff] at eq
  exact field_balance ((fromPaths g).metric p) diff_partial ((fromPaths g).two p)
    (constant_local c p) (eq p) j

theorem source_balance (e : Einstein g Λ κ t) (c : InfinitesimallyConstant κ)
    (x : (glued I M).obj A) (w : TangentAt (glued I M) x) :
    ∃ r, (connection g).DivergesAt (horizontal_exists g) g.val t w r ∧
      κ.val A x * r = slopeOf Λ w := by
  obtain ⟨p,z,rfl⟩ := representatives x
  obtain ⟨v,rfl⟩ := (push_bijective z).surjective w
  refine ⟨_, divergence_read g t z (push (into I p) v),?_⟩
  have m : (localFrame z).basis (push (into I p) v) = coords z v :=
    congrArg (coords z) ((tangentChart z).symm_apply_apply v)
  rw [m]
  refine Eq.trans ?_ (Grid.path_slope v ((globalScalars I M Λ).val p)).symm
  rw [form,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← balance_components e c p i,map_mul]
  exact mul_left_comm _ _ _

theorem source_conservation (e : Einstein g Λ κ t) (cl : InfinitesimallyConstant Λ)
    (ck : InfinitesimallyConstant κ) (unit : IsUnit κ) : Conserved g t := by
  refine ⟨connection g,compatible g,horizontal_exists g,?_⟩
  intro A x w
  obtain ⟨r,d,b⟩ := source_balance e ck x w
  have u := unit.map (character (X:=glued I M) x)
  have eq : r = 0 := u.mul_left_cancel (b.trans ((cl A x w).trans (mul_zero _).symm))
  exact eq ▸ d

theorem real_coupling {l k : ℝ} (hk : k ≠ 0)
    (e : Einstein g (scalarConstant _ l) (scalarConstant _ k) t) : Conserved g t :=
  source_conservation e (scalar_constant _ _) (scalar_constant _ _)
    ((isUnit_iff_ne_zero.mpr hk).map (scalarConstant _))

end Spacetime
end GR.Synthetic
