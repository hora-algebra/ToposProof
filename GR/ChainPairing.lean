import GR.IntegrationOrientation
import GR.SheafFormLinearity

/-!
# The pairing between closed forms and cycles

Integration is real linear in the form. It takes closed forms to the
same number on homologous chains and ignores exact summands on cycles.
These are the two independence statements for the pairing, with
explicit witnesses in both directions. No comparison of cohomology
groups is assumed.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth Formal Formal.Forms Spacetime MeasureTheory
open scoped ContDiff _root_.Manifold
variable {X : Space.{0}} {n : ℕ}

theorem Box.integral_plus (b : Box n) (a w : Form (openSpace b.dom) n) :
    b.integral (Form.plus a w) = b.integral a + b.integral w := by
  unfold integral
  rw [← integral_add (b.integrable a) (b.integrable w)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  exact congrArg (fun q : Form.Alt (Fin n) n => q dir)
    (Form.ordinary_plus a w ⟨x,b.inside hx⟩)

theorem Box.integral_times (b : Box n) (a : Form (openSpace b.dom) n) (r : ℝ) :
    b.integral (Form.times r a) = r * b.integral a := by
  unfold integral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  exact congrArg (fun q : Form.Alt (Fin n) n => q dir)
    (Form.ordinary_times a r ⟨x,b.inside hx⟩)

theorem pair_plus (a b : DifferentialForm X n) (c : Chain X n) :
    pair (plus a b) c = pair a c + pair b c := by
  suffices e : pair (plus a b) = pair a + pair b from DFunLike.congr_fun e c
  apply FreeAddCommGroup.lift_ext
  intro z
  simp only [AddMonoidHom.add_apply,pair_cell,Cell.integrate,param_plus,Box.integral_plus]

theorem pair_times (a : DifferentialForm X n) (c : Chain X n) (r : ℝ) :
    pair (times r a) c = r * pair a c := by
  suffices e : pair (times r a) = r • pair a from DFunLike.congr_fun e c
  apply FreeAddCommGroup.lift_ext
  intro z
  change pair (times r a) (FreeAddCommGroup.of z) = r * pair a (FreeAddCommGroup.of z)
  simp only [pair_cell,Cell.integrate,param_times,Box.integral_times]

theorem pair_zero (h : Fans X) (c : Chain X n) : pair (Forms.zero X h n) c = 0 := by
  let z := Forms.zero X h n
  have k : times 0 z = z := by
    apply Subtype.ext
    apply coefficient_ext
    intro W v
    change W.alg.scalar 0 * coefficient z.val W v = coefficient z.val W v
    rw [map_zero,zero_mul]
    exact (tensorOf_read (Form.zero X n).val W v).symm
  exact (congrArg (fun a => pair a c) k.symm).trans
    ((pair_times z c 0).trans (zero_mul _))

variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def Closed (a : DifferentialForm (glued I M) n) : Prop :=
  exterior a = Forms.zero _ (glued_fans I M) (n+1)

theorem closed_exact (a : DifferentialForm (glued I M) n) : Closed (exterior a) := d_d a

theorem closed_on_boundary {a : DifferentialForm (glued I M) n} (h : Closed a)
    (c : Chain (glued I M) (n+1)) : pair a (boundary c) = 0 := by
  rw [← stokes,h,pair_zero]

theorem homologous {a : DifferentialForm (glued I M) n} (h : Closed a)
    {c d : Chain (glued I M) n} (b : Chain (glued I M) (n+1)) (hb : c - d = boundary b) :
    pair a c = pair a d := by
  apply sub_eq_zero.mp
  rw [← map_sub, hb,closed_on_boundary h]

theorem cohomologous (a : DifferentialForm (glued I M) (n+1))
    (b : DifferentialForm (glued I M) n) (c : Chain (glued I M) (n+1)) (h : boundary c = 0) :
    pair (plus a (exterior b)) c = pair a c := by
  rw [pair_plus,exact_on_cycle _ _ h,add_zero]

end GR.Synthetic.Cubical
