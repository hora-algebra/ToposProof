import comparison.Smooth
import comparison.Specialize

/-! Connect the six interpreted certificates to the global equation used for
the two-way correspondence. Quantification over points selects charts.
The laws on each chart hold at arbitrary generalized parameters. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime
open Four Coordinates Chart
open scoped ContDiff Manifold
noncomputable section

section
variable {U : GR.Smooth.Domain K} (g : Array₂ U)

/-- An internal perfect matrix on a chart determines a unique smooth inverse,
and hence all the specified jets and trace laws with that inverse. -/
theorem from_perfect (c : Certified) :
    Perfect (gram g) ↔ ∃! h : Array₂ U, GR.Metric g h ∧ LocalGeometry g h := by
  rw [perfect_chart]
  constructor
  · rintro ⟨h,m⟩
    refine ⟨h, ⟨m, specialize c m⟩, ?_⟩
    rintro k ⟨n,_⟩
    have e := inverse_unique ((inverse_gram g k).mpr n).2 ((inverse_gram g h).mpr m).2
    funext i j
    apply (display U).injective
    rw [← gram_entry, ← gram_entry, e]
  · rintro ⟨h, ⟨m,_⟩, _⟩
    exact ⟨h,m⟩
end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (K → ℝ) M]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ M]
  (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

def onPatches (G : (atlas K M).Geometry) : Prop :=
  (∀ p : M, LocalGeometry (U := area p) (G.g.val p) (G.h p)) ∧ onAtlas Λ κ S G

theorem patches_iff (c : Certified) (G : (atlas K M).Geometry) :
    onPatches Λ κ S G ↔ onAtlas Λ κ S G :=
  ⟨And.right, fun e => ⟨fun p => specialize c (G.metric p), e⟩⟩

theorem smooth (c : Certified) (G : (Ordinary M).Geometry) :
    onPatches Λ κ S (converted G) ↔ G.einsteinTensor Λ = (Ordinary M).scale κ S :=
  (patches_iff Λ κ S c _).trans (smooth_iff Λ κ S G)

def Presented (G : MetricField (glued K M)) : Prop :=
  onPatches Λ κ S (metricEquiv K M ((metrics K M).symm G))

theorem plots (c : Certified) (G : MetricField (glued K M)) :
    Presented Λ κ S G ↔ Equation.EquationAt Λ κ S G :=
  (patches_iff Λ κ S c _).trans (plot_iff Λ κ S G)

/-- Use the same observer and signature predicates as the plot comparison. -/
def Solutions :=
  {z : MetricField (glued K M) × Formal.Section (glued K M) //
    Formal.Lorentz z.1.val ∧ Formal.Observer z.1.val z.2 ∧ Presented Λ κ S z.1}

def toGlobal (c : Certified) : Solutions Λ κ S ≃ Equation.Models Λ κ S :=
  Equiv.subtypeEquivRight fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (plots Λ κ S c _))

def correspondence (c : Certified) : SmoothSpacetimes Λ κ S ≃ Solutions Λ κ S :=
  (Equation.compare Λ κ S).trans (toGlobal Λ κ S c).symm

theorem agrees (c : Certified) (z : SmoothSpacetimes Λ κ S) :
    Equation.toPlots Λ κ S (toGlobal Λ κ S c (correspondence Λ κ S c z)) =
      Formal.correspondence Λ κ S z := by
  rw [correspondence, Equiv.trans_apply, Equiv.apply_symm_apply, Equation.agrees]

#print axioms from_perfect
#print axioms smooth
#print axioms plots
#print axioms correspondence
#print axioms agrees
end
end ToposProof.Gravity.Jet
