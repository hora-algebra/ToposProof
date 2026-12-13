import comparison.Atlas

/-! Componentwise comparison with the matching-family smooth atlas. -/
namespace ToposProof.Gravity.Chart
open GR.Synthetic GR.Synthetic.Spacetime Four Coordinates
open scoped ContDiff Manifold
noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (K → ℝ) M]
  [IsManifold 𝓘(ℝ, K → ℝ) ∞ M]

def view (p : M) : ((Ordinary M).patch p).ring ≃ Hom (Region (area p)) line :=
  ((presentation K M).onPatch p).ring.toEquiv.trans (display (area p))

variable (G : (Ordinary M).Geometry) (p : M)

abbrev converted := (presentation K M).geometry G
abbrev cov : Array₂ (area p) := (converted G).g.val p
abbrev inv : Array₂ (area p) := (converted G).h p

theorem metric_component (i j : K) :
    matrixOf (form (gram (cov G p))) i j = view p (G.g.val p i j) :=
  metric_basis _ _ _

theorem connection_component (a i j : K) :
    entry₃ (symbols (cov G p) (inv G p)) i j a = view p (G.gamma p a i j) := by
  refine (christoffel _ _ _ _ _).trans ?_
  apply congrArg (display (area p))
  exact (congrArg (fun f : K → K → K → Functions (area p) => f a i j)
    (gamma_eq (converted G) p)).trans ((presentation K M).connection G p a i j)

theorem curvature_component (a b i j : K) :
    component (riemann (cov G p) (inv G p)) a b i j =
      view p (G.riem p a b i j) := by
  refine (curvature_loop _ _ _ _ _ _).trans ?_
  apply congrArg (display (area p))
  exact (congrArg (fun f : K → K → K → Functions (area p) =>
    GR.loopR diff_partial f a b i j) (gamma_eq (converted G) p)).trans
      ((presentation K M).riemann G p a b i j)

theorem ricci_patch (i j : K) :
    Patch.Ric (cov G p) (inv G p) i j =
      ((presentation K M).onPatch p).ring (G.ricciTensor.val p i j) := by
  have e := congrArg (fun f : Array₂ (area p) => f i j) (ricci_eq (converted G) p)
  refine e.trans ?_
  change GR.ricci ((converted G).holonomyTensor p) i j =
    ((presentation K M).onPatch p).ring (GR.ricci (G.riem p) i j)
  rw [GR.ricci, GR.ricci, map_sum]
  exact Finset.sum_congr rfl fun a _ => (presentation K M).riemann G p a i a j

theorem ricci_component (i j : K) :
    matrixOf (ricci (cov G p) (inv G p)) i j = view p (G.ricciTensor.val p i j) :=
  (ricci_basis _ _ _ _).trans (congrArg (display (area p)) (ricci_patch G p i j))

theorem scalar_component :
    trace (cov G p) (inv G p) = view p (G.scalarCurvature.val p) := by
  refine (trace_value (U := area p) ((converted G).metric p)).trans ?_
  apply congrArg (display (area p))
  change GR.trace (inv G p) (Patch.Ric (cov G p) (inv G p)) =
    ((presentation K M).onPatch p).ring (GR.trace (G.h p) (G.ricciTensor.val p))
  simp only [GR.trace, map_sum, map_mul, ricci_patch]
  rfl

theorem einstein_component (Λ : (Ordinary M).Scalar) (i j : K) :
    einstein (cov G p) (inv G p) (smoothEquiv (area p) (Λ.val p)) i j =
      view p ((G.einsteinTensor Λ).val p i j) := by
  apply Morph.ext
  intro A x
  rw [einstein, ricci_component, metric_component, scalar_component,
    value_apply]
  let f := (atPlot x).comp ((presentation K M).onPatch p).ring.toRingHom
  have e : oneHalf A = f (G.half p) := (half_at x).symm.trans
    (congrArg (atPlot x) (half_eq (converted G) p).symm)
  rw [e]
  change _ = f (GR.einstein (G.g.val p) (G.h p) (G.ricciTensor.val p)
    (G.half p) (Λ.val p) i j)
  rw [GR.einstein, map_add, map_mul, map_sub, map_mul]
  rfl

/-- Read back the connection computed on the chart, with the derivative
and vector arguments in the order used in the atlas. -/
def readConnection (a i j : K) :=
  (view p).symm (entry₃ (symbols (cov G p) (inv G p)) i j a)

def readCurvature (a b i j : K) :=
  (view p).symm (component (riemann (cov G p) (inv G p)) a b i j)

theorem readConnection_eq : readConnection G p = G.gamma p := by
  funext a i j
  rw [readConnection, connection_component, Equiv.symm_apply_apply]

theorem readCurvature_eq : readCurvature G p = G.riem p := by
  funext a b i j
  rw [readCurvature, curvature_component, Equiv.symm_apply_apply]

theorem connection_overlap (e : M × M) :
    let X := Ordinary M
    GR.pullConnection (X.overlap e).d (X.left e).f (X.left e).J (X.left e).K
      (readConnection G (X.src e)) =
    GR.pullConnection (X.overlap e).d (X.right e).f (X.right e).J (X.right e).K
      (readConnection G (X.dst e)) := by
  intro X
  rw [readConnection_eq, readConnection_eq]
  exact G.connection_match e

theorem curvature_overlap (e : M × M) :
    let X := Ordinary M
    (X.left e).pullR (readCurvature G (X.src e)) =
    (X.right e).pullR (readCurvature G (X.dst e)) := by
  intro X
  rw [readCurvature_eq, readCurvature_eq]
  exact G.riemann_match e

#print axioms metric_component
#print axioms connection_component
#print axioms curvature_component
#print axioms ricci_component
#print axioms scalar_component
#print axioms einstein_component
#print axioms connection_overlap
#print axioms curvature_overlap
end
end ToposProof.Gravity.Chart
