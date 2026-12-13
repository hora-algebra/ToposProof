import comparison.Derivative
import GR.OpenEinstein

/-! Internal chart data evaluated on a smooth open. We differentiate the
interpreted coefficients themselves when forming the curvature jet. -/
namespace ToposProof.Gravity.Chart
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Four Coordinates
noncomputable section

variable {U : Domain K} {A : Stage}

abbrev Array₂ (U : Domain K) := K → K → Functions U

def gram (g : Array₂ U) : Hom (Region U) Four.Matrix :=
  tabulate fun i => tabulate fun j => display U (g i j)

theorem gram_entry (g : Array₂ U) (i j : K) :
    entry₂ (gram g) i j = display U (g i j) := by
  simp [entry₂, gram]

abbrev chartHalf (U : Domain K) : Functions U := GR.Synthetic.half (openSpace U)

theorem half_at (x : (Region U).space.obj A) : atPlot x (chartHalf U) = oneHalf A := by
  apply Sample.ext
  intro W φ
  exact (φ.real (1/2)).symm

def gradient (G : Hom (Region U) Four.Matrix) : Hom (Region U) Cube :=
  tabulate fun i => tabulate fun j => tabulate fun k => derivative i (entry₂ G j k)

theorem gradient_entry (g : Array₂ U) (i j k : K) :
    entry₃ (gradient (gram g)) i j k = display U (diff i (g j k)) := by
  simp only [entry₃, gradient, entry₂, entry, derivative_display, gram]

def symbols (g h : Array₂ U) : Hom (Region U) Cube :=
  Coordinates.coefficients (gram h) (gradient (gram g))

def connection (g h : Array₂ U) : Hom (Region U) ΓSpace := extension (symbols g h)

theorem christoffel (g h : Array₂ U) (a i j : K) :
    entry₃ (symbols g h) i j a = display U (Patch.gamma g h a i j) := by
  apply Morph.ext
  intro A x
  rw [symbols, coefficient_apply, ← half_at x]
  change _ = atPlot x (GR.christoffel diff g h (chartHalf U) a i j)
  simp only [GR.christoffel, map_sum, map_mul, map_sub, map_add, gradient_entry,
    gram_entry]
  rfl

def firstJet (C : Hom (Region U) Cube) : Hom (Region U) Table :=
  tabulate fun i => tabulate fun j => tabulate fun b => tabulate fun a =>
    derivative i (entry₃ C j b a)

theorem jet_entry (g h : Array₂ U) (a b i j : K) :
    entry₄ (firstJet (symbols g h)) i j b a = display U (diff i (Patch.gamma g h a j b)) := by
  unfold entry₄ entry₃ entry₂ firstJet
  simp only [entry]
  rw [christoffel, derivative_display]

def riemann (g h : Array₂ U) : Hom (Region U) Rate :=
  curve (connection g h) (rates (firstJet (symbols g h)))

theorem curvature (g h : Array₂ U) (a b i j : K) :
    component (riemann g h) a b i j =
      display U (GR.curvature diff (Patch.gamma g h) a b i j) := by
  apply Morph.ext
  intro A x
  rw [riemann, connection, curve_basis]
  change _ = atPlot x (GR.curvature diff (Patch.gamma g h) a b i j)
  simp only [GR.curvature, map_sum, map_mul, map_sub, map_add, jet_entry, christoffel]
  rfl

theorem curvature_loop (g h : Array₂ U) (a b i j : K) :
    component (riemann g h) a b i j =
      display U (GR.loopR diff_partial (Patch.gamma g h) a b i j) := by
  rw [GR.loopR_eq, curvature]

theorem metric_basis (g : Array₂ U) (i j : K) :
    matrixOf (form (gram g)) i j = display U (g i j) := by
  apply Morph.ext
  intro A x
  rw [matrixOf, apply₂, form_basis, gram_entry]

abbrev ricci (g h : Array₂ U) := ric (riemann g h)
abbrev trace (g h : Array₂ U) := scalar (gram h) (ricci g h)

theorem ricci_basis (g h : Array₂ U) (i j : K) :
    matrixOf (ricci g h) i j = display U (Patch.Ric g h i j) := by
  apply Morph.ext
  intro A x
  rw [ricci, ric_basis]
  change _ = atPlot x (Patch.Ric g h i j)
  simp only [Patch.Ric, GR.ricci, map_sum, curvature]
  rfl

variable {g h : Array₂ U}

theorem trace_value (m : GR.Metric g h) :
    trace g h = display U (GR.trace h (Patch.Ric g h)) := by
  apply Morph.ext
  intro A x
  have e (i j : K) : (entry₂ (gram h) i j).app x = (entry₂ (gram h) j i).app x := by
    rw [gram_entry, gram_entry, m.invSymm]
  rw [trace, scalar_symm _ _ x e]
  change _ = atPlot x (GR.trace h (Patch.Ric g h))
  simp only [GR.trace, map_sum, map_mul, ricci_basis, gram_entry]
  rfl

def einstein (g h : Array₂ U) (Λ : Functions U) (i j : K) : Hom (Region U) line :=
  Coordinates.value (matrixOf (ricci g h) i j) (matrixOf (form (gram g)) i j)
    (trace g h) (display U Λ)

theorem einstein_value (m : GR.Metric g h) (Λ : Functions U) (i j : K) :
    einstein g h Λ i j =
      display U (GR.einstein g h (Patch.Ric g h) (chartHalf U) Λ i j) := by
  apply Morph.ext
  intro A x
  rw [einstein, value_apply, ← half_at x, ricci_basis, metric_basis, trace_value m]
  change _ = atPlot x (GR.einstein g h (Patch.Ric g h) (chartHalf U) Λ i j)
  simp only [GR.einstein, map_mul, map_add, map_sub]
  rfl

#print axioms christoffel
#print axioms curvature_loop
#print axioms einstein_value
end
end ToposProof.Gravity.Chart
