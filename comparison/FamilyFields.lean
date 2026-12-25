import comparison.FamilyDomain
import comparison.Construct
import comparison.FamilyFrame

/-! Metric, Christoffel symbols, curvature and both contractions on X × V for
the plots X of a smooth domain P. Each component is the ordinary expression in
smooth functions on P × ℝ⁴, with derivatives in the four spacetime directions. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates
noncomputable section

variable {J : Type} [Fintype J] {P : Domain J} {A : Stage}

def metric (g : Matrix₂ (total P)) : Hom (Whole P) Four.Matrix :=
  tabulate fun i => tabulate fun j => scalars P (g i j)

def vector (u : K → Functions (total P)) : Hom (Whole P) V := tabulate fun i => scalars P (u i)

theorem metric_entry (g : Matrix₂ (total P)) (i j : K) :
    entry₂ (metric g) i j = scalars P (g i j) := by
  simp [entry₂, metric]

theorem metric_onto (H : Hom (Whole P) Four.Matrix) : ∃ g, metric g = H := by
  refine ⟨fun i j => (scalars P).symm (entry₂ H i j), ?_⟩
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  exact (metric_entry _ i j).trans ((scalars P).apply_symm_apply _)

theorem metric_injective : Function.Injective (metric (P := P)) := by
  intro g h e
  funext i j
  apply (scalars P).injective
  rw [← metric_entry, ← metric_entry, e]

theorem vector_onto (v : Hom (Whole P) V) : ∃ u, vector u = v := by
  refine ⟨fun i => (scalars P).symm (Coordinates.read v i), ?_⟩
  apply Coordinates.ext
  intro i
  rw [vector, Coordinates.entry]
  exact (scalars P).apply_symm_apply _

theorem vector_injective : Function.Injective (vector (P := P)) := by
  intro u v e
  funext i
  apply (scalars P).injective
  have k := congrArg (fun w => Coordinates.read w i) e
  simpa only [vector, Coordinates.entry] using k

theorem metric_values (g : Matrix₂ (total P)) (x : (Whole P).space.obj A) (i j : K) :
    entries (metric g) x i j = ev x (g i j) := by
  rw [entries, metric_entry]
  rfl

theorem inverse_metric (g h : Matrix₂ (total P)) :
    Coordinates.Symmetric (metric g) ∧ Coordinates.Inverse (metric g) (metric h) ↔
      GR.Metric g h := by
  constructor
  · rintro ⟨symm,inv⟩
    have m {A : Stage} (x : (Whole P).space.obj A) := to_metric symm inv x
    refine ⟨?_,?_,?_⟩
    · intro i j
      apply (scalars P).injective
      rw [← metric_entry, ← metric_entry, symm i j]
    · intro i j
      apply (scalars P).injective
      rw [← metric_entry, ← metric_entry, ((inverse_iff _ _).mp inv).1 i j]
    · intro i j
      apply ev_ext
      intro A x
      rw [map_sum, apply_ite (ev x), map_one, map_zero]
      simp only [map_mul]
      simpa only [metric_values] using (m x).inv i j
  · intro m
    apply from_metric
    intro A x
    have n := GR.PerfectPairing.map m (ev x)
    rw [show entries (metric g) x = fun i j => ev x (g i j) from
      funext fun i => funext (metric_values g x i),
      show entries (metric h) x = fun i j => ev x (h i j) from
      funext fun i => funext (metric_values h x i)]
    exact n

theorem perfect_metric (g : Matrix₂ (total P)) :
    Perfect (metric g) ↔ ∃ h : Matrix₂ (total P), GR.Metric g h := by
  rw [perfect_iff]
  constructor
  · rintro ⟨symm, H, inv⟩
    obtain ⟨h,rfl⟩ := metric_onto H
    exact ⟨h,(inverse_metric g h).mp ⟨symm,inv⟩⟩
  · rintro ⟨h,m⟩
    obtain ⟨symm,inv⟩ := (inverse_metric g h).mpr m
    exact ⟨symm, metric h, inv⟩

theorem gram_join (g : Matrix₂ (total P)) : (gram g).comp (join P) = metric g := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  change (entry₂ (gram g) i j).comp (join P) = entry₂ (metric g) i j
  rw [gram_entry, metric_entry]
  rfl

theorem frame_metric {g : Matrix₂ (total P)} (symm : ∀ i j, g i j = g j i) :
    Lorentz.HasFrame (form (metric g)) ↔
      ∀ x : Point (total P), GR.Synthetic.Signature (fun ij => value x (g ij.1 ij.2)) := by
  rw [← gram_join, ← Lorentz.form_pull, has_frame_iso (join P) (split P) join_split]
  exact frame_iff symm

theorem strict_scalar (f : Functions (total P)) :
    Order.Strict (scalars P f) ↔ ∀ x : Point (total P), value x f < 0 :=
  (strict_iso (join P) (split P) join_split _).trans (strict_iff f)

theorem metric_basis (g : Matrix₂ (total P)) (i j : K) :
    matrixOf (form (metric g)) i j = scalars P (g i j) := by
  apply Morph.ext
  intro A x
  rw [matrixOf, apply₂, form_basis, metric_entry]

theorem norm_vector (g : Matrix₂ (total P)) (u : K → Functions (total P)) :
    apply₂ (form (metric g)) (vector u) (vector u) =
      scalars P (∑ i, ∑ j, u i * u j * g i j) := by
  apply Morph.ext
  intro A x
  rw [Lorentz.form_gram, scalars_app]
  simp only [GR.PerfectPairing.gram, Lorentz.components, vector, Coordinates.entry,
    metric_values, scalars_app, map_sum, map_mul]

variable [DecidableEq J]

def slopes (g : Matrix₂ (total P)) : Hom (Whole P) Cube :=
  tabulate fun i => tabulate fun j => tabulate fun k => scalars P (D i (g j k))

theorem slopes_entry (g : Matrix₂ (total P)) (i j k : K) :
    entry₃ (slopes g) i j k = scalars P (D i (g j k)) := by
  simp only [entry₃, slopes, entry₂, Coordinates.entry]

def symbols (g h : Matrix₂ (total P)) : Hom (Whole P) Cube :=
  Coordinates.coefficients (metric h) (slopes g)

theorem symbols_entry (g h : Matrix₂ (total P)) (a i j : K) :
    entry₃ (symbols g h) i j a = scalars P (gamma g h a i j) := by
  apply Morph.ext
  intro A x
  rw [symbols, coefficient_apply, ← half_ev x, scalars_app]
  simp only [GR.christoffel, map_sum, map_mul, map_sub, map_add, slopes_entry,
    metric_entry, scalars_app]

abbrev connection (g h : Matrix₂ (total P)) : Hom (Whole P) ΓSpace := extension (symbols g h)

/-- The derivatives of all connection coefficients. -/
def jet (g h : Matrix₂ (total P)) : Hom (Whole P) Table :=
  tabulate fun i => tabulate fun j => tabulate fun b => tabulate fun a =>
    scalars P (D i (gamma g h a j b))

theorem jet_entry (g h : Matrix₂ (total P)) (a b i j : K) :
    entry₄ (jet g h) i j b a = scalars P (D i (gamma g h a j b)) := by
  unfold entry₄ entry₃ entry₂ jet
  simp only [Coordinates.entry]

def riemann (g h : Matrix₂ (total P)) : Hom (Whole P) Rate :=
  curve (connection g h) (rates (jet g h))

theorem riemann_entry (g h : Matrix₂ (total P)) (a b i j : K) :
    component (riemann g h) a b i j = scalars P (GR.curvature D (gamma g h) a b i j) := by
  apply Morph.ext
  intro A x
  rw [riemann, curve_basis, scalars_app]
  simp only [GR.curvature, map_sum, map_mul, map_sub, map_add, jet_entry, symbols_entry,
    scalars_app]

abbrev ricciForm (g h : Matrix₂ (total P)) : Hom (Whole P) Form₂ := ric (riemann g h)
abbrev traceOf (g h : Matrix₂ (total P)) : Hom (Whole P) line :=
  Coordinates.scalar (metric h) (ricciForm g h)

theorem ricci_entry (g h : Matrix₂ (total P)) (i j : K) :
    matrixOf (ricciForm g h) i j = scalars P (Ric g h i j) := by
  apply Morph.ext
  intro A x
  rw [ricciForm, ric_basis, scalars_app]
  simp only [GR.ricci, map_sum, riemann_entry, scalars_app]

theorem trace_entry {g h : Matrix₂ (total P)} (m : GR.Metric g h) :
    traceOf g h = scalars P (GR.trace h (Ric g h)) := by
  apply Morph.ext
  intro A x
  have e (i j : K) : (entry₂ (metric h) i j).app x = (entry₂ (metric h) j i).app x := by
    rw [metric_entry, metric_entry, m.invSymm]
  rw [traceOf, scalar_symm _ _ x e, scalars_app]
  simp only [GR.trace, map_sum, map_mul, ricci_entry, metric_entry, scalars_app]

#print axioms perfect_metric
#print axioms frame_metric
#print axioms symbols_entry
#print axioms riemann_entry
#print axioms ricci_entry
#print axioms trace_entry
end
end ToposProof.Gravity.Families
