import comparison.FamilyCurvature
import comparison.FamilyAuxiliary
import comparison.RelativeSolutions

/-! The relative solution predicate for the plots X of a smooth domain P. The
auxiliary fields are forced to be the Levi-Civita connection, its curvature and
the two traces. What remains is the ordinary field equation in the ring of
smooth functions on P × ℝ⁴, with derivatives in the spacetime directions. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul
noncomputable section

section
variable {X : Sheaf}

theorem form_from {T : Hom X Form₂} (linear : Jet.RicciLinear.valid T) {m : Hom X Four.Matrix}
    (e : ∀ i j, matrixOf T i j = entry₂ m i j) : T = form m := by
  have same : matrixFrom T = m := by
    apply Coordinates.ext
    intro i
    apply Coordinates.ext
    intro j
    rw [matrixFrom, Coordinates.entry, Coordinates.entry]
    exact e i j
  rw [← same]
  exact form_linear linear

theorem einstein_axes {B T S : Hom X Form₂} {z l k : Hom X line}
    (e : Relative.Einstein B T z l k S) (i j : K) {A : Stage} (x : X.space.obj A) :
    (matrixOf T i j).app x + (l.app x - oneHalf A * z.app x) * (matrixOf B i j).app x =
      k.app x * (matrixOf S i j).app x :=
  e (E.ident X) (axis X i) (axis X j) A x

/-- Remove the tuples, with the pairing replaced by the matrix of the metric. -/
theorem solves_parts (l k : Hom (Relative.World X) line) (S : Hom (Relative.World X) Form₂)
    (g : Hom (Relative.World X) Four.Matrix) (u : Hom (Relative.World X) V) :
    Relative.Solves (X := X) (E.pair l (E.pair k S)) (E.pair g u) ↔
      ∃ (F : Hom (Relative.World X) ΓSpace) (C : Hom (Relative.World X) Rate)
        (A : Hom (Relative.World X) Form₂) (z : Hom (Relative.World X) line),
        Perfect g ∧ Jet.ConnectionLinear.valid F ∧ Relative.Symmetric F ∧
        Relative.IsParallel (form g) F ∧ Jet.Measured.valid F (Relative.displaced F) C ∧
        Relative.Contracts C A ∧ Relative.Raises (form g) A z ∧ Lorentz.HasFrame (form g) ∧
        Order.Strict (apply₂ (form g) u u) ∧ Jet.RicciLinear.valid S ∧
        Relative.Einstein (form g) A z l k S := by
  constructor
  · rintro ⟨a,perfect,pair,linear,symm,par,square,con,rai,frame,time,source,field⟩
    change Relative.pairing a = form g at pair
    rw [pair] at par rai frame time field
    exact ⟨Relative.symbols a, Relative.tensor a, Relative.ricci a, Relative.scalar a,
      perfect, linear, symm, par, square, con, rai, frame, time, source, field⟩
  · rintro ⟨F,C,A,z,perfect,linear,symm,par,square,con,rai,frame,time,source,field⟩
    exact ⟨E.pair (form g) (E.pair F (E.pair C (E.pair A z))),
      perfect, rfl, linear, symm, par, square, con, rai, frame, time, source, field⟩
end

variable {J : Type} [Fintype J] {P : Domain J}

def prescribed (Λ κ : Functions (total P)) (s : Matrix₂ (total P)) : Relative.Data (Param P) :=
  E.pair (scalars P Λ) (E.pair (scalars P κ) (form (metric s)))

def unknown (g : Matrix₂ (total P)) (u : K → Functions (total P)) : Relative.Fields (Param P) :=
  E.pair (metric g) (vector u)

theorem unknown_onto (m : Relative.Fields (Param P)) : ∃ g u, unknown g u = m := by
  obtain ⟨g,hg⟩ := metric_onto (Relative.matrix m)
  obtain ⟨u,hu⟩ := vector_onto (Relative.velocity m)
  refine ⟨g,u,?_⟩
  rw [unknown, hg, hu]
  rfl

theorem unknown_injective {g g' : Matrix₂ (total P)} {u u' : K → Functions (total P)}
    (e : unknown g u = unknown g' u') : g = g' ∧ u = u' :=
  ⟨metric_injective (congrArg Relative.matrix e), vector_injective (congrArg Relative.velocity e)⟩

/-- Every prescription with a bilinear source has smooth components. -/
theorem prescribed_onto (d : Relative.Data (Param P))
    (linear : Jet.RicciLinear.valid (Relative.source d)) :
    ∃ Λ κ s, prescribed Λ κ s = d := by
  obtain ⟨s,hs⟩ := metric_onto (matrixFrom (Relative.source d))
  refine ⟨(scalars P).symm (Relative.cosmological d), (scalars P).symm (Relative.coupling d),
    s, ?_⟩
  rw [prescribed, hs, ← form_linear linear, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

theorem form_values (g : Matrix₂ (total P)) {Y : Sheaf} (p : Hom Y (Whole P)) (v w : Hom Y V)
    {A : Stage} (y : Y.space.obj A) :
    (apply₂ ((form (metric g)).comp p) v w).app y =
      ∑ i, ∑ j, Lorentz.components v y i * Lorentz.components w y j * ev (p.app y) (g i j) := by
  rw [Lorentz.form_pull, Lorentz.form_gram]
  have e : entries ((metric g).comp p) y = fun i j => ev (p.app y) (g i j) :=
    funext fun i => funext fun j => metric_values g (p.app y) i j
  rw [e]
  rfl

variable [DecidableEq J]

theorem ricci_form (laws : Jet.Certified) (g h : Matrix₂ (total P)) :
    ricciForm g h = form (metric (Ric g h)) :=
  form_from (traced g h laws).1 fun i j => (ricci_entry g h i j).trans (metric_entry _ i j).symm

theorem field_law (laws : Jet.Certified) {g h : Matrix₂ (total P)} (m : GR.Metric g h)
    (Λ κ : Functions (total P)) (s : Matrix₂ (total P)) :
    Relative.Einstein (form (metric g)) (ricciForm g h) (traceOf g h) (scalars P Λ)
      (scalars P κ) (form (metric s)) ↔ FieldLaw g h Λ κ s := by
  rw [trace_entry m]
  constructor
  · intro e i j
    apply ev_ext
    intro A x
    have k := einstein_axes e i j x
    rw [ricci_entry, metric_basis, metric_basis, scalars_app, scalars_app, scalars_app,
      ← half_ev x] at k
    simp only [GR.einstein, map_add, map_mul, map_sub]
    exact k
  · intro f Y p v w A y
    rw [ricci_form laws, form_values, form_values, form_values]
    have k (i j : K) := congrArg (ev (p.app y)) (f i j)
    simp only [GR.einstein, map_add, map_mul, map_sub] at k
    have hh := half_ev (p.app y)
    change _ + (ev (p.app y) Λ - oneHalf A * ev (p.app y) _) * _ = ev (p.app y) κ * _
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination (Lorentz.components v y i * Lorentz.components w y j) * k i j +
      (Lorentz.components v y i * Lorentz.components w y j *
        ev (p.app y) (GR.trace h (Ric g h)) * ev (p.app y) (g i j)) * hh

theorem connection_forced {g h : Matrix₂ (total P)} (m : GR.Metric g h)
    {F : Hom (Whole P) ΓSpace} (linear : Jet.ConnectionLinear.valid F)
    (symm : Relative.Symmetric F) (par : Relative.IsParallel (form (metric g)) F) :
    F = connection g h := by
  obtain ⟨c,hc⟩ := coefficients_onto (coefficientsOf F)
  have e : F = extension (coefficients c) := by
    rw [hc]
    exact connection_linear linear
  subst e
  rw [(levi_civita m c).mp ⟨symm,par⟩, ← symbols_eq]

theorem solves_iff (laws : Jet.Certified) (Λ κ : Functions (total P)) (s g : Matrix₂ (total P))
    (u : K → Functions (total P)) :
    Relative.Solves (prescribed Λ κ s) (unknown g u) ↔
      (∀ i j, g i j = g j i) ∧
      (∀ x : Point (total P), GR.Synthetic.Signature fun ij => value x (g ij.1 ij.2)) ∧
      (∀ x : Point (total P), value x (∑ i, ∑ j, u i * u j * g i j) < 0) ∧
      ∃ h, GR.Metric g h ∧ FieldLaw g h Λ κ s := by
  rw [prescribed, unknown, solves_parts]
  constructor
  · rintro ⟨F,C,A,z,perfect,linear,symm,par,square,con,rai,frame,time,_,field⟩
    obtain ⟨h,m⟩ := (perfect_metric g).mp perfect
    have gamma := connection_forced m linear symm par
    rw [gamma] at square
    have curve := (measured_iff g h laws _).mp square
    rw [curve] at con
    have ric := (contracts_iff (traced g h laws).2 _).mp con
    rw [ric] at rai field
    have tr := (raises_iff (traced g h laws).1 (scalar_law laws m) _).mp rai
    rw [tr] at field
    rw [field_law laws m] at field
    refine ⟨m.symm, (frame_metric m.symm).mp frame, ?_, h, m, field⟩
    apply (strict_scalar _).mp
    rw [← norm_vector]
    exact time
  · rintro ⟨symm,frame,time,h,m,field⟩
    have lc := (levi_civita m (gamma g h)).mpr rfl
    rw [← symbols_eq] at lc
    have square := (measured_iff g h laws (riemann g h)).mpr rfl
    have con := (contracts_iff (traced g h laws).2 (ricciForm g h)).mpr rfl
    have rai := (raises_iff (traced g h laws).1 (scalar_law laws m) (traceOf g h)).mpr rfl
    have obs := (strict_scalar (∑ i, ∑ j, u i * u j * g i j)).mpr time
    rw [← norm_vector] at obs
    refine ⟨connection g h, riemann g h, ricciForm g h, traceOf g h,
      (perfect_metric g).mpr ⟨h,m⟩, (extended g h laws).1.1, lc.1, lc.2,
      square, con, rai, (frame_metric symm).mpr frame, obs, form_valid _, ?_⟩
    rw [field_law laws m]
    exact field

#print axioms prescribed_onto
#print axioms field_law
#print axioms connection_forced
#print axioms solves_iff
end
end ToposProof.Gravity.Families
