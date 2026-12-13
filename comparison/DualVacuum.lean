import comparison.DiskPoints

/-! Two arrows into the object of solutions agree on every global point.
Their first coefficients separate even their metrics. -/
namespace ToposProof.Gravity.Dilation
open GR.Synthetic GR.Synthetic.Formal Base Model Four Koszul Coordinates
noncomputable section
variable {X Y : Sheaf}

abbrev SpaceOfSolutions := ChartProblem.Sol Flat.settings
abbrev dataOf := ChartProblem.projection Flat.settings
abbrev fieldsOf := ChartProblem.pair Flat.settings
abbrev vacuum (X : Sheaf) := Flat.vacuumData (ops I) X
abbrev config (d : Hom X delta) :=
  Flat.configuration (M := model I) (metric d) (velocity d)

def Realizes (d : Hom X delta) (z : Hom X SpaceOfSolutions) : Prop :=
  E.comp z dataOf = vacuum X ∧ E.comp z fieldsOf = config d

theorem solution (c : Law I Jet.CoordinateSystem.goal) (f : Law I Flat.goal)
    (d : Hom X delta) :
    ∃ z : Hom X SpaceOfSolutions, Realizes d z ∧
      ∀ w : Hom X SpaceOfSolutions, Realizes d w → w = z := by
  have h := Flat.solves _ _ c f (lorentz d) (timelike d)
  obtain ⟨z,h₁,h₂,h₃⟩ := (ChartProblem.represents _ _ _).mp h
  exact ⟨z, ⟨h₁,h₂⟩, fun w hw => h₃ w hw.1 hw.2⟩


abbrev MetricMaps := functions V Four.Matrix

def tensor (z : Hom X SpaceOfSolutions) : Hom X MetricMaps :=
  (E.fst MetricMaps (functions V V)).comp (E.comp z fieldsOf)

def spatial (z : Hom X SpaceOfSolutions) : Hom X line :=
  entry₂ (call (tensor z) (axis X 0)) 1 1

theorem spatial_natural (z : Hom X SpaceOfSolutions) (s : Hom Y X) :
    spatial (E.comp s z) = E.comp s (spatial z) := rfl

variable {z : Hom X SpaceOfSolutions} {d : Hom X delta}

theorem field (h : Realizes d z) :
    tensor z = Flat.constant (C := E) V (metric d) := by
  rw [tensor, h.2]
  rfl

theorem value (h : Realizes d z) (a : Hom X V) :
    call (tensor z) a = metric d := by
  rw [field h]
  change Base.ap (E := E) (E.comp (E.ident X) (E.curry (E.comp (E.fst X V) (metric d)))) a = _
  rw [curry_apply, ← assoc, pair_fst, id_comp]

theorem readout (h : Realizes d z) {A : Stage} (x : X.space.obj A) :
    (spatial z).app x = 1 + inc.app (d.app x) := by
  rw [spatial, value h]
  change entries (metric d) x 1 1 = _
  rw [metric, coefficients, up_at]
  simp [diagonal, Lorentz.sign]

theorem recover {z' : Hom delta SpaceOfSolutions} (h : Realizes (E.ident delta) z') :
    Mono (E := E) (spatial z') := by
  intro U a b eq
  apply Morph.ext
  intro A x
  apply inc_injective
  have k := congrArg (fun m : Hom U line => m.app x) eq
  change (spatial z').app (a.app x) = (spatial z').app (b.app x) at k
  rw [readout h, readout h] at k
  exact add_left_cancel k

theorem change_metric (s : Hom Y X) :
    E.comp s (metric d) = metric (E.comp s d) := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  apply Morph.ext
  intro A x
  change entries (metric d) (s.app x) i j = entries (metric (E.comp s d)) x i j
  rw [metric, metric, coefficients, coefficients, up_at, up_at]
  rfl

theorem change_velocity (s : Hom Y X) :
    E.comp s (velocity d) = velocity (E.comp s d) := by
  apply Coordinates.ext
  intro j
  apply Morph.ext
  intro A x
  change Lorentz.values (axesAt d) (s.app x) 0 j =
    Lorentz.values (axesAt (E.comp s d)) x 0 j
  rw [axesAt, axesAt, basis, basis, stretch_at, stretch_at]
  rfl

theorem Realizes.change (h : Realizes d z) (s : Hom Y X) :
    Realizes (E.comp s d) (E.comp s z) := by
  constructor
  · rw [assoc, h.1]
    rfl
  · rw [assoc, h.2, config, Flat.configuration_pull, change_metric, change_velocity]

theorem Realizes.unique {w : Hom X SpaceOfSolutions} (h : Realizes d z) (k : Realizes d w) :
    z = w :=
  Family.ext (ChartProblem.problem Flat.settings) (h.1.trans k.1.symm) (h.2.trans k.2.symm)

theorem monic {z : Hom delta SpaceOfSolutions} (h : Realizes (E.ident delta) z) :
    Mono (E := E) z := by
  intro U a b eq
  apply recover h
  rw [← spatial_natural, ← spatial_natural, eq]

variable {z₁ z₀ : Hom delta SpaceOfSolutions}

theorem same_points (h : Realizes (E.ident delta) z₁) (k : Realizes (origin delta) z₀)
    (p : Hom terminal delta) : E.comp p z₁ = E.comp p z₀ :=
  (h.change p).unique (by
    have eq : E.comp p (E.ident delta) = E.comp p (origin delta) :=
      (ordinary _).trans (ordinary _).symm
    rw [eq]
    exact k.change p)

theorem constant_solution (k : Realizes (origin delta) z₀) :
    ∃ u : Hom terminal SpaceOfSolutions, z₀ = E.comp (E.bang delta) u :=
  ⟨E.comp (origin terminal) z₀, k.unique ((k.change (origin terminal)).change (E.bang delta))⟩

theorem separate (h : Realizes (E.ident delta) z₁) (k : Realizes (origin delta) z₀) :
    firstCoeff (spatial z₁) = 1 ∧ firstCoeff (spatial z₀) = 0 ∧
    tensor z₁ ≠ tensor z₀ ∧ z₁ ≠ z₀ := by
  obtain ⟨a,b⟩ := slope (spatial z₁) (spatial z₀) (fun A x =>
    ⟨readout h x, by rw [readout k, zero_at, add_zero]⟩)
  have ne : tensor z₁ ≠ tensor z₀ := by
    intro eq
    unfold spatial at a b
    rw [eq, b] at a
    exact zero_ne_one a
  exact ⟨a,b,ne, fun e => ne (congrArg tensor e)⟩

#print axioms Realizes.change
#print axioms monic
#print axioms same_points
#print axioms constant_solution
#print axioms separate
end
end ToposProof.Gravity.Dilation
