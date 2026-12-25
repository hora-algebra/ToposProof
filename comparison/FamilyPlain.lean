import comparison.Fields
import comparison.Frame
import comparison.MetricEquiv

/-! Smooth functions on an open subset of any finite coordinate space, read as
scalars on the corresponding sheaf of plots. The index type is arbitrary, so
that parameters and spacetime coordinates can later share one open set. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Four Coordinates
noncomputable section

variable {L : Type} [Fintype L] {U : Domain L} {A : Stage}

abbrev Plain (U : Domain L) : Sheaf := ⟨chart U, chart_sheaf U⟩

def display (U : Domain L) : Functions U ≃ Hom (Plain U) line :=
  (scalarMaps (openSpace U)).trans (chartMaps U Line)

def atPlot (x : (Plain U).space.obj A) : Functions U →+* R.obj A where
  toFun f := (display U f).app x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The value of a smooth function at an ordinary point. -/
def value (x : Point U) : Functions U →+* ℝ :=
  (eval x).comp (smoothEquiv U).symm.toRingHom

theorem value_smooth (x : Point U) (f : Fn U) : value x (smoothEquiv U f) = eval x f :=
  congrArg (eval x) ((smoothEquiv U).symm_apply_apply f)

theorem value_ext {f g : Functions U} (e : ∀ x : Point U, value x f = value x g) : f = g :=
  (smoothEquiv U).symm.injective (GR.Smooth.ext e)

theorem act_congr {x y : L → A.ring} (hx : A.In U x) (hy : A.In U y) (e : x = y) (f : Fn U) :
    A.act hx f = A.act hy f := by
  subst e
  rfl

abbrev Matrix₂ (U : Domain L) := K → K → Functions U

/-- The matrix of scalars on the plots given by sixteen smooth functions. -/
def gram (g : Matrix₂ U) : Hom (Plain U) Four.Matrix :=
  tabulate fun i => tabulate fun j => display U (g i j)

theorem gram_entry (g : Matrix₂ U) (i j : K) : entry₂ (gram g) i j = display U (g i j) := by
  simp [entry₂, gram]

theorem gram_values (g : Matrix₂ U) (x : (Plain U).space.obj A) (i j : K) :
    entries (gram g) x i j = atPlot x (g i j) := by
  rw [entries, gram_entry]
  rfl

theorem gram_onto (H : Hom (Plain U) Four.Matrix) : ∃ h : Matrix₂ U, gram h = H := by
  refine ⟨fun i j => (display U).symm (entry₂ H i j), ?_⟩
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  exact (gram_entry _ i j).trans ((display U).apply_symm_apply _)

#print axioms value_ext
#print axioms gram_onto
end
end ToposProof.Gravity.Families
