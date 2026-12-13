import comparison.Perfect

/-! The internal perfect-metric hypothesis is equivalent to existence of a
smooth inverse on a chart. The reverse direction uses uniqueness and
descent, followed by the full equivalence for scalar maps on a chart. -/
namespace ToposProof.Gravity
open GR.Synthetic GR.Synthetic.Formal Four Labels
noncomputable section

namespace Coordinates
variable {X : Sheaf} {A : Stage}

def entries (g : Hom X Four.Matrix) (x : X.space.obj A) (i j : K) :=
  (entry₂ g i j).app x

theorem to_metric {g h : Hom X Four.Matrix} (symm : Symmetric g) (inv : Inverse g h)
    (x : X.space.obj A) : GR.Metric (entries g x) (entries h x) where
  symm i j := congrArg (fun v : Hom X line => v.app x) (symm i j)
  invSymm i j := congrArg (fun v : Hom X line => v.app x) (((inverse_iff g h).mp inv).1 i j)
  inv i j := by
    have e : call (mul g) (call (mul h) (axis X j)) = axis X j :=
      ((inverse_iff g h).mp inv).2.1 (E.ident X) (axis X j)
    have eq := congrArg (fun v : Hom X V => (read v i).app x) e
    change (read (call (mul g) (call (mul h) (axis X j))) i).app x =
      (read (axis X j) i).app x at eq
    rw [mul_apply, axis_entry] at eq
    simp only [mul_basis, eq_comm (a := j) (b := i)] at eq
    exact eq

theorem from_metric {g h : Hom X Four.Matrix}
    (m : ∀ (A : Stage) (x : X.space.obj A), GR.Metric (entries g x) (entries h x)) :
    Symmetric g ∧ Inverse g h := by
  refine ⟨fun i j => Morph.ext fun A x => (m A x).symm i j, (inverse_iff g h).mpr ?_⟩
  refine ⟨fun i j => Morph.ext fun A x => (m A x).invSymm i j, ?_, ?_⟩
  · intro Y s v
    apply Coordinates.ext
    intro k
    apply Morph.ext
    intro A x
    simp only [mul_apply]
    exact GR.lower_raise (m A (s.app x)) (fun i => (read v i).app x) k
  · intro Y s v
    apply Coordinates.ext
    intro k
    apply Morph.ext
    intro A x
    simp only [mul_apply]
    exact GR.raise_lower (m A (s.app x)) (fun i => (read v i).app x) k

end Coordinates
namespace Chart
open GR.Smooth Coordinates
variable {U : Domain K}

theorem gram_onto (H : Hom (Region U) Four.Matrix) :
    ∃ h : Array₂ U, gram h = H := by
  refine ⟨fun i j => (display U).symm (entry₂ H i j), ?_⟩
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  exact (gram_entry _ i j).trans ((display U).apply_symm_apply _)

theorem gram_values {A : Stage} (g : Array₂ U) (x : (Region U).space.obj A) (i j : K) :
    entries (gram g) x i j = atPlot x (g i j) := by
  rw [entries, gram_entry]
  rfl

theorem inverse_gram (g h : Array₂ U) :
    Symmetric (gram g) ∧ Inverse (gram g) (gram h) ↔ GR.Metric g h := by
  constructor
  · rintro ⟨symm,inv⟩
    have m {A : Stage} (x : (Region U).space.obj A) := to_metric symm inv x
    refine ⟨?_,?_,?_⟩
    · intro i j
      apply (display U).injective
      rw [← gram_entry, ← gram_entry, symm i j]
    · intro i j
      apply (display U).injective
      rw [← gram_entry, ← gram_entry, ((inverse_iff _ _).mp inv).1 i j]
    · intro i j
      apply (display U).injective
      apply Morph.ext
      intro A x
      change atPlot x _ = atPlot x _
      rw [map_sum, apply_ite (atPlot x), map_one, map_zero]
      simp only [map_mul]
      simpa only [gram_values] using (m x).inv i j
  · intro m
    apply from_metric
    intro A x
    have n := GR.PerfectPairing.map m (atPlot x)
    rw [show entries (gram g) x = fun i j => atPlot x (g i j) from
      funext fun i => funext (gram_values g x i),
      show entries (gram h) x = fun i j => atPlot x (h i j) from
      funext fun i => funext (gram_values h x i)]
    exact n

theorem perfect_chart (g : Array₂ U) :
    Perfect (gram g) ↔ ∃ h : Array₂ U, GR.Metric g h := by
  rw [perfect_iff]
  constructor
  · rintro ⟨symm, H, inv⟩
    obtain ⟨h,rfl⟩ := gram_onto H
    exact ⟨h,(inverse_gram g h).mp ⟨symm,inv⟩⟩
  · rintro ⟨h,m⟩
    obtain ⟨symm,inv⟩ := (inverse_gram g h).mpr m
    exact ⟨symm, gram h, inv⟩

#print axioms inverse_gram
#print axioms perfect_chart
end Chart
end
end ToposProof.Gravity
