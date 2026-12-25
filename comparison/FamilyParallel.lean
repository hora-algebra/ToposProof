import comparison.FamilyFields
import comparison.MixedRead
import comparison.RelativeEquation

/-! Preservation of the metric under a vertical step is compatibility of the
connection coefficients with the four spacetime derivatives. The coefficient of
the infinitesimal is recovered by cancellation over all parameter changes. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul
noncomputable section

section algebra
variable {R : Type*} [CommRing R]

private theorem left_slot (g : K → K → R) (c : K → K → K → R) (u v w : K → R) :
    ∑ j, ∑ k, (∑ i, u i * ∑ l, v l * c i l j) * w k * g j k =
      ∑ i, u i * ∑ j, ∑ k, v j * w k * ∑ a, c i j a * g a k := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.mul_sum]
  congr 1
  simp only [Fin.sum_univ_four]
  ring

private theorem right_slot (g : K → K → R) (c : K → K → K → R) (u v w : K → R) :
    ∑ j, ∑ k, v j * (∑ i, u i * ∑ l, w l * c i l k) * g j k =
      ∑ i, u i * ∑ j, ∑ k, v j * w k * ∑ a, c i k a * g j a := by
  have move (j k : K) : v j * (∑ i, u i * ∑ l, w l * c i l k) * g j k =
      ∑ i, u i * (v j * (∑ l, w l * c i l k) * g j k) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [move]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.mul_sum]
  congr 1
  simp only [Fin.sum_univ_four]
  ring

/-- First-order change of a pairing when its coefficients and both arguments move. -/
theorem transported {d : R} (hd : d * d = 0) (g : K → K → R) (e c : K → K → K → R)
    (u v w : K → R) :
    GR.PerfectPairing.gram (fun j k => g j k + d * ∑ i, u i * e i j k)
        (fun j => v j - d * ∑ i, u i * ∑ l, v l * c i l j)
        (fun k => w k - d * ∑ i, u i * ∑ l, w l * c i l k) =
      GR.PerfectPairing.gram g v w + d * ∑ i, u i * ∑ j, ∑ k, v j * w k *
        (e i j k - ∑ a, (c i j a * g a k + c i k a * g j a)) := by
  have expand (a b x y z t : R) : (x - d * a) * (y - d * b) * (z + d * t) =
      x * y * z + d * (x * y * t - a * y * z - x * b * z) := by
    linear_combination (a * b * z - a * y * t - x * b * t + d * a * b * t) * hd
  have middle : ∑ j, ∑ k, v j * w k * ∑ i, u i * e i j k =
      ∑ i, u i * ∑ j, ∑ k, v j * w k * e i j k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  simp only [GR.PerfectPairing.gram, expand]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [middle, left_slot, right_slot]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem at_axes (i j k : K) (f : K → K → K → R) :
    (∑ a, (if i = a then 1 else 0) * ∑ b, ∑ c,
      (if j = b then 1 else 0) * (if k = c then 1 else 0) * f a b c) = f i j k := by
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
end algebra

variable {J : Type} [Fintype J] [DecidableEq J] {P : Domain J} {Y : Sheaf} {A : Stage}

/-- Coefficients of a connection, with direction, argument and output in order. -/
def coefficients (c : K → K → K → Functions (total P)) : Hom (Whole P) Cube :=
  tabulate fun i => tabulate fun j => tabulate fun a => scalars P (c a i j)

omit [DecidableEq J] in
theorem coefficients_entry (c : K → K → K → Functions (total P)) (i j a : K) :
    entry₃ (coefficients c) i j a = scalars P (c a i j) := by
  simp only [entry₃, coefficients, entry₂, Coordinates.entry]

omit [DecidableEq J] in
theorem coefficients_onto (C : Hom (Whole P) Cube) : ∃ c, coefficients c = C := by
  refine ⟨fun a i j => (scalars P).symm (entry₃ C i j a), ?_⟩
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  apply Coordinates.ext
  intro a
  exact (coefficients_entry _ i j a).trans ((scalars P).apply_symm_apply _)

theorem symbols_eq (g h : Matrix₂ (total P)) : symbols g h = coefficients (gamma g h) := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  apply Coordinates.ext
  intro a
  exact (symbols_entry g h a i j).trans (coefficients_entry _ i j a).symm

omit [DecidableEq J] in
theorem carried (c : K → K → K → Functions (total P)) (p : Hom Y (Whole P)) (u v : Hom Y V)
    (h : Hom Y delta) (x : Y.space.obj A) :
    Lorentz.components (Relative.carry (extension (coefficients c)) p u h v) x = fun j =>
      Lorentz.components v x j - inc.app (h.app x) *
        ∑ i, Lorentz.components u x i * ∑ l, Lorentz.components v x l *
          ev (p.app x) (c j i l) := by
  funext j
  unfold Lorentz.components Relative.carry Jet.carry
  rw [Coordinates.entry, Jet.extension_pull]
  change _ - _ * (Coordinates.read (call (call (extension _) u) v) j).app x = _
  rw [extension_apply]
  have e (i l : K) : (entry₃ ((coefficients c).comp p) i l j).app x = ev (p.app x) (c j i l) :=
    congrArg (fun f : Hom (Whole P) line => f.app (p.app x)) (coefficients_entry c i l j)
  simp only [e]

/-- The change of the pairing on a transported pair of vectors. -/
theorem moved_pairing (g : Matrix₂ (total P)) (c : K → K → K → Functions (total P))
    (p : Hom Y (Whole P)) (u v w : Hom Y V) (h : Hom Y delta) (x : Y.space.obj A) :
    (apply₂ ((form (metric g)).comp (Relative.step p u h))
      (Relative.carry (extension (coefficients c)) p u h v)
      (Relative.carry (extension (coefficients c)) p u h w)).app x =
    (apply₂ ((form (metric g)).comp p) v w).app x + inc.app (h.app x) *
      ∑ i, Lorentz.components u x i * ∑ j, ∑ k, Lorentz.components v x j *
        Lorentz.components w x k * ev (p.app x)
          (D i (g j k) - ∑ a, (c a i j * g a k + c a i k * g j a)) := by
  have sq : inc.app (h.app x) * inc.app (h.app x) = (0 : R.obj A) := Formal.square (h.app x)
  have before : entries ((metric g).comp p) x = fun j k => ev (p.app x) (g j k) :=
    funext fun j => funext fun k => metric_values g (p.app x) j k
  have after : entries ((metric g).comp (Relative.step p u h)) x = fun j k =>
      ev (p.app x) (g j k) + inc.app (h.app x) *
        ∑ i, Lorentz.components u x i * ev (p.app x) (D i (g j k)) :=
    funext fun j => funext fun k =>
      (metric_values g ((Relative.step p u h).app x) j k).trans (step_ev p u h (g j k) x)
  rw [Lorentz.form_pull, Lorentz.form_pull, Lorentz.form_gram, Lorentz.form_gram,
    before, after, carried, carried]
  refine (transported sq (fun j k => ev (p.app x) (g j k))
    (fun i j k => ev (p.app x) (D i (g j k))) (fun i j a => ev (p.app x) (c a i j))
    (Lorentz.components u x) (Lorentz.components v x) (Lorentz.components w x)).trans ?_
  simp only [map_sub, map_sum, map_add, map_mul]

theorem parallel_iff (g : Matrix₂ (total P)) (c : K → K → K → Functions (total P)) :
    Relative.IsParallel (form (metric g)) (extension (coefficients c)) ↔
      GR.Compatible D g c := by
  constructor
  · intro par i j k
    let b := D i (g j k) - ∑ a, (c a i j * g a k + c a i k * g j a)
    have null : scalars P b = zero.comp (E.bang (Whole P)) := by
      apply Scalar.cancel
      intro Y p h
      apply Morph.ext
      intro A x
      have e := congrArg (fun f : Hom Y line => f.app x)
        (par p (axis Y i) h (axis Y j) (axis Y k))
      rw [moved_pairing g c p (axis Y i) (axis Y j) (axis Y k) h x] at e
      have z := add_left_cancel (e.trans (add_zero _).symm)
      simp only [Lorentz.components, axis_entry] at z
      rw [at_axes i j k fun i j k => ev (p.app x)
        (D i (g j k) - ∑ a, (c a i j * g a k + c a i k * g j a))] at z
      exact z
    have origin : scalars P 0 = zero.comp (E.bang (Whole P)) :=
      Morph.ext fun A x => map_zero (ev x)
    have eq : b = 0 := (scalars P).injective (null.trans origin.symm)
    exact sub_eq_zero.mp eq
  · intro co Y p u h v w
    apply Morph.ext
    intro A x
    rw [moved_pairing g c p u v w h x]
    have zero (i j k : K) :
        D i (g j k) - ∑ a, (c a i j * g a k + c a i k * g j a) = 0 := sub_eq_zero.mpr (co i j k)
    simp only [zero, map_zero, mul_zero, Finset.sum_const_zero, add_zero]

omit [DecidableEq J] in
theorem symmetric_iff (c : K → K → K → Functions (total P)) :
    Relative.Symmetric (extension (coefficients c)) ↔ GR.TorsionFree c := by
  constructor
  · intro s a i j
    apply (scalars P).injective
    rw [← coefficients_entry, ← coefficients_entry]
    apply Morph.ext
    intro A x
    rw [← extension_basis, ← extension_basis]
    exact congrArg (fun v : Hom (Whole P) V => (Coordinates.read v a).app x)
      (s (E.ident _) (axis _ i) (axis _ j))
  · intro t Y p u v
    rw [Jet.extension_pull]
    apply Coordinates.ext
    intro a
    apply Morph.ext
    intro A x
    rw [apply₂, extension_apply, apply₂, extension_apply]
    have e (i l : K) : (entry₃ ((coefficients c).comp p) i l a).app x =
        (entry₃ ((coefficients c).comp p) l i a).app x := by
      have k : entry₃ (coefficients c) i l a = entry₃ (coefficients c) l i a := by
        rw [coefficients_entry, coefficients_entry, t a i l]
      exact congrArg (fun f : Hom (Whole P) line => f.app (p.app x)) k
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [e i j]
    ring

/-- The two internal laws select the coefficients ½ gᵏˡ(∂ᵢgⱼₗ + ∂ⱼgᵢₗ - ∂ₗgᵢⱼ). -/
theorem levi_civita {g h : Matrix₂ (total P)} (m : GR.Metric g h)
    (c : K → K → K → Functions (total P)) :
    Relative.Symmetric (extension (coefficients c)) ∧
      Relative.IsParallel (form (metric g)) (extension (coefficients c)) ↔ c = gamma g h := by
  rw [symmetric_iff, parallel_iff]
  have two : half P + half P = 1 := GR.Synthetic.half_add _
  constructor
  · rintro ⟨t,co⟩
    exact GR.christoffel_unique m two t co
  · rintro rfl
    exact ⟨GR.christoffel_torsionFree m D _, GR.christoffel_compatible m D two⟩

#print axioms parallel_iff
#print axioms levi_civita
end
end ToposProof.Gravity.Families
