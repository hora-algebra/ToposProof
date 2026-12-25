import comparison.VariationRead
import comparison.SignTest
import metatheory.Readback

/-! The two causal clauses on D × V. A Lorentz frame of the undisturbed
metric extends to first order, by one step of orthonormalization. Hence
for symmetric variations the frame clause constrains the undisturbed
metric alone. A strict sign is read on real reductions, where ε vanishes,
so the observer clause constrains neither variation. -/
namespace ToposProof.Gravity.Lorentz
open GR.Synthetic GR.PerfectPairing
noncomputable section
variable {A : Type*} [CommRing A]

private theorem gram_split (g : Array A) (r : A) (v w p q : Four → A) :
    gram g (fun k => v k - r * p k) (fun k => w k - r * q k) =
      gram g v w - r * gram g p w - r * gram g v q + r * r * gram g p q := by
  simp only [gram, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem gram_left (g e : Array A) (b w : Four → A) :
    gram g (fun k => ∑ l, b l * e l k) w = ∑ l, b l * gram g (e l) w := by
  simp only [gram, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem gram_right (g e : Array A) (b v : Four → A) :
    gram g v (fun k => ∑ l, b l * e l k) = ∑ l, b l * gram g v (e l) := by
  simp only [gram, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem gram_flip {h : Array A} (symm : ∀ i j, h i j = h j i) (v w : Four → A) :
    gram h v w = gram h w v := by
  unfold gram
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [symm j i]
    ring

/-- The first-order correction of a frame e under the variation t h. -/
def correct (h e : Array A) (t c : A) : Array A :=
  fun i k => e i k - c * t * ∑ l, (sign A l * gram h (e i) (e l)) * e l k

/-- A frame for g gives a frame for g + t h when t² = 0. -/
theorem corrected {g h e : Array A} {t c : A} (nil : t * t = 0) (two : c + c = 1)
    (symm : ∀ i j, h i j = h j i) (f : Frame g e) :
    Frame (fun i j => g i j + t * h i j) (correct h e t c) := by
  intro i j
  let p : Four → Four → A := fun i k => ∑ l, (sign A l * gram h (e i) (e l)) * e l k
  have add (v w : Four → A) : gram (fun i j => g i j + t * h i j) v w =
      gram g v w + t * gram h v w := by
    simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have left : gram g (p i) (e j) = gram h (e i) (e j) := by
    unfold p
    rw [gram_left]
    simp only [f _ _, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_right_comm, sign_sq, one_mul]
  have right : gram g (e i) (p j) = gram h (e i) (e j) := by
    unfold p
    rw [gram_right]
    simp only [f _ _, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_right_comm, sign_sq, one_mul, gram_flip symm]
  have rows (i : Four) : correct h e t c i = fun k => e i k - c * t * p i k := rfl
  rw [rows, rows, add, gram_split, gram_split, left, right, f i j]
  linear_combination (-t * gram h (e i) (e j)) * two +
    (c * c * gram g (p i) (p j) - c * gram h (p i) (e j) - c * gram h (e i) (p j) +
      c * c * t * gram h (p i) (p j)) * nil

end
end ToposProof.Gravity.Lorentz

namespace ToposProof.Gravity.Relative.First
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
open Base Model Four Coordinates Koszul Chart
open TrivSqZeroExt
open scoped DualNumber
noncomputable section

variable {X Y : Sheaf}

/-- The matrix with the given scalar fields as entries. -/
abbrev table (a : Lorentz.Array (Hom X line)) : Hom X Four.Matrix :=
  tabulate fun i => tabulate fun j => a i j

theorem table_values (a : Lorentz.Array (Hom X line)) {A : Stage} (x : X.space.obj A) :
    Coordinates.entries (table a) x = Lorentz.map (evalAt x) a := by
  funext i j
  change (Coordinates.read (Coordinates.read (table a) i) j).app x = _
  rw [entry, entry]
  rfl

theorem table_pull (a : Lorentz.Array (Hom X line)) (s : Hom Y X) :
    (table a).comp s = table (Lorentz.map (restrictBy s) a) := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  rw [← read_reindex, ← read_reindex, entry, entry, entry, entry]
  rfl

/-- The frame clause for given vectors is sixteen equations of scalar fields. -/
theorem valid_table (a e : Lorentz.Array (Hom X line)) :
    Lorentz.Valid (Coordinates.form (table a)) (Coordinates.read (table e)) ↔ Lorentz.Frame a e := by
  rw [Lorentz.at_stages]
  change (∀ A (x : X.space.obj A),
    Lorentz.Frame (Coordinates.entries (table a) x) (Coordinates.entries (table e) x)) ↔ _
  simp only [table_values]
  constructor
  · intro h i j
    apply scalar_ext
    intro A x
    rw [Lorentz.map_gram, apply_ite (evalAt x), Lorentz.map_sign, map_zero]
    exact h A x i j
  · exact fun h A x => h.map (evalAt x)

theorem table_onto (e : K → Hom X V) :
    Coordinates.read (table fun i j => Coordinates.read (e i) j) = e := by
  funext i
  rw [entry]
  exact Coordinates.ext fun j => entry _ j

theorem formEnv_pull (q : Hom X Form₂) (s : Hom Y X) :
    (Lorentz.formEnv q).pull s = Lorentz.formEnv (q.comp s) := by
  apply Env.ext
  intro t v
  cases v <;> rfl

theorem frame_pull {q : Hom X Form₂} (h : Lorentz.HasFrame q) (s : Hom Y X) :
    Lorentz.HasFrame (q.comp s) := by
  have k := Base.pull h s
  rw [Model.reindex, formEnv_pull] at k
  exact k

/-- The frame clause descends along covers. -/
theorem frame_descends {q : Hom X Form₂} (s : Hom Y X) (cover : E.Epi s)
    (h : Lorentz.HasFrame (q.comp s)) : Lorentz.HasFrame q := by
  unfold Lorentz.HasFrame at h
  rw [← formEnv_pull] at h
  have k := (Model.reindex (M := model I) Conditions.lorentz (Lorentz.formEnv q) s).symm
  apply cover
  rw [comp_true]
  exact k.symm.trans h

/-- Internal existence of a frame is existence of a frame over a cover. -/
theorem frame_cover {q : Hom X Form₂} (h : Lorentz.HasFrame q) :
    ∃ (Y : Sheaf) (s : Hom Y X) (_ : E.Epi s) (e : K → Hom Y V),
      Lorentz.Valid (q.comp s) e := by
  unfold Lorentz.HasFrame at h
  rw [Lorentz.binders] at h
  obtain ⟨A, i, hi, a, h₁⟩ := local_at.mp h
  obtain ⟨B, j, hj, b, h₂⟩ := local_at.mp h₁
  obtain ⟨C, k, hk, c, h₃⟩ := local_at.mp h₂
  obtain ⟨Y, l, hl, d, h₄⟩ := local_at.mp h₃
  refine ⟨Y, i.comp (j.comp (k.comp l)), ?_,
    ![a.comp (j.comp (k.comp l)), b.comp (k.comp l), c.comp l, d], ?_⟩
  · intro Z u v e
    exact hi _ _ (hj _ _ (hk _ _ (hl _ _ e)))
  · unfold Lorentz.Valid
    refine Eq.mp (congrArg (fun ρ => Holds (eval Conditions.frame ρ)) ?_) h₄
    apply Env.ext
    intro t v
    repeat' first | cases ‹Var _ _› | rfl

/-- The dual number a + ε b. -/
def couple (a b : Smooth) : Smooth[ε] := (a, b)

theorem couple_fst (a b : Smooth) : (couple a b).fst = a := rfl

variable (g h : K → K → Smooth)

/-- The metric matrix g + ε h. -/
def varied : Hom (World delta) Four.Matrix :=
  tabulate fun i => tabulate fun j => dual (g i j, h i j)

theorem varied_table : varied g h = table fun i j => dual (couple (g i j) (h i j)) := rfl

theorem varied_origin : ((varied g h).comp zeroSection).comp ofChart = gram g := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  rw [← read_reindex, ← read_reindex, ← read_reindex, ← read_reindex]
  rw [varied_table, entry, entry, dual_zero, couple_fst]
  change (display whole (g i j)).comp (toChart.comp ofChart) = entry₂ (gram g) i j
  rw [to_of, gram_entry]
  rfl

theorem gram_along : (gram g).comp (toChart.comp (E.snd delta V)) =
    table (Lorentz.map field g) :=
  table_pull (fun i j => display whole (g i j)) _

variable {g h}

/-- For symmetric g and h the frame clause on D × V says that the undisturbed
metric is Lorentzian. -/
theorem lorentz_dual (gs : ∀ i j, g i j = g j i) (hs : ∀ i j, h i j = h j i) :
    Lorentz.HasFrame (Coordinates.form (varied g h)) ↔ Cubical.LorentzChart g := by
  rw [← Lorentz.frame_iff gs]
  constructor
  · intro f
    have k := frame_pull (frame_pull f zeroSection) ofChart
    rwa [Lorentz.form_pull, Lorentz.form_pull, varied_origin] at k
  · intro f
    have k := frame_pull f (toChart.comp (E.snd delta V))
    rw [Lorentz.form_pull, gram_along] at k
    obtain ⟨Y, s, cover, e, valid⟩ := frame_cover k
    apply frame_descends s cover
    rw [Lorentz.form_pull, table_pull, ← table_onto e, valid_table] at valid
    let ρ := restrictBy s
    have nil : ρ eps * ρ eps = 0 := by rw [← map_mul, eps_square, map_zero]
    have better := Lorentz.corrected (h := Lorentz.map ρ (Lorentz.map field h)) nil (half_twice Y)
      (fun i j => congrArg (fun a => ρ (field a)) (hs i j)) valid
    have same : (varied g h).comp s = table (fun i j =>
        Lorentz.map ρ (Lorentz.map field g) i j +
          ρ eps * Lorentz.map ρ (Lorentz.map field h) i j) :=
      table_pull (fun i j => dual (g i j, h i j)) s
    rw [Lorentz.form_pull, same]
    exact Lorentz.has_frame ((valid_table _ _).mpr better)

/-- The strict sign of a field on D × V is the sign of its value at ε = 0. -/
theorem strict_dual (z : Smooth[ε]) :
    Order.Strict (dual z) ↔ ∀ x : GR.Smooth.Point whole, Cubical.sample x z.fst < 0 := by
  rw [Order.reductions]
  constructor
  · intro neg x
    let c := genericSection whole
    have k := neg _ ((Dilation.origin V).app (ofChart.app c), ofChart.app c)
      (basic whole) (Arrow.id _) x
    rw [dual_observe, to_of_app] at k
    exact k
  · intro neg A p T φ x
    rw [dual_observe]
    exact (Patch.reductions (fun _ : Unit => z.fst) (fun f => f () < 0)).mp neg T.alg
      ((toChart.app p.2).val T φ) (value T.shape x) (value_face _ _)

variable (g h)
variable (u w : K → Smooth)

/-- The vector field u + ε w. -/
def moving : Hom (World delta) V := tabulate fun i => dual (u i, w i)

theorem moving_eq : moving u w = tabulate fun i => dual (couple (u i) (w i)) := rfl

theorem square_length : apply₂ (Coordinates.form (varied g h)) (moving u w) (moving u w) =
    dual (∑ i, ∑ j, couple (u i) (w i) * couple (u j) (w j) * couple (g i j) (h i j)) := by
  apply scalar_ext
  intro A x
  let f := (evalAt x).comp dual.toRingHom
  have a : Coordinates.entries (varied g h) x = Lorentz.map f fun i j => couple (g i j) (h i j) :=
    table_values _ x
  have b : Lorentz.components (moving u w) x = f ∘ fun i => couple (u i) (w i) := by
    funext i
    unfold Lorentz.components
    rw [moving_eq, entry]
    rfl
  refine (Lorentz.form_gram _ _ _ x).trans ?_
  rw [a, b]
  exact (Lorentz.map_gram f _ _ _).symm

variable {g h u w}

/-- The observer clause on D × V says that the undisturbed observer is
timelike for the undisturbed metric. Neither h nor w is constrained. -/
theorem observer_dual :
    Order.Strict (apply₂ (Coordinates.form (varied g h)) (moving u w) (moving u w)) ↔
      ∀ x : GR.Smooth.Point whole,
        Cubical.sample x (∑ i, ∑ j, u i * u j * g i j) < 0 := by
  rw [square_length, strict_dual]
  simp only [fst_sum, fst_mul, couple_fst]

#print axioms Lorentz.corrected
#print axioms frame_cover
#print axioms frame_descends
#print axioms lorentz_dual
#print axioms strict_dual
#print axioms observer_dual
end
end ToposProof.Gravity.Relative.First
