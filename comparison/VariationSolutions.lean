import comparison.VariationGeometry
import comparison.VariationSignature
import comparison.VariationCurve
import comparison.FamilyCovariance

/-! Relative solutions over the first-order disk D. A metric on D × ℝ⁴ is a
pair g + ε h and an observer is a pair u + ε w. The prescribed fields
Λ + ε Λ', κ + ε κ' and S + ε S' may all vary. The relative Einstein equation
holds exactly when (g, u) is an ordinary solution for (Λ, κ, S) and h is a
symmetric solution of the linearized equation at g. The variation w is free,
because the timelike condition is open. No quotient by changes of
coordinates is taken. -/
namespace ToposProof.Gravity.Relative.First
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
open Base Model Four Coordinates Koszul Chart
open TrivSqZeroExt
open Families (Label Spacetime)
open scoped DualNumber ContDiff
noncomputable section

section transport
variable {A B : Type*} [CommRing A] [CommRing B] {δ : K → A → A} {d : K → B → B}
  (f : A →+* B) (c : ∀ i x, f (δ i x) = d i (f x)) (inj : Function.Injective f)

include inj in
theorem metric_map {g H : K → K → A} :
    GR.Metric (fun i j => f (g i j)) (fun i j => f (H i j)) ↔ GR.Metric g H := by
  refine ⟨fun m => ⟨fun i j => inj (m.symm i j), fun i j => inj (m.invSymm i j), fun i j => ?_⟩,
    fun m => GR.PerfectPairing.map m f⟩
  apply inj
  rw [map_sum, apply_ite f, map_one, map_zero]
  simp only [map_mul]
  exact m.inv i j

include c inj in
theorem field_map (g H S : K → K → A) (half Λ κ : A) :
    GR.Field (fun i j => f (g i j)) (fun i j => f (H i j))
      (Linear.ricciOf d (fun i j => f (g i j)) (fun i j => f (H i j)) (f half))
      (fun i j => f (S i j)) (f half) (f Λ) (f κ) ↔
    GR.Field g H (Linear.ricciOf δ g H half) S half Λ κ := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Linear.map_einstein f c, ← map_mul, inj.eq_iff]

theorem map_inverseVar (H h : K → K → A) (i j : K) : f (Linear.inverseVar H h i j) =
    Linear.inverseVar (fun i j => f (H i j)) (fun i j => f (h i j)) i j := by
  simp only [Linear.inverseVar, map_neg, map_sum, map_mul]

include c in
theorem map_symbolVar (g H h : K → K → A) (half : A) (a i j : K) :
    f (Linear.symbolVar δ g H h half a i j) = Linear.symbolVar d (fun i j => f (g i j))
      (fun i j => f (H i j)) (fun i j => f (h i j)) (f half) a i j := by
  simp only [Linear.symbolVar, map_sum, map_add, map_sub, map_mul, map_inverseVar, c]

include c in
theorem map_christoffel (g H : K → K → A) (half : A) (a i j : K) :
    f (GR.christoffel δ g H half a i j) = GR.christoffel d (fun i j => f (g i j))
      (fun i j => f (H i j)) (f half) a i j := by
  simp only [GR.christoffel, map_sum, map_add, map_sub, map_mul, c]

include c in
theorem map_ricciOf (g H : K → K → A) (half : A) (i j : K) :
    f (Linear.ricciOf δ g H half i j) = Linear.ricciOf d (fun i j => f (g i j))
      (fun i j => f (H i j)) (f half) i j := by
  simp only [Linear.ricciOf, GR.ricci, GR.curvature, map_sum, map_add, map_sub, map_mul,
    map_christoffel f c, c]

include c in
theorem map_ricciVar (g H h : K → K → A) (half : A) (i j : K) :
    f (Linear.ricciVar δ g H h half i j) = Linear.ricciVar d (fun i j => f (g i j))
      (fun i j => f (H i j)) (fun i j => f (h i j)) (f half) i j := by
  simp only [Linear.ricciVar, GR.ricci, Linear.curvatureVar, map_sum, map_add, map_sub, map_mul,
    map_christoffel f c, map_symbolVar f c, c]

include c inj in
theorem linearized_map (g H h S S' : K → K → A) (half Λ Λ' κ κ' : A) :
    Linear.LinearizedField d (fun i j => f (g i j)) (fun i j => f (H i j)) (fun i j => f (h i j))
      (f half) (f Λ) (f Λ') (f κ) (f κ') (fun i j => f (S i j)) (fun i j => f (S' i j)) ↔
    Linear.LinearizedField δ g H h half Λ Λ' κ κ' S S' := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← inj.eq_iff]
  simp only [Linear.scalarVar, GR.trace, map_add, map_sub, map_mul, map_sum,
    map_inverseVar, map_ricciOf f c, map_ricciVar f c]

/-- A field equation with an unknown inverse is invariant under ring isomorphisms. -/
theorem solvable_map (e : A ≃+* B) (c : ∀ i x, e (δ i x) = d i (e x))
    {g S : K → K → A} {half Λ κ : A} {g' S' : K → K → B} {half' : B}
    (hg : g' = fun i j => e (g i j)) (hS : S' = fun i j => e (S i j)) (hh : half' = e half) :
    (∃ H, GR.Metric g' H ∧
      GR.Field g' H (Linear.ricciOf d g' H half') S' half' (e Λ) (e κ)) ↔
    ∃ H, GR.Metric g H ∧ GR.Field g H (Linear.ricciOf δ g H half) S half Λ κ := by
  subst hg hS hh
  constructor
  · rintro ⟨H, m, k⟩
    obtain ⟨M, rfl⟩ : ∃ M : K → K → A, H = fun i j => e (M i j) :=
      ⟨fun i j => e.symm (H i j), funext fun i => funext fun j => (e.apply_symm_apply _).symm⟩
    exact ⟨M, (metric_map e.toRingHom e.injective).mp m,
      (field_map e.toRingHom c e.injective _ _ _ _ _ _).mp k⟩
  · rintro ⟨M, m, k⟩
    exact ⟨fun i j => e (M i j), (metric_map e.toRingHom e.injective).mpr m,
      (field_map e.toRingHom c e.injective _ _ _ _ _ _).mpr k⟩

end transport

/-- The prescribed fields Λ + ε Λ', κ + ε κ' and S + ε S' on D × V. -/
def dataOver (Λ Λ' κ κ' : Smooth) (S S' : K → K → Smooth) : Data delta :=
  E.pair (dual (couple Λ Λ')) (E.pair (dual (couple κ κ'))
    (Coordinates.form (tableOf fun i j => dual (couple (S i j) (S' i j)))))

/-- The metric g + ε h and the observer u + ε w on D × V. -/
def fieldsOver (g h : K → K → Smooth) (u w : K → Smooth) : Fields delta :=
  E.pair (varied g h) (moving u w)

theorem varied_entry (g h : K → K → Smooth) :
    entry₂ (varied g h) = fun i j => dual (couple (g i j) (h i j)) :=
  funext fun i => funext fun j => tableOf_entry (fun i j => dual (couple (g i j) (h i j))) i j

/-- The first comparison, in the ring of smooth functions on ℝ⁴. -/
theorem solves_dual (laws : Jet.Certified) (Λ Λ' κ κ' : Smooth) (S S' g h : K → K → Smooth)
    (u w : K → Smooth) :
    Solves (dataOver Λ Λ' κ κ' S S') (fieldsOver g h u w) ↔
      (∃ H, GR.Metric g H ∧ (∀ i j, h i j = h j i) ∧
        GR.Field g H (Linear.ricciOf diff g H (chartHalf whole)) S (chartHalf whole) Λ κ ∧
        Linear.LinearizedField diff g H h (chartHalf whole) Λ Λ' κ κ' S S') ∧
      Cubical.LorentzChart g ∧
      ∀ x : GR.Smooth.Point whole, Cubical.sample x (∑ i, ∑ j, u i * u j * g i j) < 0 := by
  have source : matrixOf (Coordinates.form (tableOf fun i j =>
      dual (couple (S i j) (S' i j)))) = fun i j => dual (couple (S i j) (S' i j)) :=
    funext fun i => funext fun j => table_basis _ i j
  have equation := solvable_map (δ := GR.Variation.prolong diff) (d := slopes.d) dual
    (fun i z => (slopes_dual i z).symm) (Λ := couple Λ Λ') (κ := couple κ κ')
    (varied_entry g h) source dual_half.symm
  rw [solves_table slopes laws]
  refine (and_congr equation (and_congr Iff.rfl (and_congr observer_dual Iff.rfl))).trans ?_
  rw [← Linear.dual_field_iff]
  refine and_congr_right fun ⟨M, m, _⟩ => ?_
  obtain ⟨base, symm, _⟩ := Linear.metric_dual m
  refine (and_congr (lorentz_dual base.symm symm) Iff.rfl).trans ?_
  exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, Families.form_valid _⟩⟩

section ordinary

/-- A smooth function of the chart as an ordinary function on ℝ⁴. -/
def plain : Smooth →+* (Spacetime → ℝ) :=
  Families.read.comp (smoothEquiv whole).symm.toRingHom

theorem plain_at (f : Smooth) (v : Spacetime) : plain f v = Cubical.sample ⟨v, trivial⟩ f := rfl

theorem plain_injective : Function.Injective plain :=
  Families.read_injective.comp (smoothEquiv whole).symm.injective

theorem plain_smooth (f : Smooth) : ContDiff ℝ ∞ (plain f) := Families.read_smooth _

/-- Every smooth function on ℝ⁴ occurs. -/
def smoothOf (f : Spacetime → ℝ) (h : ContDiff ℝ ∞ f) : Smooth :=
  smoothEquiv whole (Families.lift f h)

theorem plain_of (f : Spacetime → ℝ) (h : ContDiff ℝ ∞ f) : plain (smoothOf f h) = f :=
  (congrArg Families.read ((smoothEquiv whole).symm_apply_apply _)).trans
    (Families.read_lift f h)

theorem plain_diff (i : K) (f : Smooth) :
    plain (diff i f) = Families.partialD i (plain f) := by
  obtain ⟨F, rfl⟩ := (smoothEquiv whole).surjective f
  have e (G : Fn whole) : plain (smoothEquiv whole G) = Families.read G :=
    congrArg Families.read ((smoothEquiv whole).symm_apply_apply G)
  rw [diff_eq, e, e]
  exact Families.read_d i F

theorem plain_half : plain (chartHalf whole) = fun _ => 1/2 := by
  have two : plain (chartHalf whole) + plain (chartHalf whole) = 1 := by
    rw [← map_add, show chartHalf whole + chartHalf whole = 1 from GR.Synthetic.half_add _,
      map_one]
  funext v
  have e := congrFun two v
  change plain (chartHalf whole) v + plain (chartHalf whole) v = 1 at e
  linarith

theorem plain_inverse {g H : K → K → Smooth} (m : GR.Metric g H) :
    (fun i j => plain (H i j)) = Families.inverse fun i j => plain (g i j) :=
  funext fun i => funext fun j =>
    Families.read_inverse (GR.PerfectPairing.map m (smoothEquiv whole).symm.toRingHom) i j

theorem metric_exists {g : K → K → Smooth} (symm : ∀ i j, g i j = g j i)
    (sig : Cubical.LorentzChart g) : ∃ H, GR.Metric g H := by
  obtain ⟨H, m⟩ := Families.metric_of_lorentz (g := fun i j => (smoothEquiv whole).symm (g i j))
    (fun i j => congrArg _ (symm i j)) (fun v => sig ⟨v, trivial⟩)
  have k := GR.PerfectPairing.map m (smoothEquiv whole).toRingHom
  refine ⟨fun i j => smoothEquiv whole (H i j), ?_⟩
  have e : g = fun i j => smoothEquiv whole ((smoothEquiv whole).symm (g i j)) :=
    funext fun i => funext fun j => ((smoothEquiv whole).apply_symm_apply _).symm
  rw [e]
  exact k

/-- The background part is the ordinary solution predicate. -/
theorem background_iff (Λ κ : Smooth) (S g : K → K → Smooth) (u : K → Smooth) :
    Families.Solves (plain Λ) (plain κ) (fun i j => plain (S i j)) (fun i j => plain (g i j))
      (fun i => plain (u i)) ↔
    (∃ H, GR.Metric g H ∧
      GR.Field g H (Linear.ricciOf diff g H (chartHalf whole)) S (chartHalf whole) Λ κ) ∧
      Cubical.LorentzChart g ∧
      ∀ x : GR.Smooth.Point whole, Cubical.sample x (∑ i, ∑ j, u i * u j * g i j) < 0 := by
  have equation {H : K → K → Smooth} (m : GR.Metric g H) :
      GR.Field g H (Linear.ricciOf diff g H (chartHalf whole)) S (chartHalf whole) Λ κ ↔
      ∀ i j v, Families.ricci (fun i j => plain (g i j)) i j v +
        (plain Λ v - 1/2 * Families.scalar (fun i j => plain (g i j)) v) * plain (g i j) v =
          plain κ v * plain (S i j) v := by
    rw [← field_map plain plain_diff plain_injective, plain_inverse m, plain_half]
    exact forall_congr' fun i => forall_congr' fun j => funext_iff
  have norm (v : Spacetime) : Cubical.sample ⟨v, trivial⟩ (∑ i, ∑ j, u i * u j * g i j) =
      ∑ i, ∑ j, plain (u i) v * plain (u j) v * plain (g i j) v := by
    simp only [map_sum, map_mul, plain_at]
  constructor
  · intro s
    have sig : Cubical.LorentzChart g := fun x => s.lorentz x.val
    obtain ⟨H, m⟩ := metric_exists (fun i j => plain_injective (funext (s.symm i j))) sig
    exact ⟨⟨H, m, (equation m).mpr s.einstein⟩, sig,
      fun x => (norm x.val).trans_lt (s.timelike x.val)⟩
  · rintro ⟨⟨H, m, e⟩, sig, t⟩
    exact ⟨fun i j v => congrFun (congrArg plain (m.symm i j)) v, fun v => sig ⟨v, trivial⟩,
      fun v => (norm v).symm.trans_lt (t ⟨v, trivial⟩), (equation m).mp e⟩

end ordinary

abbrev SmoothFunction := {f : Spacetime → ℝ // ContDiff ℝ ∞ f}

/-- Prescribed fields on ℝ⁴ together with their first variations. All three
fields may vary. -/
structure Prescribed where
  Λ : SmoothFunction
  Λ' : SmoothFunction
  κ : SmoothFunction
  κ' : SmoothFunction
  S : Label → Label → SmoothFunction
  S' : Label → Label → SmoothFunction

/-- A metric g and its variation h, an observer u and its variation w. -/
structure Perturbed where
  g : Label → Label → SmoothFunction
  h : Label → Label → SmoothFunction
  u : Label → SmoothFunction
  w : Label → SmoothFunction

/-- (g, u) solves the Einstein equation for (Λ, κ, S), and the symmetric
tensor h solves the equation linearized at g. The inverse of g, the
derivatives and all index sums are the ordinary ones on ℝ⁴. -/
structure FirstVariation (D : Prescribed) (q : Perturbed) : Prop where
  background : Families.Solves D.Λ.val D.κ.val (fun i j => (D.S i j).val)
    (fun i j => (q.g i j).val) (fun i => (q.u i).val)
  symm : ∀ i j v, (q.h i j).val v = (q.h j i).val v
  linear : Linear.LinearizedField Families.partialD (fun i j => (q.g i j).val)
    (Families.inverse fun i j => (q.g i j).val) (fun i j => (q.h i j).val) (fun _ => 1/2)
    D.Λ.val D.Λ'.val D.κ.val D.κ'.val (fun i j => (D.S i j).val) (fun i j => (D.S' i j).val)

/-- The smooth functions on ℝ⁴ are the scalars of the chart. -/
def plainEquiv : Smooth ≃ SmoothFunction where
  toFun f := ⟨plain f, plain_smooth f⟩
  invFun f := smoothOf f.val f.property
  left_inv _ := plain_injective (plain_of _ _)
  right_inv f := Subtype.ext (plain_of f.val f.property)

/-- The data over D × V with the given coefficients. -/
def Prescribed.over (D : Prescribed) : Data delta :=
  dataOver (plainEquiv.symm D.Λ) (plainEquiv.symm D.Λ') (plainEquiv.symm D.κ)
    (plainEquiv.symm D.κ') (fun i j => plainEquiv.symm (D.S i j))
    (fun i j => plainEquiv.symm (D.S' i j))

/-- The metric g + ε h and the observer u + ε w. -/
def Perturbed.over (q : Perturbed) : Fields delta :=
  fieldsOver (fun i j => plainEquiv.symm (q.g i j)) (fun i j => plainEquiv.symm (q.h i j))
    (fun i => plainEquiv.symm (q.u i)) (fun i => plainEquiv.symm (q.w i))

/-- The same conditions in the ring of smooth functions. -/
theorem smooth_iff (D : Prescribed) (q : Perturbed) :
    ((∃ H, GR.Metric (fun i j => plainEquiv.symm (q.g i j)) H ∧
        (∀ i j, plainEquiv.symm (q.h i j) = plainEquiv.symm (q.h j i)) ∧
        GR.Field (fun i j => plainEquiv.symm (q.g i j)) H
          (Linear.ricciOf diff (fun i j => plainEquiv.symm (q.g i j)) H (chartHalf whole))
          (fun i j => plainEquiv.symm (D.S i j)) (chartHalf whole) (plainEquiv.symm D.Λ)
          (plainEquiv.symm D.κ) ∧
        Linear.LinearizedField diff (fun i j => plainEquiv.symm (q.g i j)) H
          (fun i j => plainEquiv.symm (q.h i j)) (chartHalf whole) (plainEquiv.symm D.Λ)
          (plainEquiv.symm D.Λ') (plainEquiv.symm D.κ) (plainEquiv.symm D.κ')
          (fun i j => plainEquiv.symm (D.S i j)) (fun i j => plainEquiv.symm (D.S' i j))) ∧
      Cubical.LorentzChart (fun i j => plainEquiv.symm (q.g i j)) ∧
      ∀ x : GR.Smooth.Point whole, Cubical.sample x (∑ i, ∑ j, plainEquiv.symm (q.u i) *
        plainEquiv.symm (q.u j) * plainEquiv.symm (q.g i j)) < 0) ↔ FirstVariation D q := by
  have val (f : SmoothFunction) : plain (plainEquiv.symm f) = f.val := plain_of f.val f.property
  have back := background_iff (plainEquiv.symm D.Λ) (plainEquiv.symm D.κ)
    (fun i j => plainEquiv.symm (D.S i j)) (fun i j => plainEquiv.symm (q.g i j))
    (fun i => plainEquiv.symm (q.u i))
  simp only [val] at back
  have linear {H : K → K → Smooth} (m : GR.Metric (fun i j => plainEquiv.symm (q.g i j)) H) :
      Linear.LinearizedField diff (fun i j => plainEquiv.symm (q.g i j)) H
        (fun i j => plainEquiv.symm (q.h i j)) (chartHalf whole) (plainEquiv.symm D.Λ)
        (plainEquiv.symm D.Λ') (plainEquiv.symm D.κ) (plainEquiv.symm D.κ')
        (fun i j => plainEquiv.symm (D.S i j)) (fun i j => plainEquiv.symm (D.S' i j)) ↔
      Linear.LinearizedField Families.partialD (fun i j => (q.g i j).val)
        (Families.inverse fun i j => (q.g i j).val) (fun i j => (q.h i j).val) (fun _ => 1/2)
        D.Λ.val D.Λ'.val D.κ.val D.κ'.val (fun i j => (D.S i j).val)
        (fun i j => (D.S' i j).val) := by
    rw [← linearized_map plain plain_diff plain_injective, plain_inverse m, plain_half]
    simp only [val]
  constructor
  · rintro ⟨⟨H, m, s, e, l⟩, sig, t⟩
    refine ⟨back.mpr ⟨⟨H, m, e⟩, sig, t⟩, fun i j v => ?_, (linear m).mp l⟩
    exact congrFun (congrArg Subtype.val (plainEquiv.symm.injective (s i j))) v
  · rintro ⟨b, s, l⟩
    obtain ⟨⟨H, m, e⟩, sig, t⟩ := back.mp b
    exact ⟨⟨H, m, fun i j => congrArg _ (Subtype.ext (funext (s i j))), e, (linear m).mpr l⟩,
      sig, t⟩

/-- Relative solutions over D are ordinary solutions together with a
solution of the linearized equation, in both directions. -/
theorem first_variation (laws : Jet.Certified) (D : Prescribed) (q : Perturbed) :
    Solves D.over q.over ↔ FirstVariation D q :=
  (solves_dual laws _ _ _ _ _ _ _ _ _ _).trans (smooth_iff D q)

/-- Every metric matrix and vector field on D × V is of the form g + ε h, u + ε w. -/
def components : Perturbed ≃ Fields delta where
  toFun := Perturbed.over
  invFun m := {
    g := fun i j => plainEquiv (dual.symm (entry₂ (matrix m) i j)).fst
    h := fun i j => plainEquiv (dual.symm (entry₂ (matrix m) i j)).snd
    u := fun i => plainEquiv (dual.symm (Coordinates.read (velocity m) i)).fst
    w := fun i => plainEquiv (dual.symm (Coordinates.read (velocity m) i)).snd }
  left_inv q := by
    have a (i j : K) : dual.symm (entry₂ (matrix q.over) i j) =
        couple (plainEquiv.symm (q.g i j)) (plainEquiv.symm (q.h i j)) := by
      rw [show matrix q.over = varied _ _ from rfl, varied_entry]
      exact dual.symm_apply_apply _
    have b (i : K) : dual.symm (Coordinates.read (velocity q.over) i) =
        couple (plainEquiv.symm (q.u i)) (plainEquiv.symm (q.w i)) := by
      rw [show velocity q.over = moving _ _ from rfl, moving_eq, Coordinates.entry]
      exact dual.symm_apply_apply _
    simp only [a, b]
    refine congr (congr (congr (congrArg Perturbed.mk ?_) ?_) ?_) ?_
    · exact funext fun i => funext fun j => plainEquiv.apply_symm_apply _
    · exact funext fun i => funext fun j => plainEquiv.apply_symm_apply _
    · exact funext fun i => plainEquiv.apply_symm_apply _
    · exact funext fun i => plainEquiv.apply_symm_apply _
  right_inv m := by
    have a : varied (fun i j => (dual.symm (entry₂ (matrix m) i j)).fst)
        (fun i j => (dual.symm (entry₂ (matrix m) i j)).snd) = matrix m := by
      refine Eq.trans ?_ (tableOf_read (matrix m))
      exact congrArg tableOf (funext fun i => funext fun j => dual.apply_symm_apply _)
    have b : moving (fun i => (dual.symm (Coordinates.read (velocity m) i)).fst)
        (fun i => (dual.symm (Coordinates.read (velocity m) i)).snd) = velocity m := by
      apply Coordinates.ext
      intro i
      rw [moving_eq, Coordinates.entry]
      exact dual.apply_symm_apply _
    simp only [Perturbed.over, Equiv.symm_apply_apply]
    unfold fieldsOver
    rw [a, b]
    rfl

/-- Relative solutions over D are the first variations of solutions. -/
def solutions (laws : Jet.Certified) (D : Prescribed) :
    {q : Perturbed // FirstVariation D q} ≃ Solutions D.over :=
  components.subtypeEquiv fun q => (first_variation laws D q).symm

/-- The arrow D → Data with the given coefficients. -/
def Prescribed.arrow (D : Prescribed) : Given delta :=
  Gravity.Relative.bundle (model I) prescribed D.over

theorem Prescribed.arrow_data (D : Prescribed) : dataOn D.arrow = D.over :=
  Tuple.display_collect (model I) vec prescribed D.over

/-- Arrows from D to the object of solutions over the prescribed data are the
first variations of solutions. -/
def arrows (checked : Checked) (laws : Jet.Certified) (D : Prescribed) :
    Arrows D.arrow ≃ {q : Perturbed // FirstVariation D q} :=
  (Relative.equivalence checked D.arrow).trans
    ((Equiv.subtypeEquivRight fun m => by rw [D.arrow_data]).trans (solutions laws D).symm)

/-- The fields carried by the arrow of a variation are g + ε h and u + ε w. -/
theorem arrows_value (checked : Checked) (laws : Jet.Certified) (D : Prescribed)
    (q : {q : Perturbed // FirstVariation D q}) :
    value D.arrow ((arrows checked laws D).symm q) = q.val.over :=
  congrArg Subtype.val ((Relative.equivalence checked D.arrow).apply_symm_apply _)

/-- A solution forces the prescribed source to be bilinear, so its data are
given by coefficients. -/
theorem data_onto (laws : Jet.Certified) {p : Data delta} {m : Fields delta}
    (s : Solves p m) : ∃ D : Prescribed, D.over = p := by
  obtain ⟨-, -, -, b⟩ := (solves_table slopes laws p m).mp s
  let c (f : Hom (World delta) line) := dual.symm f
  refine ⟨⟨plainEquiv (c (cosmological p)).fst, plainEquiv (c (cosmological p)).snd,
    plainEquiv (c (coupling p)).fst, plainEquiv (c (coupling p)).snd,
    fun i j => plainEquiv (c (matrixOf (source p) i j)).fst,
    fun i j => plainEquiv (c (matrixOf (source p) i j)).snd⟩, ?_⟩
  simp only [Prescribed.over, Equiv.symm_apply_apply]
  have back (f : Hom (World delta) line) : dual (couple (c f).fst (c f).snd) = f :=
    dual.apply_symm_apply f
  unfold dataOver
  simp only [back]
  have e : Coordinates.form (tableOf (matrixOf (source p))) = source p :=
    (Families.form_linear b).symm
  exact congrArg (fun T => E.pair (cosmological p) (E.pair (coupling p) T)) e

/-- The linearized equation at each point of ℝ⁴, with the variations of the
Ricci tensor and of scalar curvature given by the coordinate formulas. -/
theorem linear_at (D : Prescribed) (q : Perturbed) (s : FirstVariation D q) (i j : Label)
    (v : Spacetime) :
    let g := fun i j => (q.g i j).val
    let h := fun i j => (q.h i j).val
    Linear.ricciVar Families.partialD g (Families.inverse g) h (fun _ => 1/2) i j v +
      (D.Λ.val v - 1/2 * Families.scalar g v) * h i j v +
      (D.Λ'.val v - 1/2 * Linear.scalarVar Families.partialD g (Families.inverse g) h
        (fun _ => 1/2) v) * g i j v =
      D.κ.val v * (D.S' i j).val v + D.κ'.val v * (D.S i j).val v :=
  congrFun (s.linear i j) v

def zeroFunction : SmoothFunction := ⟨0, contDiff_const⟩

/-- Vacuum data with a cosmological term, all of them fixed. -/
def vacuumData (Λ : SmoothFunction) : Prescribed :=
  ⟨Λ, zeroFunction, zeroFunction, zeroFunction, fun _ _ => zeroFunction, fun _ _ => zeroFunction⟩

/-- With the data held fixed in vacuum the equation for h is homogeneous. -/
theorem vacuum_variation (Λ : SmoothFunction) (q : Perturbed) :
    FirstVariation (vacuumData Λ) q ↔
      let g := fun i j => (q.g i j).val
      let h := fun i j => (q.h i j).val
      Families.Solves Λ.val 0 (fun _ _ => 0) g (fun i => (q.u i).val) ∧
      (∀ i j v, h i j v = h j i v) ∧
      ∀ i j v, Linear.ricciVar Families.partialD g (Families.inverse g) h (fun _ => 1/2) i j v +
        (Λ.val v - 1/2 * Families.scalar g v) * h i j v -
        1/2 * Linear.scalarVar Families.partialD g (Families.inverse g) h
          (fun _ => 1/2) v * g i j v = 0 := by
  constructor
  · intro s
    refine ⟨s.background, s.symm, fun i j v => ?_⟩
    have e := linear_at _ q s i j v
    change _ + (Λ.val v - _) * _ + (0 - _) * _ = 0 * 0 + 0 * 0 at e
    linear_combination e
  · rintro ⟨b, s, l⟩
    refine ⟨b, s, fun i j => funext fun v => ?_⟩
    have e := l i j v
    change _ + (Λ.val v - 1/2 * Families.scalar (fun i j => (q.g i j).val) v) * _ +
      (0 - 1/2 * _) * _ = 0 * 0 + 0 * 0
    linear_combination e

/-- The variation of the observer is unconstrained. -/
theorem observer_free (D : Prescribed) (q : Perturbed) (w : Label → SmoothFunction) :
    FirstVariation D { q with w := w } ↔ FirstVariation D q :=
  ⟨fun s => ⟨s.background, s.symm, s.linear⟩, fun s => ⟨s.background, s.symm, s.linear⟩⟩

theorem dual_point (t : Hom terminal delta) (z : Smooth[ε]) :
    (dual z).comp (lift (E := E) t V) = (dual (inl z.fst)).comp (lift (E := E) t V) := by
  apply Morph.ext
  intro A p
  change (dual z).app (t.app p.1, p.2) = (dual (inl z.fst)).app (t.app p.1, p.2)
  rw [dual_app, dual_app, Dilation.ordinary t, Dilation.zero_at, zero_mul, zero_mul, fst_inl]

/-- At an ordinary point of the disk only (g, u) remains. -/
theorem ordinary_forgets (t : Hom terminal delta) (q r : Perturbed) (hg : q.g = r.g)
    (hu : q.u = r.u) : along t q.over = along t r.over := by
  have a (g h k : K → K → Smooth) : (varied g h).comp (lift (E := E) t V) =
      (varied g k).comp (lift (E := E) t V) := by
    apply Coordinates.ext
    intro i
    apply Coordinates.ext
    intro j
    change (entry₂ (varied g h) i j).comp _ = (entry₂ (varied g k) i j).comp _
    rw [varied_entry, varied_entry, dual_point, dual_point t (couple _ (k i j))]
    rfl
  have b (u w k : K → Smooth) : (moving u w).comp (lift (E := E) t V) =
      (moving u k).comp (lift (E := E) t V) := by
    apply Coordinates.ext
    intro i
    change (Coordinates.read (moving u w) i).comp _ = (Coordinates.read (moving u k) i).comp _
    rw [moving_eq, moving_eq, Coordinates.entry, Coordinates.entry, dual_point,
      dual_point t (couple _ (k i))]
    rfl
  unfold Perturbed.over
  rw [hg, hu]
  exact congrArg₂ (fun m v => E.pair m v) (a _ _ _) (b _ _ _)

#print axioms data_onto
#print axioms vacuum_variation
#print axioms ordinary_forgets
#print axioms solves_dual
#print axioms first_variation
#print axioms components
#print axioms arrows
#print axioms arrows_value
end
end ToposProof.Gravity.Relative.First
