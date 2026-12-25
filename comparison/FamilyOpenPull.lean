import comparison.FamilyDiffeo

/-! Smooth maps f of ℝ⁴ into itself, not necessarily invertible, acting on the
internal vector space V. A tangent vector a at x is carried to b when
f(x + d a) = f(x) + d b for all infinitesimal d at every stage. The resulting
pullback of a metric and an observer is given by the Jacobian formulas. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
open Base Model Four Coordinates Koszul
open scoped ContDiff
noncomputable section

variable {Y : Sheaf} {A : Stage}

/-- Evaluation of smooth functions at a generalized point of V. -/
def atV (z : V.space.obj A) : Fn whole →+* R.obj A :=
  (atPlot (place.app z)).comp (smoothEquiv whole).toRingHom

theorem onV_app (g : Fn whole) (z : V.space.obj A) : (onV g).app z = atV z g := rfl

theorem atV_sample (g : Fn whole) (z : V.space.obj A) (W : Test) (φ : Arrow A W.alg) :
    (atV z g).val W φ = W.alg.act ((place.app z).val W φ).property g := rfl

theorem atV_ext {f g : Fn whole} (h : ∀ (A : Stage) (z : V.space.obj A), atV z f = atV z g) :
    f = g := by
  apply (smoothEquiv whole).injective
  apply (display whole).injective
  have e : onV f = onV g := Morph.ext h
  have k := congrArg (fun q : Hom V line => q.comp unplace) e
  change (display whole _).comp (place.comp unplace) = (display whole _).comp (place.comp unplace)
    at k
  rw [place_unplace] at k
  exact k

/-- First-order expansion along a generalized infinitesimal step. -/
theorem taylor (x a : Hom Y V) (h : Hom Y delta) (g : Fn whole) (y : Y.space.obj A) :
    ((onV g).comp (Jet.advance x h a)).app y = ((onV g).comp x).app y +
      inc.app (h.app y) * ∑ i, (Coordinates.read a i).app y * ((onV (d i g)).comp x).app y := by
  apply Sample.ext
  intro W φ
  let z := (place.app (x.app y)).val W φ
  let w : K → W.alg.ring := fun i => ((Coordinates.read a i).app y).val W φ
  let t := (h.app y).val W φ
  have moved : ((place.app ((Jet.advance x h a).app y)).val W φ).val =
      fun l => z.val l + t.val * w l :=
    funext fun i => congrArg (fun r : R.obj A => r.val W φ) (advance_app x a h y i)
  have taylor := W.alg.taylor z.property t.val t.property w g
  change W.alg.act ((place.app ((Jet.advance x h a).app y)).val W φ).property g = _
  rw [act_congr _ (z.property.move t.property w) moved, taylor]
  change _ = Formal.read W φ (atV (x.app y) g + inc.app (h.app y) *
    ∑ i : K, (Coordinates.read a i).app y * atV (x.app y) (d i g))
  simp only [map_add, map_mul, map_sum]
  rfl

private theorem exchange {R : Type*} [AddCommMonoid R] (F : K → K → K → K → R) :
    ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
  have step (G : K → K → K → R) : ∑ a, ∑ b, ∑ i, G a b i = ∑ i, ∑ a, ∑ b, G a b i := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [step]
  exact Finset.sum_congr rfl fun i _ => step fun a b j => F a b i j

private theorem pairing_law {R : Type*} [CommRing R] (p q : K → R) (J G : K → K → R) :
    ∑ a, ∑ b, (∑ i, p i * J i a) * (∑ j, q j * J j b) * G a b =
      ∑ i, ∑ j, p i * q j * ∑ a, ∑ b, J i a * J j b * G a b := by
  simp only [Finset.sum_mul_sum]
  have e (a b : K) : (∑ i, ∑ j, p i * J i a * (q j * J j b)) * G a b =
      ∑ i, ∑ j, p i * q j * (J i a * J j b * G a b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [exchange]
  simp only [Finset.mul_sum]

section maps
variable (f : Label → Fn whole)

/-- The ordinary map with components f. -/
def mapOf : Map whole whole where
  fn v a := read (f a) v
  smooth := (contDiff_pi.mpr fun a => read_smooth (f a)).contDiffOn
  into _ _ := trivial

theorem mapOf_coord (a : Label) : (mapOf f).pullback (coord whole a) = f a :=
  GR.Smooth.ext fun x => (mapOf f).pull_apply (coord whole a) x

theorem mapOf_jac (a i : Label) : (mapOf f).jac a i = d i (f a) := by
  rw [Map.jac, mapOf_coord]

theorem read_mapOf (g : Fn whole) (v : Spacetime) :
    read ((mapOf f).pullback g) v = read g fun a => read (f a) v :=
  (mapOf f).pull_apply g (pt v)

/-- The map with components f as an endomorphism of V. -/
def eventsMap : Hom V V := tabulate fun a => onV (f a)

theorem eventsMap_read (z : V.space.obj A) (a : K) :
    Labels.coords (Y := line) ((eventsMap f).app z) a = atV z (f a) := by
  change (Coordinates.read (eventsMap f) a).app z = _
  rw [eventsMap, Coordinates.entry]
  rfl

theorem eventsMap_at (z : V.space.obj A) (g : Fn whole) :
    atV ((eventsMap f).app z) g = atV z ((mapOf f).pullback g) := by
  apply Sample.ext
  intro W φ
  let x := (place.app z).val W φ
  have e : (fun a => W.alg.act x.property ((mapOf f).pullback (coord whole a))) =
      ((place.app ((eventsMap f).app z)).val W φ).val := by
    funext a
    rw [mapOf_coord]
    exact (congrArg (fun r : R.obj A => r.val W φ) (eventsMap_read f z a)).symm
  rw [atV_sample, atV_sample, W.alg.subst x.property (mapOf f) (W.alg.maps x.property (mapOf f)) g]
  exact (act_congr _ _ e g).symm

def CarriesBy (x a b : Hom Y V) : Prop :=
  ∀ {Z : Sheaf} (s : Hom Z Y) (h : Hom Z delta),
    (eventsMap f).comp (Jet.advance (x.comp s) h (a.comp s)) =
      Jet.advance ((eventsMap f).comp (x.comp s)) h (b.comp s)

/-- The Jacobian matrix at x applied to a. -/
def carry (x a : Hom Y V) : Hom Y V :=
  tabulate fun j => ⟨fun y => ∑ i, (Coordinates.read a i).app y * atV (x.app y) (d i (f j)), by
    intro A B ψ y
    change subst ψ (∑ i, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    refine congrArg₂ (· * ·) ((Coordinates.read a i).natural ψ y) ?_
    exact ((onV (d i (f j))).comp x).natural ψ y⟩

theorem carry_read (x a : Hom Y V) (j : K) (y : Y.space.obj A) :
    (Coordinates.read (carry f x a) j).app y =
      ∑ i, (Coordinates.read a i).app y * atV (x.app y) (d i (f j)) := by
  rw [carry, Coordinates.entry]

theorem carries (x a : Hom Y V) : CarriesBy f x a (carry f x a) := by
  intro Z s h
  apply Morph.ext
  intro A z
  refine Labels.coords_ext (Y := line) fun j => ?_
  refine (eventsMap_read f _ j).trans ((taylor (x.comp s) (a.comp s) h (f j) z).trans ?_)
  refine Eq.trans ?_ (advance_app ((eventsMap f).comp (x.comp s)) ((carry f x a).comp s) h z j).symm
  refine congrArg₂ (· + ·) (eventsMap_read f _ j).symm (congrArg (_ * ·) ?_)
  exact (carry_read f x a j (s.app z)).symm

/-- Every tangent vector is carried to exactly one tangent vector. -/
theorem carries_iff (x a b : Hom Y V) : CarriesBy f x a b ↔ b = carry f x a := by
  constructor
  · intro m
    apply Coordinates.ext
    intro j
    let c : Hom Y line := plus.comp (E.pair (Coordinates.read b j)
      (negate.comp (Coordinates.read (carry f x a) j)))
    have null : c = zero.comp (E.bang Y) := by
      apply Scalar.cancel
      intro Z s h
      apply Morph.ext
      intro A z
      have e := (m s h).symm.trans (carries f x a s h)
      have k := congrArg (fun q : Hom Z V => Labels.coords (Y := line) (q.app z) j) e
      have q := add_left_cancel ((advance_app _ (b.comp s) h z j).symm.trans
        (k.trans (advance_app _ ((carry f x a).comp s) h z j)))
      change inc.app (h.app z) * ((Coordinates.read b j).app (s.app z) +
        -(Coordinates.read (carry f x a) j).app (s.app z)) = 0
      rw [mul_add, mul_neg]
      exact add_neg_eq_zero.mpr q
    apply Morph.ext
    intro A y
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg]
    exact congrArg (fun q : Hom Y line => q.app y) null
  · rintro rfl
    exact carries f x a

/-- The fields m' are the pullback of m along f: the pairing is evaluated on
carried vectors, and the observer of m' is carried to the observer of m. -/
def PullbackBy (m m' : Relative.Fields terminal) : Prop :=
  (∀ {Y : Sheaf} (x a a' b b' : Hom Y V), CarriesBy f x a a' → CarriesBy f x b b' →
    apply₂ ((form (Relative.matrix m')).comp (event x)) a b =
      apply₂ ((form (Relative.matrix m)).comp (event ((eventsMap f).comp x))) a' b') ∧
  ∀ {Y : Sheaf} (x : Hom Y V), CarriesBy f x ((Relative.velocity m').comp (event x))
    ((Relative.velocity m).comp (event ((eventsMap f).comp x)))

theorem ordinary_form (g : Label → Label → Fn whole) (u : Label → Fn whole) (x a b : Hom Y V)
    (y : Y.space.obj A) :
    (apply₂ ((form (Relative.matrix (ordinary g u))).comp (event x)) a b).app y =
      ∑ i, ∑ j, (Coordinates.read a i).app y * (Coordinates.read b j).app y *
        atV (x.app y) (g i j) := by
  rw [Lorentz.form_pull, Lorentz.form_gram]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact congrArg (fun q : Hom (Relative.World terminal) line => q.app ((event x).app y))
    (ordinary_entry g u i j)

theorem velocity_read (g : Label → Label → Fn whole) (u : Label → Fn whole) (x : Hom Y V) (i : K)
    (y : Y.space.obj A) :
    (Coordinates.read ((Relative.velocity (ordinary g u)).comp (event x)) i).app y =
      atV (x.app y) (u i) := by
  rw [ordinary_velocity, Coordinates.entry]
  rfl

variable (g g' : Label → Label → Fn whole) (u u' : Label → Fn whole)

/-- The Jacobian formulas in the ring of smooth functions. -/
theorem pullbackBy_ring : PullbackBy f (ordinary g u) (ordinary g' u') ↔
    (∀ i j, g' i j = ∑ a, ∑ b, d i (f a) * d j (f b) * (mapOf f).pullback (g a b)) ∧
    ∀ a, ∑ i, d i (f a) * u' i = (mapOf f).pullback (u a) := by
  have vectors : (∀ {Y : Sheaf} (x : Hom Y V),
      CarriesBy f x ((Relative.velocity (ordinary g' u')).comp (event x))
        ((Relative.velocity (ordinary g u)).comp (event ((eventsMap f).comp x)))) ↔
      ∀ a, ∑ i, d i (f a) * u' i = (mapOf f).pullback (u a) := by
    constructor
    · intro h a
      apply atV_ext
      intro A z
      have e := congrArg (fun q : Hom V V => (Coordinates.read q a).app z)
        ((carries_iff f _ _ _).mp (h (Morph.id V.space)))
      refine Eq.trans ?_ (e.symm.trans ((velocity_read g u _ a z).trans (eventsMap_at f z (u a))))
      refine Eq.trans ?_ (carry_read f (Morph.id V.space) _ a z).symm
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_comm]
      exact congrArg (· * _) (velocity_read g' u' (Morph.id V.space) i z).symm
    · intro h Y x
      apply (carries_iff f _ _ _).mpr
      apply Coordinates.ext
      intro a
      apply Morph.ext
      intro A y
      refine (velocity_read g u _ a y).trans ((eventsMap_at f (x.app y) (u a)).trans ?_)
      rw [← h a, carry_read, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_comm]
      exact congrArg (· * _) (velocity_read g' u' x i y).symm
  refine and_congr ?_ vectors
  constructor
  · intro h i j
    apply atV_ext
    intro A z
    have e := congrArg (fun q : Hom V line => q.app z) (h (Morph.id V.space) (axis V i) _
      (axis V j) _ (carries f _ _) (carries f _ _))
    have l := ordinary_form g' u' (Morph.id V.space) (axis V i) (axis V j) z
    have r := ordinary_form g u ((eventsMap f).comp (Morph.id V.space))
      (carry f (Morph.id V.space) (axis V i)) (carry f (Morph.id V.space) (axis V j)) z
    have k := l.symm.trans (e.trans r)
    simp only [carry_read, axis_entry, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at k
    refine Eq.trans ?_ (k.trans ?_)
    · rfl
    · rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul]
      exact congrArg (_ * ·) (eventsMap_at f z (g a b))
  · intro h Y x a a' b b' ha hb
    obtain rfl := (carries_iff f _ _ _).mp ha
    obtain rfl := (carries_iff f _ _ _).mp hb
    apply Morph.ext
    intro A y
    rw [ordinary_form, ordinary_form]
    simp only [carry_read]
    have k (a b : K) : atV (((eventsMap f).comp x).app y) (g a b) =
        atV (x.app y) ((mapOf f).pullback (g a b)) := eventsMap_at f (x.app y) (g a b)
    simp only [k, h, map_sum, map_mul]
    exact (pairing_law _ _ (fun i a => atV (x.app y) (d i (f a))) _).symm

/-- The internal pullback is given by the usual Jacobian formulas, without
any assumption on f beyond smoothness. -/
theorem pullbackBy_iff : PullbackBy f (ordinary g u) (ordinary g' u') ↔
    (∀ i j v, read (g' i j) v = ∑ a, ∑ b, partialD i (read (f a)) v *
      partialD j (read (f b)) v * read (g a b) (fun c => read (f c) v)) ∧
    ∀ a v, ∑ i, partialD i (read (f a)) v * read (u' i) v =
      read (u a) (fun c => read (f c) v) := by
  rw [pullbackBy_ring]
  refine and_congr (forall_congr' fun i => forall_congr' fun j => ?_)
    (forall_congr' fun a => ?_)
  · rw [← read_injective.eq_iff, funext_iff]
    refine forall_congr' fun v => ?_
    simp only [map_sum, map_mul, read_d, Finset.sum_apply, Pi.mul_apply, read_mapOf]
  · rw [← read_injective.eq_iff, funext_iff]
    refine forall_congr' fun v => ?_
    simp only [map_sum, map_mul, read_d, Finset.sum_apply, Pi.mul_apply, read_mapOf]
end maps

section changes
variable (φ : Change)

/-- The components of an invertible change of coordinates. -/
abbrev Change.components (a : Label) : Fn whole := Families.lift (φ.map a) (φ.smooth a)

theorem eventsMap_change : eventsMap φ.components = φ.onEvents := rfl

theorem carriesBy_change (x a b : Hom Y V) :
    CarriesBy φ.components x a b ↔ φ.Carries x a b := Iff.rfl

theorem pullbackBy_change (m m' : Relative.Fields terminal) :
    PullbackBy φ.components m m' ↔ φ.Pullback m m' := Iff.rfl
end changes

#print axioms taylor
#print axioms carries_iff
#print axioms pullbackBy_ring
#print axioms pullbackBy_iff
end
end ToposProof.Gravity.Families
