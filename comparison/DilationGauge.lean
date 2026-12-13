import comparison.DualVacuum

/-! The two vacuum metrics differ before passage to coordinates modulo
isometry. This parameter-dependent linear change carries the observer too.
Its base value is the identity. -/
namespace ToposProof.Gravity.Dilation
open GR.Synthetic GR.Synthetic.Formal Base Model Four Koszul Coordinates Lorentz
noncomputable section
variable {X Y : Sheaf} {A : Stage}

def scale (a : Hom X line) (v : Hom X V) : Hom X V :=
  tabulate fun i => times.comp (E.pair a (Coordinates.read v i))

def move (v : Hom X V) (a : Hom X line) (w : Hom X V) : Hom X V :=
  tabulate fun i => plus.comp (E.pair (Coordinates.read v i)
    (Coordinates.read (scale a w) i))

theorem scale_entry (a : Hom X line) (v : Hom X V) (i : K) (x : X.space.obj A) :
    components (scale a v) x i = a.app x * components v x i := by
  rw [components, scale, entry]
  rfl

theorem move_entry (v : Hom X V) (a : Hom X line) (w : Hom X V) (i : K)
    (x : X.space.obj A) :
    components (move v a w) x i = components v x i + a.app x * components w x i := by
  rw [components, move, entry]
  exact congrArg (components v x i + ·) (scale_entry a w i x)

theorem vector_ext {v w : Hom X V}
    (h : ∀ (B : Stage) (x : X.space.obj B) (i : K), components v x i = components w x i) :
    v = w := Coordinates.ext fun i => Morph.ext fun B x => h B x i

theorem scale_pull (a : Hom X line) (v : Hom X V) (s : Hom Y X) :
    E.comp s (scale a v) = scale (E.comp s a) (E.comp s v) := by
  apply vector_ext
  intro B x i
  change components (scale a v) (s.app x) i = _
  rw [scale_entry, scale_entry]
  rfl

theorem scale_linear (a : Hom X line) (v : Hom X V) (t : Hom X line) (w : Hom X V) :
    scale a (move v t w) = move (scale a v) t (scale a w) := by
  apply vector_ext
  intro B x i
  simp only [scale_entry, move_entry]
  ring

def grow (d : Hom X delta) : Hom X line :=
  plus.comp (E.pair (unit.comp (E.bang X))
    (times.comp (E.pair (half.comp (E.bang X)) (inc.comp d))))

theorem reciprocal (d : Hom X delta) (x : X.space.obj A) :
    (grow d).app x * (stretch d).app x = 1 := by
  rw [stretch_at]
  apply unit_factor (half.app ((E.bang X).app x) * inc.app (d.app x))
  rw [mul_mul_mul_comm, square, mul_zero]

theorem twice (a b : Hom X line)
    (h : ∀ B (x : X.space.obj B), a.app x * b.app x = 1) (v : Hom X V) :
    scale a (scale b v) = v := by
  apply vector_ext
  intro B x i
  rw [scale_entry, scale_entry, ← mul_assoc, h, one_mul]

theorem inverse_changes (d : Hom X delta) (v : Hom X V) :
    scale (grow d) (scale (stretch d) v) = v ∧ scale (stretch d) (scale (grow d) v) = v :=
  ⟨twice _ _ (fun _ => reciprocal d) v, twice _ _ (fun _ x =>
    (mul_comm _ _).trans (reciprocal d x)) v⟩

variable (d : Hom X delta)

theorem ordinary_change (v : Hom X V) : scale (stretch (origin X)) v = v := by
  apply vector_ext
  intro B x i
  rw [scale_entry, stretch_at, zero_at, mul_zero, sub_zero, one_mul]

theorem observer_change :
    scale (stretch d) (velocity (origin X)) = velocity d := by
  apply vector_ext
  intro B x i
  rw [scale_entry]
  change _ * values (axesAt (origin X)) x 0 i = values (axesAt d) x 0 i
  rw [axesAt, axesAt, basis, basis, stretch_at (origin X), zero_at, mul_zero, sub_zero]
  simp only [scaled]
  split <;> simp

theorem metric_change (v w : Hom X V) :
    apply₂ (form (metric d)) (scale (stretch d) v) (scale (stretch d) w) =
      apply₂ (form (metric (origin X))) v w := by
  apply Morph.ext
  intro A x
  rw [form_gram, form_gram, metric, metric, coefficients, coefficients,
    up_at, up_at, zero_at, add_zero]
  have h : (1 + inc.app (d.app x)) * (stretch d).app x * (stretch d).app x = 1 := by
    rw [stretch_at]
    exact rescale _ _ (square (d.app x)) (real_halves _)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [scale_entry, scale_entry, diagonal, diagonal]
  split
  · generalize (stretch d).app x = b at *
    calc
      _ = (1 + inc.app (d.app x)) * b * b *
            (components v x i * components w x j * sign (R.obj A) i) := by ring
      _ = _ := by rw [h, one_mul, one_mul]
  · simp

theorem differential (v w : Hom X V) (ε : Hom X delta) :
    scale (stretch d) (move v (inc.comp ε) w) =
      move (scale (stretch d) v) (inc.comp ε) (scale (stretch d) w) :=
  scale_linear _ _ _ _

def totalChange (a : Hom X line) : Hom (pairSheaf X V) (pairSheaf X V) :=
  E.pair (E.fst X V) (scale (E.comp (E.fst X V) a) (E.snd X V))

theorem evaluate (a : Hom X line) (s : Hom Y X) (v : Hom Y V) :
    E.comp (E.pair s v) (totalChange a) = E.pair s (scale (E.comp s a) v) := by
  rw [totalChange, comp_pair, pair_fst, scale_pull, ← assoc, pair_fst, pair_snd]

theorem invertible :
    E.comp (totalChange (stretch d)) (totalChange (grow d)) = E.ident (pairSheaf X V) ∧
    E.comp (totalChange (grow d)) (totalChange (stretch d)) = E.ident (pairSheaf X V) := by
  have h := inverse_changes (E.comp (E.fst X V) d) (E.snd X V)
  constructor
  · unfold totalChange
    change E.comp (E.pair _ _) (totalChange (grow d)) = _
    rw [evaluate]
    exact congrArg (E.pair (E.fst X V)) h.1
  · change E.comp (E.pair _ _) (totalChange (stretch d)) = _
    rw [evaluate]
    exact congrArg (E.pair (E.fst X V)) h.2

def observerAt (z : Hom X SpaceOfSolutions) (p : Hom X V) : Hom X V :=
  call ((E.snd MetricMaps (functions V V)).comp (E.comp z fieldsOf)) p

theorem observer_value {d : Hom X delta} {z : Hom X SpaceOfSolutions}
    (h : Realizes d z) (p : Hom X V) :
    observerAt z p = velocity d := by
  rw [observerAt, h.2]
  change Base.ap (E := E) (E.comp (E.ident X) (E.curry (E.comp (E.fst X V) (velocity d)))) p = _
  rw [curry_apply, ← assoc, pair_fst, id_comp]

/-- A linear change in the spacetime variable over X. The metric and
observer equations are tested after every change of parameter. -/
structure Isometry (z w : Hom X SpaceOfSolutions) (a b : Hom X line) : Prop where
  forward : E.comp (totalChange a) (totalChange b) = E.ident (pairSheaf X V)
  backward : E.comp (totalChange b) (totalChange a) = E.ident (pairSheaf X V)
  vertical : E.comp (totalChange a) (E.fst X V) = E.fst X V
  tangent : ∀ {Y : Sheaf} (s : Hom Y X) (p v : Hom Y V) (ε : Hom Y delta),
    scale (E.comp s a) (move p (inc.comp ε) v) =
      move (scale (E.comp s a) p) (inc.comp ε) (scale (E.comp s a) v)
  preserves : ∀ {Y : Sheaf} (s : Hom Y X) (p v u : Hom Y V),
    apply₂ (form (call (tensor (E.comp s w)) (scale (E.comp s a) p)))
      (scale (E.comp s a) v) (scale (E.comp s a) u) =
    apply₂ (form (call (tensor (E.comp s z)) p)) v u
  carries : ∀ {Y : Sheaf} (s : Hom Y X) (p : Hom Y V),
    scale (E.comp s a) (observerAt (E.comp s z) p) =
      observerAt (E.comp s w) (scale (E.comp s a) p)

theorem isometric {z w : Hom X SpaceOfSolutions} (h : Realizes (origin X) z)
    (k : Realizes d w) : Isometry z w (stretch d) (grow d) where
  forward := (invertible d).1
  backward := (invertible d).2
  vertical := rfl
  tangent _ _ _ _ := scale_linear _ _ _ _
  preserves s p v u := by
    rw [value (k.change s), value (h.change s)]
    exact metric_change (E.comp s d) v u
  carries s p := by
    rw [observer_value (k.change s), observer_value (h.change s)]
    exact observer_change (E.comp s d)

#print axioms observer_change
#print axioms metric_change
#print axioms invertible
#print axioms isometric
end
end ToposProof.Gravity.Dilation
