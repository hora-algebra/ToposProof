import comparison.RelativeLaws
import comparison.Along

/-! The linearity and trace laws over an arbitrary parameter sheaf. A map that
is linear at every generalized element is determined by its components, and
each trace law holds for exactly one value. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal Base Model Four Coordinates Koszul
noncomputable section
variable {X Y : Sheaf} {A : Stage}

section linear

/-- The internal vector u + t w. -/
def combination : Tm (vec :: r :: vec :: ctx) vec :=
  .bind (.lam (a := j)) (.bin .app (.bin .app (.var (.s (.s (.s (.s .z)))))
    (.bin .app (.var (.s (.s (.s .z)))) (.var .z)))
    (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s (.s (.s .z)))))))) (.var (.s (.s .z))))
      (.bin .app (.var (.s .z)) (.var .z))))

def combine (u : Hom X V) (t : Hom X line) (w : Hom X V) : Hom X V :=
  eval combination ((environment X).cons (a := vec) u |>.cons (a := r) t |>.cons (a := vec) w)

theorem combine_read (u w : Hom X V) (t : Hom X line) (k : K) (x : X.space.obj A) :
    (read (combine u t w) k).app x = (read u k).app x + t.app x * (read w k).app x := by
  unfold Coordinates.read combine combination
  rw [Coordinates.beta]
  rfl

/-- A linear functional on vectors is the sum of its values on the axes. -/
theorem expand (φ : Hom X V → Hom X line)
    (lin : ∀ (u w : Hom X V) (t : Hom X line) {A : Stage} (x : X.space.obj A),
      (φ (combine u t w)).app x = (φ u).app x + t.app x * (φ w).app x)
    (v : Hom X V) (x : X.space.obj A) :
    (φ v).app x = ∑ i : K, (read v i).app x * (φ (axis X i)).app x := by
  let o : Hom X V := tabulate fun _ => zero.comp (E.bang X)
  have o_read (k : K) {A : Stage} (x : X.space.obj A) : (read o k).app x = 0 := by
    rw [entry]
    rfl
  have null : (φ o).app x = 0 := by
    have same : combine o (unit.comp (E.bang X)) o = o := by
      apply Coordinates.ext
      intro k
      apply Morph.ext
      intro A x
      rw [combine_read, o_read, mul_zero, add_zero]
    have k := lin o o (unit.comp (E.bang X)) x
    rw [same, show (unit.comp (E.bang X)).app x = (1 : R.obj A) from rfl, one_mul] at k
    exact left_eq_add.mp k
  have all : v = combine (combine (combine (combine o (read v 0) (axis X 0))
      (read v 1) (axis X 1)) (read v 2) (axis X 2)) (read v 3) (axis X 3) := by
    apply Coordinates.ext
    intro k
    apply Morph.ext
    intro A x
    simp only [combine_read, o_read, axis_entry]
    fin_cases k <;> simp
  rw [Fin.sum_univ_four]
  conv_lhs => rw [all]
  rw [lin, lin, lin, lin, null, zero_add]

theorem axis_pull (s : Hom Y X) (i : K) : (axis X i).comp s = axis Y i := rfl

theorem connection_left {G : Hom X ΓSpace} (h : Jet.ConnectionLinear.valid G)
    (s : Hom Y X) (u w v : Hom Y V) (t : Hom Y line) :
    apply₂ (G.comp s) (combine u t w) v =
      combine (apply₂ (G.comp s) u v) t (apply₂ (G.comp s) w v) :=
  eq_eval.mp (all_here (all_here (all_here (all_at.mp (and_eval.mp h).1 s v) u) t) w)

theorem connection_right {G : Hom X ΓSpace} (h : Jet.ConnectionLinear.valid G)
    (s : Hom Y X) (v u w : Hom Y V) (t : Hom Y line) :
    apply₂ (G.comp s) v (combine u t w) =
      combine (apply₂ (G.comp s) v u) t (apply₂ (G.comp s) v w) :=
  eq_eval.mp (all_here (all_here (all_here (all_at.mp (and_eval.mp h).2 s v) u) t) w)

/-- The array of components of a connection along the axes. -/
def coefficientsOf (G : Hom X ΓSpace) : Hom X Cube :=
  tabulate fun i => tabulate fun j => tabulate fun a =>
    read (apply₂ G (axis X i) (axis X j)) a

theorem coefficientsOf_entry (G : Hom X ΓSpace) (s : Hom Y X) (i j a : K) :
    entry₃ ((coefficientsOf G).comp s) i j a =
      read (apply₂ (G.comp s) (axis Y i) (axis Y j)) a := by
  simp only [entry₃, entry₂, ← read_reindex, coefficientsOf, entry]
  rfl

theorem connection_linear {G : Hom X ΓSpace} (h : Jet.ConnectionLinear.valid G) :
    G = extension (coefficientsOf G) := by
  refine Base.exp_ext (E := E) (A := V) (B := EndV) ?_
  intro Y p u
  refine Base.exp_ext (E := E) (A := V) (B := V) ?_
  intro Z q v
  let s := p.comp q
  let u' : Hom Z V := u.comp q
  change apply₂ (G.comp s) u' v = apply₂ ((extension (coefficientsOf G)).comp s) u' v
  rw [Jet.extension_pull]
  apply Coordinates.ext
  intro a
  apply Morph.ext
  intro A x
  rw [extension_apply, expand (fun u => read (apply₂ (G.comp s) u v) a) _ u' x]
  · refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [expand (fun v => read (apply₂ (G.comp s) (axis Z i) v) a) _ v x]
    · exact Finset.sum_congr rfl fun j _ => by rw [coefficientsOf_entry]
    · intro u w t A x
      dsimp only
      rw [connection_right h, combine_read]
  · intro u w t A x
    dsimp only
    rw [connection_left h, combine_read]

theorem form_left {T : Hom X Form₂} (h : Jet.RicciLinear.valid T)
    (s : Hom Y X) (u w v : Hom Y V) (t : Hom Y line) (x : Y.space.obj A) :
    (apply₂ (T.comp s) (combine u t w) v).app x =
      (apply₂ (T.comp s) u v).app x + t.app x * (apply₂ (T.comp s) w v).app x :=
  congrArg (fun m : Hom Y line => m.app x) (eq_eval.mp
    (all_here (all_here (all_here (all_at.mp (and_eval.mp h).1 s v) u) t) w))

theorem form_right {T : Hom X Form₂} (h : Jet.RicciLinear.valid T)
    (s : Hom Y X) (v u w : Hom Y V) (t : Hom Y line) (x : Y.space.obj A) :
    (apply₂ (T.comp s) v (combine u t w)).app x =
      (apply₂ (T.comp s) v u).app x + t.app x * (apply₂ (T.comp s) v w).app x :=
  congrArg (fun m : Hom Y line => m.app x) (eq_eval.mp
    (all_here (all_here (all_here (all_at.mp (and_eval.mp h).2 s v) u) t) w))

/-- The matrix of a tensor along the axes. -/
def matrixFrom (T : Hom X Form₂) : Hom X Four.Matrix :=
  tabulate fun i => tabulate fun j => matrixOf T i j

theorem matrixFrom_entry (T : Hom X Form₂) (s : Hom Y X) (i j : K) :
    entry₂ ((matrixFrom T).comp s) i j = matrixOf (T.comp s) i j := by
  simp only [entry₂, ← read_reindex, matrixFrom, entry]
  rfl

theorem form_linear {T : Hom X Form₂} (h : Jet.RicciLinear.valid T) :
    T = form (matrixFrom T) := by
  refine Base.exp_ext (E := E) (A := V) (B := functions V line) ?_
  intro Y p u
  refine Base.exp_ext (E := E) (A := V) (B := line) ?_
  intro Z q v
  let s := p.comp q
  let u' : Hom Z V := u.comp q
  change apply₂ (T.comp s) u' v = apply₂ ((form (matrixFrom T)).comp s) u' v
  rw [Lorentz.form_pull]
  apply Morph.ext
  intro A x
  rw [form_apply, expand (fun u => apply₂ (T.comp s) u v) _ u' x]
  · refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [mul_apply, expand (fun v => apply₂ (T.comp s) (axis Z i) v) _ v x]
    · exact Finset.sum_congr rfl fun j _ => by rw [matrixFrom_entry, mul_comm]
    · exact fun u w t A x => form_right h s _ u w t x
  · exact fun u w t A x => form_left h s u w v t x

theorem form_add_left (g : Hom X Four.Matrix) (u w v : Hom X V) (t : Hom X line)
    (x : X.space.obj A) :
    (apply₂ (form g) (combine u t w) v).app x =
      (apply₂ (form g) u v).app x + t.app x * (apply₂ (form g) w v).app x := by
  simp only [apply₂, form_apply, combine_read, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem form_add_right (g : Hom X Four.Matrix) (v u w : Hom X V) (t : Hom X line)
    (x : X.space.obj A) :
    (apply₂ (form g) v (combine u t w)).app x =
      (apply₂ (form g) v u).app x + t.app x * (apply₂ (form g) v w).app x := by
  simp only [apply₂, form_apply, mul_apply, combine_read, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem form_valid (g : Hom X Four.Matrix) : Jet.RicciLinear.valid (form g) := by
  apply and_eval.mpr
  constructor
  · apply all_at.mpr
    intro Y₁ s₁ v
    apply all_at.mpr
    intro Y₂ s₂ u
    apply all_at.mpr
    intro Y₃ s₃ t
    apply all_at.mpr
    intro Y s₄ w
    apply eq_eval.mpr
    apply Morph.ext
    intro A x
    let s := s₁.comp (s₂.comp (s₃.comp s₄))
    have k := form_add_left (g.comp s) (u.comp (s₃.comp s₄)) w
      (v.comp (s₂.comp (s₃.comp s₄))) (t.comp s₄) x
    rw [← Lorentz.form_pull] at k
    exact k
  · apply all_at.mpr
    intro Y₁ s₁ v
    apply all_at.mpr
    intro Y₂ s₂ u
    apply all_at.mpr
    intro Y₃ s₃ t
    apply all_at.mpr
    intro Y s₄ w
    apply eq_eval.mpr
    apply Morph.ext
    intro A x
    let s := s₁.comp (s₂.comp (s₃.comp s₄))
    have k := form_add_right (g.comp s) (v.comp (s₂.comp (s₃.comp s₄)))
      (u.comp (s₃.comp s₄)) w (t.comp s₄) x
    rw [← Lorentz.form_pull] at k
    exact k

end linear

section trace

def skip {a b : Ty} {g : Ctx} : Ren (a :: g) (a :: b :: g)
  | _, .z => .z
  | _, .s v => .s (.s v)

/-- A law together with its uniqueness clause holds for one value only. -/
theorem determined_iff {a : Ty} {g : Ctx} {law : Form (a :: g)} {ρ : (model I).Env g X}
    {t₀ : Hom X ((model I).obj a)}
    (h : Holds (eval (.bin .conj law (.bind (.all (a := a))
      (.bin .imp (ren skip law) (.bin .eq (.var .z) (.var (.s .z)))))) (ρ.cons t₀)))
    (t : Hom X ((model I).obj a)) : Holds (eval law (ρ.cons t)) ↔ t = t₀ := by
  obtain ⟨ok, unique⟩ := and_eval.mp h
  constructor
  · intro k
    refine eq_eval.mp (imply_mp (all_here unique t) ?_)
    rw [eval_ren]
    have e : ((ρ.cons t₀).cons t).renamed skip = ρ.cons t := by
      apply Env.ext
      intro i v
      cases v <;> rfl
    rw [e]
    exact k
  · rintro rfl
    exact ok

theorem contracts_iff {C : Hom X Rate} {T : Hom X Form₂}
    (known : Jet.RicciTrace.valid (sumOp X) C T) (A : Hom X Form₂) :
    Relative.Contracts C A ↔ A = T :=
  determined_iff (a := pairTy) (law := Vertical.traceLaw) known A

def scalarLaw : Form Jet.ScalarTrace.params := (Overlap.split Jet.ScalarTrace.term).1

def underExists {g : Ctx} : Form g → (a : Ty) × Form (a :: g)
  | .bind (.ex (a := a)) p => ⟨a, p⟩
  | p => ⟨.prop, wk p⟩

/-- The metric form of L w is T(-, w), tested on every vector. -/
def tested : Form (dual :: r :: pairTy :: pairTy :: sumTy :: ctx) :=
  .bind (.all (a := vec)) (.bind (.all (a := vec)) (.bin .eq
    (.bin .app (.bin .app (.var (.s (.s (.s (.s (.s .z)))))) (.var (.s .z)))
      (.bin .app (.var (.s (.s .z))) (.var .z)))
    (.bin .app (.bin .app (.var (.s (.s (.s (.s .z))))) (.var (.s .z))) (.var .z))))

def metricVars : Ren (mat :: sumTy :: ctx) (vec :: dual :: Jet.ScalarTrace.params)
  | _, .z => .s (.s (.s (.s .z)))
  | _, .s .z => .s (.s (.s (.s (.s (.s .z)))))
  | _, .s (.s i) => i.s.s.s.s.s.s.s

/-- The same condition, tested on the four axes. -/
def onAxes : Form (dual :: Jet.ScalarTrace.params) :=
  .bind (.all (a := vec)) (.bin .eq
    (.bin .app (ren metricVars Components.matrix) (.bin .app (.var (.s .z)) (.var .z)))
    (.bind (.lam (a := j)) (.bin .app (.bin .app (.var (.s (.s (.s (.s .z)))))
      (.bin .app (.var (.s (.s (.s (.s (.s (.s .z))))))) (.var .z))) (.var (.s .z)))))

def tracePart : Form (dual :: r :: pairTy :: pairTy :: sumTy :: ctx) :=
  (Overlap.split (underExists Vertical.Terms.scalar).2).2

def traceVars : Ren (dual :: r :: pairTy :: pairTy :: sumTy :: ctx)
    (dual :: Jet.ScalarTrace.params)
  | _, .z => .z
  | _, .s .z => .s .z
  | _, .s (.s .z) => .s (.s .z)
  | _, .s (.s (.s .z)) => .s (.s .z)
  | _, .s (.s (.s (.s .z))) => .s (.s (.s (.s (.s .z))))
  | _, .s (.s (.s (.s (.s i)))) => i.s.s.s.s.s.s

/-- The trace law does not mention the metric form. -/
def ignoreForm : Ren (dual :: r :: pairTy :: pairTy :: sumTy :: ctx)
    (dual :: r :: pairTy :: pairTy :: sumTy :: ctx)
  | _, .z => .z
  | _, .s .z => .s .z
  | _, .s (.s .z) => .s (.s .z)
  | _, .s (.s (.s .z)) => .s (.s .z)
  | _, .s (.s (.s (.s i))) => i.s.s.s.s

theorem trace_ignores : ren ignoreForm tracePart = tracePart := rfl

theorem raises_term : Vertical.Terms.scalar =
    .bind (.ex (a := dual)) (.bin .conj tested tracePart) := rfl

theorem scalar_term : scalarLaw =
    .bind (.ex (a := dual)) (.bin .conj onAxes (ren traceVars tracePart)) := rfl

theorem scalar_split : Jet.ScalarTrace.term = .bin .conj scalarLaw (.bind (.all (a := r))
    (.bin .imp (ren skip scalarLaw) (.bin .eq (.var .z) (.var (.s .z))))) := rfl

abbrev raisesEnv (g : Hom X Four.Matrix) (T : Hom X Form₂) (z : Hom X line) :=
  (environment X).cons (a := sumTy) (sumOp X) |>.cons (a := pairTy) (form g)
    |>.cons (a := pairTy) T |>.cons (a := r) z

abbrev scalarEnv (g : Hom X Four.Matrix) (T : Hom X Form₂) (z : Hom X line) :=
  Jet.ScalarTrace.data (sumOp X) (axes X) g T z

theorem tested_iff (g : Hom X Four.Matrix) (T : Hom X Form₂) (z : Hom X line)
    (L : Hom X EndV) :
    Holds (eval tested ((raisesEnv g T z).cons (a := dual) L)) ↔
      ∀ {Y : Sheaf} (s : Hom Y X) (v w : Hom Y V),
        apply₂ (form (g.comp s)) v (call (L.comp s) w) = apply₂ (T.comp s) v w := by
  constructor
  · intro h Y s v w
    have k := eq_eval.mp (all_here (all_at.mp h s v) w)
    rw [← Lorentz.form_pull]
    exact k
  · intro h
    apply all_at.mpr
    intro Y s v
    apply all_at.mpr
    intro Z t w
    apply eq_eval.mpr
    have k := h (s.comp t) (v.comp t) w
    rw [← Lorentz.form_pull] at k
    exact k

theorem onAxes_iff (g : Hom X Four.Matrix) (T : Hom X Form₂) (z : Hom X line)
    (L : Hom X EndV) :
    Holds (eval onAxes ((scalarEnv g T z).cons (a := dual) L)) ↔
      ∀ {Y : Sheaf} (s : Hom Y X) (w : Hom Y V) (i : K),
        read (call (mul (g.comp s)) (call (L.comp s) w)) i =
          apply₂ (T.comp s) (axis Y i) w := by
  unfold onAxes
  rw [all_at]
  refine forall_congr' fun Y => forall_congr' fun s => forall_congr' fun w => ?_
  rw [eq_eval, apply_eval, eval_ren]
  have env : ((((scalarEnv g T z).cons (a := dual) L).pull s).cons (a := vec) w).renamed
      metricVars = matrixEnv (g.comp s) := by
    apply Env.ext
    intro a v
    repeat' first | rfl | cases ‹Var _ _›
  rw [env]
  constructor
  · intro h i
    refine (congrArg (fun m : Hom Y V => read m i) h).trans ?_
    unfold Coordinates.read
    rw [Coordinates.beta]
    rfl
  · intro h
    apply Coordinates.ext
    intro i
    refine (h i).trans ?_
    unfold Coordinates.read
    rw [Coordinates.beta]
    rfl

/-- For a bilinear T the two raising conditions agree. -/
theorem raising_iff {T : Hom X Form₂} (linear : Jet.RicciLinear.valid T)
    (g : Hom X Four.Matrix) (z : Hom X line) (L : Hom X EndV) :
    Holds (eval tested ((raisesEnv g T z).cons (a := dual) L)) ↔
      Holds (eval onAxes ((scalarEnv g T z).cons (a := dual) L)) := by
  rw [tested_iff, onAxes_iff]
  constructor
  · intro h Y s w i
    rw [← h s (axis Y i) w]
    apply Morph.ext
    intro A x
    rw [form_apply]
    simp [axis_entry, ite_mul]
  · intro h Y s v w
    apply Morph.ext
    intro A x
    rw [form_apply, expand (fun v => apply₂ (T.comp s) v w)
      (fun u y t _ x => form_left linear s u y w t x) v x]
    exact Finset.sum_congr rfl fun i _ => by rw [h s w i]

theorem linear_pull {T : Hom X Form₂} (h : Jet.RicciLinear.valid T) (s : Hom Y X) :
    Jet.RicciLinear.valid (T.comp s) := by
  rw [form_linear h, Lorentz.form_pull]
  exact form_valid _

theorem body_iff {T : Hom X Form₂} (linear : Jet.RicciLinear.valid T)
    (g : Hom X Four.Matrix) (z : Hom X line) (L : Hom X EndV) :
    Holds (eval (.bin .conj tested tracePart) ((raisesEnv g T z).cons (a := dual) L)) ↔
      Holds (eval (.bin .conj onAxes (ren traceVars tracePart))
        ((scalarEnv g T z).cons (a := dual) L)) := by
  rw [and_eval, and_eval, raising_iff linear, ← trace_ignores, eval_ren, trace_ignores, eval_ren]
  refine and_congr Iff.rfl (iff_of_eq (congrArg (fun ρ => Holds (eval tracePart ρ)) ?_))
  apply Env.ext
  intro a v
  repeat' first | rfl | cases ‹Var _ _›

theorem raises_pull (g : Hom X Four.Matrix) (T : Hom X Form₂) (z : Hom X line) (s : Hom Y X) :
    (raisesEnv g T z).pull s = raisesEnv (g.comp s) (T.comp s) (z.comp s) := by
  unfold raisesEnv
  rw [← Lorentz.form_pull]
  apply Env.ext
  intro a v
  repeat' first | rfl | cases ‹Var _ _›

theorem scalar_pull (g : Hom X Four.Matrix) (T : Hom X Form₂) (z : Hom X line) (s : Hom Y X) :
    (scalarEnv g T z).pull s = scalarEnv (g.comp s) (T.comp s) (z.comp s) := by
  apply Env.ext
  intro a v
  repeat' first | rfl | cases ‹Var _ _›

theorem raises_scalar {T : Hom X Form₂} (linear : Jet.RicciLinear.valid T)
    (g : Hom X Four.Matrix) (z : Hom X line) :
    Relative.Raises (form g) T z ↔ Holds (eval scalarLaw (scalarEnv g T z)) := by
  unfold Relative.Raises
  rw [raises_term, scalar_term, local_at, local_at]
  refine exists_congr fun Y => exists_congr fun s => exists_congr fun _ =>
    exists_congr fun L => ?_
  have k := body_iff (linear_pull linear s) (g.comp s) (z.comp s) L
  rw [← raises_pull, ← scalar_pull] at k
  exact k

theorem raises_iff {g : Hom X Four.Matrix} {T : Hom X Form₂} {z₀ : Hom X line}
    (linear : Jet.RicciLinear.valid T)
    (known : Jet.ScalarTrace.valid (sumOp X) (axes X) g T z₀) (z : Hom X line) :
    Relative.Raises (form g) T z ↔ z = z₀ :=
  (raises_scalar linear g z).trans
    (determined_iff (a := r) (law := scalarLaw)
      (ρ := (environment X).cons (a := sumTy) (sumOp X) |>.cons (a := mat) (axes X)
        |>.cons (a := mat) g |>.cons (a := pairTy) T) known z)

end trace

#print axioms connection_linear
#print axioms form_linear
#print axioms form_valid
#print axioms contracts_iff
#print axioms raises_iff
end
end ToposProof.Gravity.Families
