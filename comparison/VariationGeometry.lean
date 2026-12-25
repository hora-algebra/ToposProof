import comparison.VariationRing
import comparison.FamilyParallel
import comparison.FamilyAuxiliary
import comparison.Observation
import comparison.RelativeSolutions

/-! The relative solution predicate in coordinates, over an arbitrary
parameter sheaf X. Scalar fields on X × V form a ring, on which the vertical
partial derivatives act. The auxiliary fields of a perfect metric are given
by the coordinate formulas of this ring. Substituting them turns the
solution predicate into the coordinate form of the Einstein equation. -/
namespace ToposProof.Gravity.Relative
open GR.Synthetic GR.Synthetic.Formal Base Model Four Coordinates Koszul
noncomputable section
variable {X Y : Sheaf} {A : Stage}

abbrev Entries (X : Sheaf) := K → K → Hom X line

def tableOf (g : Entries X) : Hom X Four.Matrix :=
  tabulate fun i => tabulate fun j => g i j

theorem tableOf_entry (g : Entries X) (i j : K) : entry₂ (tableOf g) i j = g i j := by
  simp only [entry₂, tableOf, Coordinates.entry]

theorem tableOf_read (m : Hom X Four.Matrix) : tableOf (entry₂ m) = m := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  exact tableOf_entry _ i j

theorem tableOf_values (g : Entries X) (x : X.space.obj A) :
    entries (tableOf g) x = fun i j => evalAt x (g i j) :=
  funext fun i => funext fun j =>
    congrArg (fun f : Hom X line => f.app x) (tableOf_entry g i j)

theorem tableOf_along (g : Entries X) (p : Hom Y X) (x : Y.space.obj A) :
    entries ((tableOf g).comp p) x = fun i j => evalAt (p.app x) (g i j) :=
  tableOf_values g (p.app x)

theorem inverse_table (g h : Entries X) :
    Coordinates.Symmetric (tableOf g) ∧ Inverse (tableOf g) (tableOf h) ↔ GR.Metric g h := by
  constructor
  · rintro ⟨symm,inv⟩
    have m {A : Stage} (x : X.space.obj A) := to_metric symm inv x
    simp only [tableOf_values] at m
    refine ⟨fun i j => scalar_ext fun A x => (m x).symm i j,
      fun i j => scalar_ext fun A x => (m x).invSymm i j, fun i j => scalar_ext fun A x => ?_⟩
    rw [map_sum, apply_ite (evalAt x), map_one, map_zero]
    simp only [map_mul]
    exact (m x).inv i j
  · intro m
    apply from_metric
    intro A x
    rw [tableOf_values, tableOf_values]
    exact GR.PerfectPairing.map m (evalAt x)

theorem perfect_table (g : Entries X) :
    Perfect (tableOf g) ↔ ∃ h : Entries X, GR.Metric g h := by
  rw [perfect_iff]
  constructor
  · rintro ⟨symm, H, inv⟩
    refine ⟨entry₂ H, (inverse_table g _).mp ⟨symm, ?_⟩⟩
    rw [tableOf_read]
    exact inv
  · rintro ⟨h,m⟩
    obtain ⟨symm,inv⟩ := (inverse_table g h).mpr m
    exact ⟨symm, tableOf h, inv⟩

/-- Coefficients with direction, argument and output in this order. -/
def cubeOf (c : K → K → K → Hom X line) : Hom X Cube :=
  tabulate fun i => tabulate fun j => tabulate fun a => c a i j

theorem cubeOf_entry (c : K → K → K → Hom X line) (i j a : K) :
    entry₃ (cubeOf c) i j a = c a i j := by
  simp only [entry₃, cubeOf, entry₂, Coordinates.entry]

theorem cubeOf_along (c : K → K → K → Hom X line) (p : Hom Y X) (i j a : K)
    (x : Y.space.obj A) :
    (entry₃ ((cubeOf c).comp p) i j a).app x = evalAt (p.app x) (c a i j) :=
  congrArg (fun f : Hom X line => f.app (p.app x)) (cubeOf_entry c i j a)

theorem cubeOf_read (C : Hom X Cube) : cubeOf (fun a i j => entry₃ C i j a) = C := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  apply Coordinates.ext
  intro a
  exact cubeOf_entry _ i j a

section laws
variable (D : Slopes X)

theorem Slopes.step (f : Hom (World X) line) (p : Hom Y (World X)) (u : Hom Y V)
    (h : Hom Y delta) (y : Y.space.obj A) :
    evalAt ((Relative.step p u h).app y) f = evalAt (p.app y) f +
      inc.app (h.app y) * ∑ i, Lorentz.components u y i * evalAt (p.app y) (D.d i f) :=
  D.law f p u h y

theorem carried (c : K → K → K → Hom (World X) line) (p : Hom Y (World X)) (u v : Hom Y V)
    (h : Hom Y delta) (x : Y.space.obj A) :
    Lorentz.components (carry (extension (cubeOf c)) p u h v) x = fun j =>
      Lorentz.components v x j - inc.app (h.app x) *
        ∑ i, Lorentz.components u x i * ∑ l, Lorentz.components v x l *
          evalAt (p.app x) (c j i l) := by
  funext j
  unfold Lorentz.components carry Jet.carry
  rw [Coordinates.entry, Jet.extension_pull]
  change _ - _ * (Coordinates.read (call (call (extension _) u) v) j).app x = _
  rw [extension_apply]
  simp only [cubeOf_along]

theorem moved_pairing (g : Entries (World X)) (c : K → K → K → Hom (World X) line)
    (p : Hom Y (World X)) (u v w : Hom Y V) (h : Hom Y delta) (x : Y.space.obj A) :
    (apply₂ ((Coordinates.form (tableOf g)).comp (step p u h))
      (carry (extension (cubeOf c)) p u h v) (carry (extension (cubeOf c)) p u h w)).app x =
    (apply₂ ((Coordinates.form (tableOf g)).comp p) v w).app x + inc.app (h.app x) *
      ∑ i, Lorentz.components u x i * ∑ j, ∑ k, Lorentz.components v x j *
        Lorentz.components w x k * evalAt (p.app x)
          (D.d i (g j k) - ∑ a, (c a i j * g a k + c a i k * g j a)) := by
  have sq : inc.app (h.app x) * inc.app (h.app x) = (0 : R.obj A) := Formal.square (h.app x)
  rw [Lorentz.form_pull, Lorentz.form_pull, Lorentz.form_gram, Lorentz.form_gram,
    tableOf_along, tableOf_along, carried, carried]
  simp only [D.step]
  refine (Families.transported sq (fun j k => evalAt (p.app x) (g j k))
    (fun i j k => evalAt (p.app x) (D.d i (g j k))) (fun i j a => evalAt (p.app x) (c a i j))
    (Lorentz.components u x) (Lorentz.components v x) (Lorentz.components w x)).trans ?_
  simp only [map_sub, map_sum, map_add, map_mul]

theorem parallel_iff (g : Entries (World X)) (c : K → K → K → Hom (World X) line) :
    IsParallel (Coordinates.form (tableOf g)) (extension (cubeOf c)) ↔
      GR.Compatible D.d g c := by
  constructor
  · intro par i j k
    apply sub_eq_zero.mp
    apply Gravity.Scalar.cancel
    intro Y p h
    apply Morph.ext
    intro A x
    have e := congrArg (fun f : Hom Y line => f.app x)
      (par p (axis Y i) h (axis Y j) (axis Y k))
    rw [moved_pairing D g c p (axis Y i) (axis Y j) (axis Y k) h x] at e
    have z := add_left_cancel (e.trans (add_zero _).symm)
    simp only [Lorentz.components, axis_entry] at z
    rw [Families.at_axes i j k fun i j k => evalAt (p.app x)
      (D.d i (g j k) - ∑ a, (c a i j * g a k + c a i k * g j a))] at z
    exact z
  · intro co Y p u h v w
    apply Morph.ext
    intro A x
    rw [moved_pairing D g c p u v w h x]
    have zero (i j k : K) :
        D.d i (g j k) - ∑ a, (c a i j * g a k + c a i k * g j a) = 0 :=
      sub_eq_zero.mpr (co i j k)
    simp only [zero, map_zero, mul_zero, Finset.sum_const_zero, add_zero]

theorem symmetric_iff (c : K → K → K → Hom (World X) line) :
    Relative.Symmetric (extension (cubeOf c)) ↔ GR.TorsionFree c := by
  constructor
  · intro s a i j
    apply scalar_ext
    intro A x
    rw [← cubeOf_entry c i j a, ← cubeOf_entry c j i a]
    change (entry₃ (cubeOf c) i j a).app x = (entry₃ (cubeOf c) j i a).app x
    rw [← extension_basis, ← extension_basis]
    exact congrArg (fun v : Hom (World X) V => (Coordinates.read v a).app x)
      (s (E.ident _) (axis _ i) (axis _ j))
  · intro t Y p u v
    rw [Jet.extension_pull]
    apply Coordinates.ext
    intro a
    apply Morph.ext
    intro A x
    rw [apply₂, extension_apply, apply₂, extension_apply]
    simp only [cubeOf_along, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [t a i j]
    ring

abbrev gammaOf (g h : Entries (World X)) := GR.christoffel D.d g h (halfOn (World X))

def connectionOf (g h : Entries (World X)) : Hom (World X) ΓSpace :=
  extension (cubeOf (gammaOf D g h))

/-- The two connection laws and bilinearity select the Christoffel symbols. -/
theorem connection_iff {g h : Entries (World X)} (m : GR.Metric g h)
    (linear : Jet.ConnectionLinear.valid (connectionOf D g h)) (F : Hom (World X) ΓSpace) :
    Jet.ConnectionLinear.valid F ∧ Relative.Symmetric F ∧
      IsParallel (Coordinates.form (tableOf g)) F ↔ F = connectionOf D g h := by
  constructor
  · rintro ⟨l,s,p⟩
    have e := Families.connection_linear l
    rw [← cubeOf_read (Families.coefficientsOf F)] at e
    rw [e] at s p ⊢
    rw [symmetric_iff] at s
    rw [parallel_iff D] at p
    exact congrArg (fun c => extension (cubeOf c))
      (GR.christoffel_unique m (half_twice _) s p)
  · rintro rfl
    unfold connectionOf at linear ⊢
    exact ⟨linear, (symmetric_iff _).mpr (GR.christoffel_torsionFree m D.d _),
      (parallel_iff D _ _).mpr (GR.christoffel_compatible m D.d (half_twice _))⟩

/-- Derivatives of the connection coefficients. -/
def jetOf (c : K → K → K → Hom (World X) line) : Hom (World X) Table :=
  tabulate fun i => cubeOf fun a j b => D.d i (c a j b)

theorem jetOf_along (c : K → K → K → Hom (World X) line) (p : Hom Y (World X))
    (i j b a : K) (x : Y.space.obj A) :
    (entry₄ ((jetOf D c).comp p) i j b a).app x = evalAt (p.app x) (D.d i (c a j b)) := by
  have e : entry₄ (jetOf D c) i j b a = D.d i (c a j b) := by
    unfold entry₄ jetOf
    rw [Coordinates.entry, cubeOf_entry]
  exact congrArg (fun f : Hom (World X) line => f.app (p.app x)) e

private theorem collect {R : Type*} [CommRing R] (d : R) (u v f : K → R) (g : K → K → R) :
    ∑ j, v j * (f j + d * ∑ i, u i * g i j) =
      (∑ j, v j * f j) + d * ∑ i, u i * ∑ j, v j * g i j := by
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem ext₂ {Z A B C : Sheaf} {f g : Hom Z (functions A (functions B C))}
    (h : ∀ {Y : Sheaf} (p : Hom Y Z) (u : Hom Y A) (v : Hom Y B),
      call (call (f.comp p) u) v = call (call (g.comp p) u) v) : f = g := by
  refine Base.exp_ext (E := E) (A := A) (B := functions B C) ?_
  intro Y p u
  refine Base.exp_ext (E := E) (A := B) (B := C) ?_
  intro Z s v
  exact h (p.comp s) (u.comp s) v

attribute [local irreducible] cubeOf jetOf

set_option maxHeartbeats 1000000 in
/-- The connection on the far edge is its value after the vertical step. -/
theorem displaced_eq (c : K → K → K → Hom (World X) line) :
    displaced (extension (cubeOf c)) =
      Jet.edge (extension (cubeOf c)) (rates (jetOf D c)) := by
  apply ext₂ (A := V) (B := delta) (C := ΓSpace)
  intro Y p u d
  rw [displaced_step]
  apply ext₂ (A := V) (B := V) (C := V)
  intro Z t v w
  apply Coordinates.ext
  intro a
  apply Morph.ext
  intro A x
  change (Coordinates.read (apply₂ ((extension (cubeOf c)).comp
      (step (p.comp t) (u.comp t) (d.comp t))) v w) a).app x =
    (Coordinates.read (apply₂ (call (call ((Jet.edge (extension (cubeOf c))
      (rates (jetOf D c))).comp (p.comp t)) (u.comp t)) (d.comp t)) v w) a).app x
  rw [Jet.edge_pull, Jet.edge_apply, Jet.rates_pull, rates_apply, Jet.extension_pull,
    Jet.extension_pull]
  have deep (i b e : K) :
      (entry₃ (Coordinates.read ((jetOf D c).comp (p.comp t)) i) b e a).app x =
        evalAt ((p.comp t).app x) (D.d i (c a b e)) := jetOf_along D c (p.comp t) i b e a x
  simp only [apply₂, extension_apply, cubeOf_along, D.step, deep, Lorentz.components]
  simp only [collect]

def riemannOf (g h : Entries (World X)) : Hom (World X) Rate :=
  curve (connectionOf D g h) (rates (jetOf D (gammaOf D g h)))
def ricciForm (g h : Entries (World X)) : Hom (World X) Form₂ := ric (riemannOf D g h)
def traceForm (g h : Entries (World X)) : Hom (World X) line :=
  Coordinates.scalar (tableOf h) (ricciForm D g h)

variable (g h : Entries (World X)) (laws : Jet.Certified)
include laws

set_option maxHeartbeats 1000000 in
theorem extended : Jet.PatchExtension.claim (axes _) (cubeOf (gammaOf D g h))
    (connectionOf D g h) (rates (jetOf D (gammaOf D g h))) := by
  apply Jet.PatchExtension.applyTo (sumOp _) _ _ _ (jetOf D (gammaOf D g h)) _
    laws.patch_extension
  · exact Jet.standard_frame laws _
  · exact Jet.compute_extension _
  · exact Jet.compute_speed _

set_option maxHeartbeats 1000000 in
theorem curved : Jet.PatchCurvature.claim (connectionOf D g h)
    (rates (jetOf D (gammaOf D g h))) (displaced (connectionOf D g h)) (riemannOf D g h) := by
  have e := extended D g h laws
  unfold riemannOf
  unfold connectionOf at e ⊢
  rw [displaced_eq D]
  exact Jet.PatchCurvature.applyTo _ _ _ _ laws.patch_curvature e.1.1 e.2
    (Jet.compute_edge _ _) (Jet.compute_curve _ _)

omit laws in
private theorem forced_here {Z : Sheaf} {G : Hom Z ΓSpace} {N : Hom Z Jet.Nearby}
    {B C : Hom Z Rate} (k : Jet.Forced.valid G N C) (m : Jet.Measured.valid G N B) : B = C :=
  Jet.forced_at k (E.ident _) m

theorem measured_iff (B : Hom (World X) Rate) :
    Jet.Measured.valid (connectionOf D g h) (displaced (connectionOf D g h)) B ↔
      B = riemannOf D g h := by
  have k := curved D g h laws
  constructor
  · intro m
    exact forced_here k.2 m
  · rintro rfl
    exact k.1.2.2.2

theorem traced : Jet.PatchRicci.claim (sumOp _) (riemannOf D g h) (ricciForm D g h) := by
  have tensor := (curved D g h laws).1.2.2.1
  exact Jet.PatchRicci.applyTo _ _ _ _ laws.patch_ricci (Jet.standard_frame laws _) tensor
    (Jet.compute_ricci _)

variable {g h}

theorem scalar_law (m : GR.Metric g h) :
    Jet.PatchScalar.claim (sumOp _) (axes _) (tableOf g) (ricciForm D g h)
      (traceForm D g h) := by
  have inv := ((inverse_table g h).mpr m).2
  exact Jet.PatchScalar.applyTo _ _ _ (tableOf h) _ _ laws.patch_scalar
    (Jet.standard_frame laws _) inv (traced D g h laws).1 (Jet.compute_scalar _ _)

/-- The geometric clauses hold for exactly one tuple of auxiliary fields. -/
theorem geometry_iff (m : GR.Metric g h) (B : Hom (World X) Form₂)
    (F : Hom (World X) ΓSpace) (C : Hom (World X) Rate) (T : Hom (World X) Form₂)
    (z : Hom (World X) line) :
    (B = Coordinates.form (tableOf g) ∧ Jet.ConnectionLinear.valid F ∧ Relative.Symmetric F ∧
      IsParallel B F ∧ Jet.Measured.valid F (displaced F) C ∧ Contracts C T ∧ Raises B T z) ↔
    B = Coordinates.form (tableOf g) ∧ F = connectionOf D g h ∧ C = riemannOf D g h ∧
      T = ricciForm D g h ∧ z = traceForm D g h := by
  have linear := (extended D g h laws).1.1
  have trace := traced D g h laws
  constructor
  · rintro ⟨rfl,l,s,p,c,t,r⟩
    obtain rfl := (connection_iff D m linear F).mp ⟨l,s,p⟩
    obtain rfl := (measured_iff D g h laws C).mp c
    obtain rfl := (Families.contracts_iff trace.2 T).mp t
    exact ⟨rfl,rfl,rfl,rfl,
      (Families.raises_iff trace.1 (scalar_law D laws m) z).mp r⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨l,s,p⟩ := (connection_iff D m linear _).mpr rfl
    exact ⟨rfl,l,s,p,(measured_iff D g h laws _).mpr rfl,
      (Families.contracts_iff trace.2 _).mpr rfl,
      (Families.raises_iff trace.1 (scalar_law D laws m) _).mpr rfl⟩

end laws

section values
variable (D : Slopes X) (g h : Entries (World X))

/-- The Ricci tensor of the coordinate formulas in the ring of X × V. -/
abbrev ricciTable := GR.ricci (GR.curvature D.d (gammaOf D g h))

theorem ricci_value (i j : K) : matrixOf (ricciForm D g h) i j = ricciTable D g h i j := by
  apply scalar_ext
  intro A x
  have s (i j a : K) : (entry₃ (cubeOf (gammaOf D g h)) i j a).app x =
      evalAt x (gammaOf D g h a i j) := cubeOf_along _ (E.ident _) i j a x
  have t (i j b a : K) : (entry₄ (jetOf D (gammaOf D g h)) i j b a).app x =
      evalAt x (D.d i (gammaOf D g h a j b)) := jetOf_along D _ (E.ident _) i j b a x
  change (matrixOf (ricciForm D g h) i j).app x = _
  rw [ricciForm, ric_basis, riemannOf, connectionOf]
  simp only [curve_basis, s, t, ricciTable, GR.ricci, GR.curvature, map_sum, map_add, map_sub,
    map_mul]

theorem trace_value (m : GR.Metric g h) :
    traceForm D g h = GR.trace h (ricciTable D g h) := by
  apply scalar_ext
  intro A x
  have e (i j : K) : (entry₂ (tableOf h) i j).app x = evalAt x (h i j) :=
    congrArg (fun f : Hom (World X) line => f.app x) (tableOf_entry h i j)
  change (traceForm D g h).app x = _
  rw [traceForm, scalar_symm _ _ x fun i j => by rw [e, e, m.invSymm]]
  simp only [e, ricci_value, GR.trace, map_sum, map_mul]
  rfl

end values

theorem bilinear_value {T : Hom X Form₂} (t : Jet.RicciLinear.valid T) (p : Hom Y X)
    (v w : Hom Y V) (y : Y.space.obj A) :
    (apply₂ (T.comp p) v w).app y = ∑ i, ∑ j, Lorentz.components v y i *
      Lorentz.components w y j * evalAt (p.app y) (matrixOf T i j) := by
  have e : T = Coordinates.form (tableOf (matrixOf T)) := Families.form_linear t
  conv_lhs => rw [e, Lorentz.form_pull, Lorentz.form_gram, tableOf_along]
  rfl

/-- A bilinear equation holds on all generalized vectors when it holds on
the coordinate vectors. -/
theorem einstein_axes {T B S : Hom X Form₂} (z l k : Hom X line)
    (t : Jet.RicciLinear.valid T) (b : Jet.RicciLinear.valid B) (s : Jet.RicciLinear.valid S) :
    Einstein B T z l k S ↔ ∀ i j, matrixOf T i j + (l - halfOn X * z) * matrixOf B i j =
      k * matrixOf S i j := by
  constructor
  · intro h i j
    apply scalar_ext
    intro A x
    rw [map_add, map_mul, map_mul, map_sub, map_mul]
    exact h (E.ident X) (axis X i) (axis X j) A x
  · intro h Y p v w A y
    rw [bilinear_value t, bilinear_value b, bilinear_value s]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e := congrArg (evalAt (p.app y)) (h i j)
    rw [map_add, map_mul, map_mul, map_sub, map_mul] at e
    change _ + (l.app (p.app y) - oneHalf A * z.app (p.app y)) * _ = k.app (p.app y) * _ at e
    linear_combination (Lorentz.components v y i * Lorentz.components w y j) * e

theorem table_basis (g : Entries X) (i j : K) :
    matrixOf (Coordinates.form (tableOf g)) i j = g i j := by
  apply scalar_ext
  intro A x
  change (matrixOf (Coordinates.form (tableOf g)) i j).app x = _
  rw [matrixOf, apply₂, form_basis, tableOf_entry]
  rfl

/-- The five auxiliary fields as one map. -/
def assembled (B : Hom (World X) Form₂) (F : Hom (World X) ΓSpace) (C : Hom (World X) Rate)
    (T : Hom (World X) Form₂) (z : Hom (World X) line) : Extra X :=
  E.pair B (E.pair F (E.pair C (E.pair T z)))

theorem realizes_assembled (p : Data X) (m : Fields X) (B : Hom (World X) Form₂)
    (F : Hom (World X) ΓSpace) (C : Hom (World X) Rate) (T : Hom (World X) Form₂)
    (z : Hom (World X) line) :
    Realizes p m (assembled B F C T z) ↔
      Perfect (matrix m) ∧ B = Coordinates.form (matrix m) ∧
      Jet.ConnectionLinear.valid F ∧ Relative.Symmetric F ∧ IsParallel B F ∧
      Jet.Measured.valid F (displaced F) C ∧ Contracts C T ∧ Raises B T z ∧
      Lorentz.HasFrame B ∧ Order.Strict (apply₂ B (velocity m) (velocity m)) ∧
      Jet.RicciLinear.valid (source p) ∧
      Einstein B T z (cosmological p) (coupling p) (source p) := Iff.rfl

/-- The relative solution predicate is the coordinate Einstein equation in
the ring of X × V, with vertical derivatives, together with the causal
clauses and bilinearity of the prescribed source. -/
theorem solves_table (D : Slopes X) (laws : Jet.Certified) (p : Data X) (m : Fields X) :
    Solves p m ↔
      (∃ h : Entries (World X), GR.Metric (entry₂ (matrix m)) h ∧
        GR.Field (entry₂ (matrix m)) h (ricciTable D (entry₂ (matrix m)) h)
          (matrixOf (source p)) (halfOn (World X)) (cosmological p) (coupling p)) ∧
      Lorentz.HasFrame (Coordinates.form (matrix m)) ∧
      Order.Strict (apply₂ (Coordinates.form (matrix m)) (velocity m) (velocity m)) ∧
      Jet.RicciLinear.valid (source p) := by
  have eq := tableOf_read (matrix m)
  generalize entry₂ (matrix m) = g at eq
  have field {h : Entries (World X)} (n : GR.Metric g h)
      (s : Jet.RicciLinear.valid (source p)) :
      Einstein (Coordinates.form (tableOf g)) (ricciForm D g h) (traceForm D g h)
        (cosmological p) (coupling p) (source p) ↔
      GR.Field g h (ricciTable D g h) (matrixOf (source p)) (halfOn (World X))
        (cosmological p) (coupling p) := by
    rw [einstein_axes _ _ _ (traced D g h laws).1 (Families.form_valid _) s]
    simp only [ricci_value, table_basis, trace_value D g h n]
    rfl
  constructor
  · rintro ⟨a,pf,b,l,sy,pa,me,co,ra,fr,ob,so,ei⟩
    rw [← eq] at pf b ⊢
    obtain ⟨h,n⟩ := (perfect_table g).mp pf
    obtain ⟨e₁,-,-,e₄,e₅⟩ := (geometry_iff D laws n _ _ _ _ _).mp ⟨b,l,sy,pa,me,co,ra⟩
    rw [e₁] at fr ob ei
    rw [e₄, e₅] at ei
    exact ⟨⟨h,n,(field n so).mp ei⟩,fr,ob,so⟩
  · rintro ⟨⟨h,n,ei⟩,fr,ob,so⟩
    rw [← eq] at fr ob
    obtain ⟨b,l,sy,pa,me,co,ra⟩ := (geometry_iff D laws n _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨assembled (Coordinates.form (tableOf g)) (connectionOf D g h) (riemannOf D g h)
      (ricciForm D g h) (traceForm D g h), (realizes_assembled ..).mpr ?_⟩
    rw [← eq]
    exact ⟨(perfect_table g).mpr ⟨h,n⟩,b,l,sy,pa,me,co,ra,fr,ob,so,(field n so).mpr ei⟩

#print axioms geometry_iff
#print axioms solves_table
end
end ToposProof.Gravity.Relative
