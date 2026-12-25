import comparison.FamilySolutions
import comparison.FamilyActions

/-! A change of spacetime coordinates φₚ depending on the parameter acts on X × V
by (x,v) ↦ (x,φₓ(v)). Its infinitesimal steps define the push of vectors. The
pulled-back metric and observer are characterized by this push alone, and
correspond to the ordinary pullback of each member of the family. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul
noncomputable section

variable {J : Type} [Fintype J] {P : Domain J} {Y : Sheaf} {A : Stage}

namespace ParamChange
variable (φ : ParamChange P)

/-- The map (x,v) ↦ (x,φₓ(v)) of X × V. -/
def shear : Hom (Whole P) (Whole P) := E.pair (E.fst (Param P) V) (vector φ.mapF)

theorem shear_vertical : E.comp φ.shear (E.fst (Param P) V) = E.fst (Param P) V := rfl

theorem join_shear : (join P).comp φ.shear =
    (sampledMap (realizeMap φ.totalMap)).comp (join P) := by
  apply Morph.ext
  intro A z
  apply Sample.ext
  intro W ψ
  apply Subtype.ext
  funext l
  let x := ((join P).app z).val W ψ
  cases l with
  | inl j =>
    have k : φ.totalMap.pullback (coord (total P) (.inl j)) = coord (total P) (.inl j) := by
      apply GR.Smooth.ext
      intro y
      rw [Map.pull_apply]
      rfl
    change (z.1.val W ψ).val j =
      W.alg.act x.property (φ.totalMap.pullback (coord (total P) (.inl j)))
    rw [k]
    exact (W.alg.projections x.property (.inl j)).symm
  | inr a =>
    have e : (Coordinates.read (vector φ.mapF) a).app z = ev z (φ.mapF a) := by
      rw [vector, Coordinates.entry]
      rfl
    refine (congrArg (fun r : R.obj A => r.val W ψ) e).trans ?_
    obtain ⟨f,hf⟩ := (smoothEquiv _).surjective (φ.mapF a)
    rw [← hf, ev_sample]
    have k : f = φ.totalMap.pullback (coord (total P) (.inr a)) := by
      apply GR.Smooth.ext
      intro y
      rw [Map.pull_apply]
      refine Eq.trans ?_ (ext_val _ y).symm
      have hk : (smoothEquiv (total P)).symm (φ.smooth a).function = f :=
        (congrArg (smoothEquiv (total P)).symm hf.symm).trans (RingEquiv.symm_apply_apply _ f)
      exact congrArg (GR.Smooth.eval y) hk.symm
    rw [k]
    rfl

theorem shear_ev (z : (Whole P).space.obj A) (f : Functions (total P)) :
    ev (φ.shear.app z) f = ev z (φ.pull f) := by
  have e : (join P).app (φ.shear.app z) =
      (sampledMap (realizeMap φ.totalMap)).app ((join P).app z) :=
    congrArg (fun h : Hom (Whole P) (Plain (total P)) => h.app z) φ.join_shear
  change atPlot ((join P).app (φ.shear.app z)) f = _
  rw [e]
  obtain ⟨f,rfl⟩ := (smoothEquiv _).surjective f
  have k : φ.pull (smoothEquiv _ f) =
      GR.Synthetic.restrict (realizeMap φ.totalMap) (smoothEquiv _ f) := by
    rw [restrict_smooth]
    exact congrArg (fun g => smoothEquiv _ (φ.totalMap.pullback g))
      ((smoothEquiv (total P)).symm_apply_apply f)
  rw [k]
  rfl

variable [DecidableEq J]

/-- The derivative of φₓ at v applied to a vector. -/
def push (p : Hom Y (Whole P)) (u : Hom Y V) : Hom Y V :=
  tabulate fun a => ⟨fun y => ∑ i, (Coordinates.read u i).app y * ev (p.app y) (D i (φ.mapF a)), by
    intro A B ψ y
    change subst ψ (∑ i, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    refine congrArg₂ (· * ·) ((Coordinates.read u i).natural ψ y) ?_
    have e := ((scalars P (D i (φ.mapF a))).comp p).natural ψ y
    exact e⟩

theorem push_read (p : Hom Y (Whole P)) (u : Hom Y V) (a : K) (y : Y.space.obj A) :
    (Coordinates.read (φ.push p u) a).app y =
      ∑ i, (Coordinates.read u i).app y * ev (p.app y) (D i (φ.mapF a)) := by
  rw [push, Coordinates.entry]

/-- An infinitesimal step in the direction u is carried to a step along the push. -/
def Pushes (p : Hom Y (Whole P)) (u w : Hom Y V) : Prop :=
  ∀ {Z : Sheaf} (s : Hom Z Y) (h : Hom Z delta),
    φ.shear.comp (Relative.step (p.comp s) (u.comp s) h) =
      Relative.step (φ.shear.comp (p.comp s)) (w.comp s) h

omit [DecidableEq J] in
theorem shear_read (z : (Whole P).space.obj A) (a : K) :
    Labels.coords (Y := line) (φ.shear.app z).2 a = ev z (φ.mapF a) := by
  change (Coordinates.read (vector φ.mapF) a).app z = _
  rw [vector, Coordinates.entry]
  rfl

theorem pushes (p : Hom Y (Whole P)) (u : Hom Y V) : φ.Pushes p u (φ.push p u) := by
  intro Z s h
  apply Morph.ext
  intro A z
  refine Prod.ext rfl (Labels.coords_ext (Y := line) fun a => ?_)
  refine (φ.shear_read _ a).trans ?_
  rw [step_ev]
  have e : (Coordinates.read (Jet.advance (Relative.two (φ.shear.comp (p.comp s))) h
      ((φ.push p u).comp s)) a).app z =
      (Coordinates.read (Relative.two (φ.shear.comp (p.comp s))) a).app z +
        inc.app (h.app z) * (Coordinates.read ((φ.push p u).comp s) a).app z := by
    rw [Jet.advance, Coordinates.entry]
  refine Eq.trans ?_ e.symm
  have b : (Coordinates.read (Relative.two (φ.shear.comp (p.comp s))) a).app z =
      ev ((p.comp s).app z) (φ.mapF a) := φ.shear_read _ a
  have c : (Coordinates.read ((φ.push p u).comp s) a).app z = _ := φ.push_read p u a (s.app z)
  rw [b, c]
  rfl

theorem pushes_iff (p : Hom Y (Whole P)) (u w : Hom Y V) :
    φ.Pushes p u w ↔ w = φ.push p u := by
  constructor
  · intro m
    apply Coordinates.ext
    intro a
    let b : Hom Y line := plus.comp (E.pair (Coordinates.read w a)
      (negate.comp (Coordinates.read (φ.push p u) a)))
    have null : b = zero.comp (E.bang Y) := by
      apply Scalar.cancel
      intro Z s h
      apply Morph.ext
      intro A z
      have e := (m s h).symm.trans (φ.pushes p u s h)
      have k := congrArg (fun q : Hom Z (Whole P) =>
        (Coordinates.read (Relative.two q) a).app z) e
      change (Coordinates.read (Jet.advance _ h (w.comp s)) a).app z =
        (Coordinates.read (Jet.advance _ h ((φ.push p u).comp s)) a).app z at k
      rw [Jet.advance, Jet.advance, Coordinates.entry, Coordinates.entry] at k
      have q := add_left_cancel k
      change inc.app (h.app z) * ((Coordinates.read w a).app (s.app z) +
        -(Coordinates.read (φ.push p u) a).app (s.app z)) = 0
      rw [mul_add, mul_neg]
      exact add_neg_eq_zero.mpr q
    apply Morph.ext
    intro A y
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg]
    exact congrArg (fun f : Hom Y line => f.app y) null
  · rintro rfl
    exact φ.pushes p u

/-- The fields m' are the pullback of m along the change of coordinates: pairings
agree on pushed vectors, and the observer is carried to the observer. -/
def Pulls (m m' : Relative.Fields (Param P)) : Prop :=
  (∀ {Y : Sheaf} (p : Hom Y (Whole P)) (v w : Hom Y V),
    apply₂ ((form (Relative.matrix m')).comp p) v w =
      apply₂ ((form (Relative.matrix m)).comp (φ.shear.comp p)) (φ.push p v) (φ.push p w)) ∧
  ∀ {Y : Sheaf} (p : Hom Y (Whole P)),
    φ.push p ((Relative.velocity m').comp p) = (Relative.velocity m).comp (φ.shear.comp p)

theorem jacobian_back (a b : K) :
    ∑ i, φ.pull (D i (φ.invF a)) * D b (φ.mapF i) = if a = b then 1 else 0 := by
  let M : _root_.Matrix K K (Functions (total P)) := Matrix.of fun a i => D i (φ.mapF a)
  let N : _root_.Matrix K K (Functions (total P)) := Matrix.of fun i b => φ.pull (D b (φ.invF i))
  have e : M * N = 1 := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact φ.jacobian_total a b
  have k : (N * M) a b = (1 : _root_.Matrix K K (Functions (total P))) a b := by
    rw [mul_eq_one_comm.mp e]
  rw [Matrix.mul_apply, Matrix.one_apply] at k
  exact k

theorem push_injective (p : Hom Y (Whole P)) {u w : Hom Y V} (e : φ.push p u = φ.push p w) :
    u = w := by
  have back (u : Hom Y V) (b : K) {A : Stage} (y : Y.space.obj A) :
      ∑ a, (Coordinates.read (φ.push p u) a).app y * ev (p.app y) (φ.pull (D a (φ.invF b))) =
        (Coordinates.read u b).app y := by
    have inv (i : K) : ∑ a, D i (φ.mapF a) * φ.pull (D a (φ.invF b)) =
        if b = i then 1 else 0 :=
      (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans (φ.jacobian_back b i)
    have k (i : K) := congrArg (ev (p.app y)) (inv i)
    simp only [map_sum, map_mul, apply_ite (ev (p.app y)), map_one, map_zero] at k
    simp only [push_read, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  apply Coordinates.ext
  intro b
  apply Morph.ext
  intro A y
  rw [← back u b y, ← back w b y, e]

theorem pulls_unique {m a b : Relative.Fields (Param P)} (ha : φ.Pulls m a) (hb : φ.Pulls m b) :
    a = b := by
  have g : Relative.matrix a = Relative.matrix b := by
    apply Coordinates.ext
    intro i
    apply Coordinates.ext
    intro j
    apply Morph.ext
    intro A x
    have e := (ha.1 (E.ident _) (axis _ i) (axis _ j)).trans
      (hb.1 (E.ident _) (axis _ i) (axis _ j)).symm
    have k := congrArg (fun f : Hom (Whole P) line => f.app x) e
    exact (form_basis _ i j x).symm.trans (k.trans (form_basis _ i j x))
  have u : Relative.velocity a = Relative.velocity b :=
    φ.push_injective (E.ident _) ((ha.2 (E.ident _)).trans (hb.2 (E.ident _)).symm)
  exact congrArg₂ (E.pair (X := Whole P) (A := Four.Matrix) (B := V)) g u

/-- The tensor law, with both Jacobians, is the pairing of pushed vectors. -/
theorem pairing_pull (g g' : Matrix₂ (total P))
    (e : ∀ i j, g' i j = ∑ a, ∑ b, D i (φ.mapF a) * D j (φ.mapF b) * φ.pull (g a b))
    (p : Hom Y (Whole P)) (v w : Hom Y V) :
    apply₂ ((form (metric g')).comp p) v w =
      apply₂ ((form (metric g)).comp (φ.shear.comp p)) (φ.push p v) (φ.push p w) := by
  apply Morph.ext
  intro A y
  rw [form_values, form_values]
  have k (a b : K) : ev ((φ.shear.comp p).app y) (g a b) = ev (p.app y) (φ.pull (g a b)) :=
    φ.shear_ev _ _
  simp only [Lorentz.components, push_read, k, e, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => rfl]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem vector_pull (u u' : K → Functions (total P))
    (e : ∀ i, u' i = ∑ a, φ.pull (D a (φ.invF i)) * φ.pull (u a)) (p : Hom Y (Whole P)) :
    φ.push p ((vector u').comp p) = (vector u).comp (φ.shear.comp p) := by
  have ring_law (a : K) : ∑ i, u' i * D i (φ.mapF a) = φ.pull (u a) := by
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    have step (b : K) : ∑ i, φ.pull (D b (φ.invF i)) * φ.pull (u b) * D i (φ.mapF a) =
        (if a = b then 1 else 0) * φ.pull (u b) := by
      rw [← φ.jacobian_total a b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [step, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have at_ (u : K → Functions (total P)) (q : Hom Y (Whole P)) (i : K) {A : Stage}
      (y : Y.space.obj A) :
      (Coordinates.read ((vector u).comp q) i).app y = ev (q.app y) (u i) := by
    change (Coordinates.read (vector u) i).app (q.app y) = _
    rw [vector, Coordinates.entry]
    rfl
  apply Coordinates.ext
  intro a
  apply Morph.ext
  intro A y
  rw [push_read, at_]
  simp only [at_]
  refine Eq.trans ?_ ((congrArg (ev (p.app y)) (ring_law a)).trans (φ.shear_ev _ _).symm)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm

/-- Members of a pulled-back pair of fields are the ordinary pullbacks. -/
theorem pulls_iff (m m' : Relative.Fields (Param P)) :
    φ.Pulls m m' ↔ (fields P m').val = changed φ (fields P m).val := by
  have make (m : Relative.Fields (Param P)) : ∃ n, φ.Pulls m n ∧
      (fields P n).val = changed φ (fields P m).val := by
    let z := fields P m
    let n : SmoothFields P := ⟨changed φ z.val,
      φ.smooth_tensor z.property.1, φ.smooth_vector z.property.2⟩
    refine ⟨(fields P).symm n, ?_, by rw [Equiv.apply_symm_apply]⟩
    have em : m = writeFields z := ((fields P).symm_apply_apply m).symm
    rw [em]
    constructor
    · intro Y p v w
      exact φ.pairing_pull _ _ (φ.tensor_function z.property.1) p v w
    · intro Y p
      exact φ.vector_pull _ _ (φ.vector_function z.property.2) p
  obtain ⟨n,hn,en⟩ := make m
  constructor
  · intro h
    rw [φ.pulls_unique h hn, en]
  · intro e
    have k : m' = n := (fields P).injective (Subtype.ext (e.trans en.symm))
    rw [k]
    exact hn

/-- The same push transports every prescribed field. -/
theorem data_pulls (D : Prescribed P) :
    Relative.cosmological (dataOf (D.change φ)) =
        (Relative.cosmological (dataOf D)).comp φ.shear ∧
      Relative.coupling (dataOf (D.change φ)) =
        (Relative.coupling (dataOf D)).comp φ.shear ∧
      ∀ {Y : Sheaf} (p : Hom Y (Whole P)) (v w : Hom Y V),
        apply₂ ((Relative.source (dataOf (D.change φ))).comp p) v w =
          apply₂ ((Relative.source (dataOf D)).comp (φ.shear.comp p)) (φ.push p v) (φ.push p w) := by
  have one {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f) :
      scalars P (φ.smooth_scalar h).function = (scalars P h.function).comp φ.shear := by
    apply Morph.ext
    intro A z
    rw [φ.scalar_function h]
    exact (φ.shear_ev z h.function).symm
  exact ⟨one D.smoothΛ, one D.smoothκ, fun p v w =>
    φ.pairing_pull _ _ (φ.tensor_function D.smoothS) p v w⟩

/-- Solutions are preserved and reflected by a change of spacetime coordinates. -/
theorem solves_pull (laws : Jet.Certified) (D : Prescribed P) {m m' : Relative.Fields (Param P)}
    (h : φ.Pulls m m') :
    Relative.Solves (dataOf (D.change φ)) m' ↔ Relative.Solves (dataOf D) m := by
  rw [solves_members laws, solves_members laws, (φ.pulls_iff m m').mp h]
  exact forall_congr' fun p => solves_changed φ (D := D) (fields P m).val
    (fields P m).property.1 (fields P m).property.2 p

/-- The equivalence with smooth families commutes with changes of spacetime
coordinates that may depend on the parameter. -/
theorem arrows_change (h : Relative.Checked) (laws : Jet.Certified) (D : Prescribed P)
    (w : Relative.Arrows (given D)) (w' : Relative.Arrows (given (D.change φ))) :
    φ.Pulls (Relative.value _ w) (Relative.value _ w') ↔
      arrows h laws (D.change φ) w' = Family.change φ (arrows h laws D w) := by
  rw [pulls_iff, ← arrows_val h laws, ← arrows_val h laws]
  exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

/-- Every solution arrow has exactly one pullback. -/
theorem arrows_pull (h : Relative.Checked) (laws : Jet.Certified) (D : Prescribed P)
    (w : Relative.Arrows (given D)) :
    ∃! w' : Relative.Arrows (given (D.change φ)),
      φ.Pulls (Relative.value _ w) (Relative.value _ w') := by
  refine ⟨(arrows h laws (D.change φ)).symm (Family.change φ (arrows h laws D w)), ?_, ?_⟩
  · exact (φ.arrows_change h laws D w _).mpr (Equiv.apply_symm_apply _ _)
  · intro k e
    apply (arrows h laws (D.change φ)).injective
    rw [Equiv.apply_symm_apply]
    exact (φ.arrows_change h laws D w k).mp e

#print axioms pushes_iff
#print axioms pulls_unique
#print axioms pulls_iff
#print axioms data_pulls
#print axioms solves_pull
#print axioms arrows_change
#print axioms arrows_pull
end ParamChange
end
end ToposProof.Gravity.Families
