import comparison.FamilyCovariance
import GR.NaturalComparison

/-! On ℝ⁴ every preferred chart is the identity. Hence a matching family of
components is one family of functions on ℝ⁴, and the Lorentz solutions of the
atlas are the ordinary solutions. Diffeomorphisms of ℝ⁴ act on both sides by
the same coordinate change. -/
namespace ToposProof.Gravity.Families
open GR.Smooth GR.Synthetic.Spacetime
open scoped ContDiff Manifold
noncomputable section

abbrev Flat := Ordinary Spacetime

theorem patch_whole (p : Spacetime) : Manifold.patch Label p = whole := rfl

/-- A restriction of the whole space to an open set in the same coordinates. -/
structure Trivial {V : Domain Label} (r : GR.Restriction (asPatch whole) (asPatch V)) : Prop where
  value : ∀ (g : Fn whole) (x : Point V), eval x (r.f g) = read g x.val
  jac : ∀ a i, r.J a i = (if a = i then 1 else 0 : Fn V)
  inv : ∀ a i, r.K a i = (if a = i then 1 else 0 : Fn V)

private theorem pull_plain {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {J : Label → Label → B} (h : ∀ a i, J a i = if a = i then 1 else 0)
    (t : Label → Label → A) (i j : Label) : GR.pull f J t i j = f (t i j) := by
  simp only [GR.pull, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, mul_ite, mul_one, mul_zero]

private theorem vec_plain {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K : Label → Label → B} (h : ∀ a i, K a i = if a = i then 1 else 0)
    (z : Label → A) (i : Label) : ∑ a, K i a * f (z a) = f (z i) := by
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

namespace Trivial
variable {V : Domain Label} {r : GR.Restriction (asPatch whole) (asPatch V)} (h : Trivial r)
include h

theorem tensor (t : Label → Label → Fn whole) (i j : Label) (x : Point V) :
    eval x (GR.pull r.f r.J t i j : Fn V) = read (t i j) x.val := by
  rw [← h.value]
  exact congrArg (eval x) (pull_plain (A := Fn whole) (B := Fn V) r.f h.jac t i j)

theorem vector (z : Label → Fn whole) (i : Label) (x : Point V) :
    eval x (r.vec z i : Fn V) = read (z i) x.val := by
  rw [← h.value]
  exact congrArg (eval x) (vec_plain (A := Fn whole) (B := Fn V) r.f h.inv z i)
end Trivial

theorem common_mem (p q v : Spacetime) : v ∈ (Manifold.common Label p q).carrier :=
  ⟨trivial, trivial⟩

theorem change_jac (p q : Spacetime) (a i : Label) :
    (Manifold.change Label p q).jac a i = if a = i then 1 else 0 := by
  refine ext fun x => ?_
  rw [Map.jac_apply]
  change fderiv ℝ (_root_.id : Spacetime → Spacetime) x.val (dir i) a = _
  rw [fderiv_id]
  simp [dir, Pi.single_apply, apply_ite (eval x)]

theorem left_plain (e : Spacetime × Spacetime) :
    Trivial (V := Manifold.common Label e.1 e.2) (Flat.left e) where
  value g x := restr_apply (U := whole) (fun _ _ => trivial) g x
  jac _ _ := rfl
  inv _ _ := rfl

theorem right_plain (e : Spacetime × Spacetime) :
    Trivial (V := Manifold.common Label e.1 e.2) (Flat.right e) where
  value g x := by
    refine ((Manifold.change Label e.1 e.2).pull_apply _ x).trans ?_
    exact restr_apply (U := whole) (fun _ _ => trivial) g _
  jac a i := by
    let F := Manifold.change Label e.1 e.2
    change ∑ k, F.pullback (if a = k then 1 else 0) * F.jac k i = _
    simp only [F, change_jac, apply_ite (Manifold.change Label e.1 e.2).pullback, map_one,
      map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  inv a i := by
    let F := Manifold.change Label e.1 e.2
    change ∑ k, F.pullback ((Manifold.change Label e.2 e.1).jac a k) *
      F.pullback (if k = i then 1 else 0) = _
    simp only [F, change_jac, apply_ite (Manifold.change Label e.1 e.2).pullback, map_one,
      map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The components of a matching family are the same in every chart. -/
theorem scalar_const (s : Flat.Scalar) (p q : Spacetime) :
    read (s.val p) = read (s.val q) := by
  funext v
  have h := congrArg (eval (U := Manifold.common Label p q) ⟨v, common_mem p q v⟩)
    (s.property (p, q))
  exact ((left_plain (p, q)).value _ _).symm.trans (h.trans ((right_plain (p, q)).value _ _))

theorem tensor_const (t : Flat.Tensor) (p q : Spacetime) (i j : Label) :
    read (t.val p i j) = read (t.val q i j) := by
  funext v
  have h := congrArg (eval (U := Manifold.common Label p q) ⟨v, common_mem p q v⟩)
    (congrFun (congrFun (t.property (p, q)) i) j)
  exact ((left_plain (p, q)).tensor _ i j _).symm.trans
    (h.trans ((right_plain (p, q)).tensor _ i j _))

theorem vector_const (z : Flat.Vector) (p q : Spacetime) (i : Label) :
    read (z.val p i) = read (z.val q i) := by
  funext v
  have h := congrArg (eval (U := Manifold.common Label p q) ⟨v, common_mem p q v⟩)
    (congrFun (z.property (p, q)) i)
  exact ((left_plain (p, q)).vector _ i _).symm.trans
    (h.trans ((right_plain (p, q)).vector _ i _))

/-- The components of the fields, read in the chart at the origin. -/
def readScalar (s : Flat.Scalar) : Spacetime → ℝ := read (s.val 0)
def readTensor (t : Flat.Tensor) (i j : Label) : Spacetime → ℝ := read (t.val 0 i j)
def readVector (z : Flat.Vector) (i : Label) : Spacetime → ℝ := read (z.val 0 i)

theorem readScalar_at (s : Flat.Scalar) (p : Spacetime) : read (s.val p) = readScalar s :=
  scalar_const s p 0
theorem readTensor_at (t : Flat.Tensor) (p : Spacetime) (i j : Label) :
    read (t.val p i j) = readTensor t i j := tensor_const t p 0 i j
theorem readVector_at (z : Flat.Vector) (p : Spacetime) (i : Label) :
    read (z.val p i) = readVector z i := vector_const z p 0 i

def flatScalars : Flat.Scalar ≃ {f : Spacetime → ℝ // ContDiff ℝ ∞ f} where
  toFun s := ⟨readScalar s, read_smooth _⟩
  invFun f := ⟨fun _ => lift f.val f.property, fun e => ext fun x =>
    ((left_plain e).value _ x).trans ((right_plain e).value _ x).symm⟩
  left_inv s := Subtype.ext <| funext fun p => read_injective (scalar_const s 0 p)
  right_inv _ := rfl

def flatTensors : Flat.Tensor ≃
    {g : Label → Label → Spacetime → ℝ // ∀ i j, ContDiff ℝ ∞ (g i j)} where
  toFun t := ⟨readTensor t, fun _ _ => read_smooth _⟩
  invFun g := ⟨fun _ i j => lift (g.val i j) (g.property i j), fun e =>
    funext fun i => funext fun j => ext fun x =>
      let t (i j : Label) := lift (g.val i j) (g.property i j)
      ((left_plain e).tensor t i j x).trans ((right_plain e).tensor t i j x).symm⟩
  left_inv t := Subtype.ext <| funext fun p => funext fun i => funext fun j =>
    read_injective (tensor_const t 0 p i j)
  right_inv _ := rfl

def flatVectors : Flat.Vector ≃ {u : Label → Spacetime → ℝ // ∀ i, ContDiff ℝ ∞ (u i)} where
  toFun z := ⟨readVector z, fun _ => read_smooth _⟩
  invFun u := ⟨fun _ i => lift (u.val i) (u.property i), fun e =>
    funext fun i => ext fun x =>
      let z (i : Label) := lift (u.val i) (u.property i)
      ((left_plain e).vector z i x).trans ((right_plain e).vector z i x).symm⟩
  left_inv z := Subtype.ext <| funext fun p => funext fun i =>
    read_injective (vector_const z 0 p i)
  right_inv _ := rfl

section solutions
variable (Λ κ : Flat.Scalar) (S : Flat.Tensor)

theorem half_value (M : Flat.Geometry) (p : Spacetime) : M.half p = C whole (1/2) := by
  apply read_injective
  funext v
  have h : read (M.half p) v + read (M.half p) v = 1 := congrFun (congrArg read (M.two p)) v
  change read (M.half p) v = 1/2
  linarith

theorem pair_value (g : Flat.Tensor) (z : Flat.Vector) (p : Spacetime) (x : Point whole) :
    eval x ((GR.Atlas.pair g z z).val p : Fn whole) =
      ∑ i, ∑ j, read (z.val p i) x.val * read (z.val p j) x.val * read (g.val p i j) x.val := by
  let t (i j : Label) : Fn whole := g.val p i j
  let w (i : Label) : Fn whole := z.val p i
  change eval x (∑ i, ∑ j, w i * w j * t i j) = _
  simp only [map_sum, map_mul]
  rfl

/-- The three conditions in one chart are the ordinary conditions on ℝ⁴. -/
theorem solves_at (M : Flat.Geometry) (z : Flat.Vector) (p : Spacetime) :
    Solves (readScalar Λ) (readScalar κ) (readTensor S) (readTensor M.g) (readVector z) ↔
    (∀ v, GR.Synthetic.Signature fun ij => read (M.g.val p ij.1 ij.2) v) ∧
    (∀ v, ∑ i, ∑ j, read (z.val p i) v * read (z.val p j) v * read (M.g.val p i j) v < 0) ∧
    GR.Field (A := Fn whole) (M.g.val p) (M.h p)
      (GR.ricci (GR.curvature d (GR.christoffel d (M.g.val p) (M.h p) (C whole (1/2)))))
      (S.val p) (C whole (1/2)) (Λ.val p) (κ.val p) := by
  have m : GR.Metric (A := Fn whole) (M.g.val p) (M.h p) := M.metric p
  have k := field_iff m (Λ.val p) (κ.val p) (S.val p)
  have t (T : Flat.Tensor) : readTensor T = fun i j => read (T.val p i j) :=
    funext fun i => funext fun j => (readTensor_at T p i j).symm
  rw [← readScalar_at Λ p, ← readScalar_at κ p, t S, t M.g,
    show readVector z = fun i => read (z.val p i) from
      funext fun i => (readVector_at z p i).symm]
  exact ⟨fun s => ⟨s.lorentz, s.timelike, k.mpr s.einstein⟩, fun s =>
    ⟨fun i j v => congrFun (congrArg read (m.symm i j)) v, s.1, s.2.1, k.mp s.2.2⟩⟩

theorem flat_solves_iff (M : Flat.Geometry) (z : Flat.Vector) :
    (Lorentz M ∧ Timelike M z ∧ M.einsteinTensor Λ = Flat.scale κ S) ↔
    Solves (readScalar Λ) (readScalar κ) (readTensor S) (readTensor M.g) (readVector z) := by
  rw [M.field_iff]
  constructor
  · rintro ⟨l, t, e⟩
    refine (solves_at Λ κ S M z 0).mpr ⟨fun v => l 0 (pt v), fun v => ?_, ?_⟩
    · exact (pair_value M.g z 0 (pt v)).symm.trans_lt (t 0 (pt v))
    · have k := e 0
      rw [half_value M 0] at k
      exact k
  · intro s
    refine ⟨fun p x => ((solves_at Λ κ S M z p).mp s).1 x.val, fun p x => ?_, fun p => ?_⟩
    · exact (pair_value M.g z p x).trans_lt (((solves_at Λ κ S M z p).mp s).2.1 x.val)
    · rw [half_value M p]
      exact ((solves_at Λ κ S M z p).mp s).2.2

/-- Smooth solutions of the equation in the coordinates of ℝ⁴. -/
abbrev Coordinate (Λ κ : Spacetime → ℝ) (S : Label → Label → Spacetime → ℝ) :=
  {z : (Label → Label → Spacetime → ℝ) × (Label → Spacetime → ℝ) //
    (∀ i j, ContDiff ℝ ∞ (z.1 i j)) ∧ (∀ i, ContDiff ℝ ∞ (z.2 i)) ∧ Solves Λ κ S z.1 z.2}

/-- The components of a solution in the atlas. -/
def components (z : SmoothSpacetimes Λ κ S) :
    Coordinate (readScalar Λ) (readScalar κ) (readTensor S) :=
  ⟨(readTensor z.val.1.g, readVector z.val.2), fun _ _ => read_smooth _, fun _ => read_smooth _,
    (flat_solves_iff Λ κ S _ _).mp z.property⟩

theorem components_injective : Function.Injective (components Λ κ S) := by
  intro z w h
  have e := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext
    (GR.Atlas.Geometry.determine (flatTensors.injective (Subtype.ext (congrArg Prod.fst e))))
    (flatVectors.injective (Subtype.ext (congrArg Prod.snd e))))

theorem components_surjective : Function.Surjective (components Λ κ S) := by
  rintro ⟨⟨g, u⟩, hg, hu, s⟩
  let G (i j : Label) := lift (g i j) (hg i j)
  obtain ⟨h, m⟩ := metric_of_lorentz (g := G) (fun i j => read_injective (funext (s.symm i j)))
    s.lorentz
  let M : Flat.Geometry := {
    g := flatTensors.symm ⟨g, hg⟩
    h := fun _ => h
    metric := fun _ => m
    half := fun _ => C whole (1/2)
    two := fun _ => read_injective (funext fun _ => add_halves (1:ℝ)) }
  exact ⟨⟨(M, flatVectors.symm ⟨u, hu⟩), (flat_solves_iff Λ κ S _ _).mpr s⟩, rfl⟩

/-- Solutions in the standard atlas of ℝ⁴ are ordinary solutions. -/
def coordinates : SmoothSpacetimes Λ κ S ≃
    Coordinate (readScalar Λ) (readScalar κ) (readTensor S) :=
  Equiv.ofBijective (components Λ κ S) ⟨components_injective Λ κ S, components_surjective Λ κ S⟩

theorem coordinates_val (z : SmoothSpacetimes Λ κ S) :
    (coordinates Λ κ S z).val = (readTensor z.val.1.g, readVector z.val.2) := rfl
end solutions

section naturality
variable (e : Spacetime ≃ₘ⟮𝓘(ℝ, Label → ℝ), 𝓘(ℝ, Label → ℝ)⟯ Spacetime)

/-- The coordinate change given by a diffeomorphism of ℝ⁴. -/
def ofDiffeomorph : Change where
  map a v := e v a
  inv a v := e.symm v a
  smooth := contDiff_pi.mp (contMDiff_iff_contDiff.mp e.contMDiff)
  smooth_inv := contDiff_pi.mp (contMDiff_iff_contDiff.mp e.symm.contMDiff)
  left v i := congrFun (e.symm_apply_apply v) i
  right v i := congrFun (e.apply_symm_apply v) i

def regionPoint (v : Spacetime) : Point (region e 0 0) := ⟨v, trivial, trivial⟩

theorem push_dir (φ : Change) (v : Spacetime) (a i : Label) :
    φ.chartMap.push (pt v) (dir i) a = partialD i (φ.map a) v := by
  rw [← Map.jac_apply]
  exact congrFun (φ.read_jac a i) v

theorem pairing_dir (g : Label → Label → Fn whole) (v : Spacetime) (i j : Label) :
    pairing g (pt v) (dir i) (dir j) = read (g i j) v := by
  simp only [pairing, dir, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem pairing_push (φ : Change) (g : Label → Label → Fn whole) (v : Spacetime) (i j : Label) :
    pairing g (pt (φ.fn v)) (φ.chartMap.push (pt v) (dir i)) (φ.chartMap.push (pt v) (dir j)) =
      φ.onTensor (fun i j => read (g i j)) i j v := by
  simp only [pairing, push_dir]
  rfl

theorem scalar_natural (Λ : Flat.Scalar) :
    readScalar (scalarAlong (rechart e) Λ) = (ofDiffeomorph e).onScalar (readScalar Λ) := by
  funext v
  have h := congrFun (scalar_pull e (ordinaryScalar.symm Λ)) v
  have a : read ((scalarAlong (rechart e) Λ).val v) v =
      read ((ordinaryScalar (ordinaryScalar.symm Λ)).val (e v)) (e v) := h
  rw [Equiv.apply_symm_apply] at a
  exact (congrFun (readScalar_at _ v) v).symm.trans
    (a.trans (congrFun (readScalar_at Λ (e v)) (e v)))

theorem tensor_natural (S : Flat.Tensor) :
    readTensor (sourceAlong (rechart e) S) = (ofDiffeomorph e).onTensor (readTensor S) := by
  funext i j v
  have h := covariant_pull e 0 0 ((ordinaryBilinear Label Spacetime).symm S) (regionPoint e v)
    (dir i) (dir j)
  rw [Equiv.apply_symm_apply] at h
  exact (pairing_dir _ v i j).symm.trans (h.trans (pairing_push (ofDiffeomorph e) _ v i j))

theorem metric_natural (M : Flat.Geometry) :
    readTensor (metricAlong (rechart e) M).g = (ofDiffeomorph e).onTensor (readTensor M.g) := by
  funext i j v
  have h := metric_pull e 0 0 ((ordinaryMetric Label Spacetime).symm M) (regionPoint e v)
    (dir i) (dir j)
  rw [Equiv.apply_symm_apply] at h
  exact (pairing_dir _ v i j).symm.trans (h.trans (pairing_push (ofDiffeomorph e) _ v i j))

theorem push_inverse (φ : Change) (v w : Spacetime) :
    φ.symm.chartMap.push (pt (φ.fn v)) (φ.chartMap.push (pt v) w) = w := by
  refine (Map.push_comp φ.chartMap φ.symm.chartMap (pt v) w).symm.trans ?_
  refine Eq.trans ?_ (Map.push_id (pt v) w)
  unfold Map.push
  rw [show (φ.symm.chartMap.comp φ.chartMap).fn = (Map.id whole).fn from funext φ.fn_left]

theorem vector_natural (z : Flat.Vector) :
    readVector (vectorAlong (rechart e) z) = (ofDiffeomorph e).onVector (readVector z) := by
  funext i v
  let φ := ofDiffeomorph e
  have h := vector_pull e 0 0 (ordinaryField.symm z) (regionPoint e v)
  have a : φ.chartMap.push (pt v) (fun i => readVector (vectorAlong (rechart e) z) i v) =
      fun i => readVector (ordinaryField (ordinaryField.symm z)) i (φ.fn v) := h
  rw [Equiv.apply_symm_apply] at a
  have b := congrFun (congrArg (φ.symm.chartMap.push (pt (φ.fn v))) a) i
  rw [push_inverse, Map.push_expand] at b
  refine b.trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [mul_comm]
  exact congrArg (· * _) (congrFun (φ.symm.read_jac i c) (φ.fn v))

variable (Λ κ : Flat.Scalar) (S : Flat.Tensor)

/-- The action of a diffeomorphism on atlas solutions is the pullback of
their components. -/
theorem coordinates_natural (z : SmoothSpacetimes Λ κ S) :
    (coordinates _ _ _ (ordinaryTransfer (rechart e) Λ κ S z)).val =
      ((ofDiffeomorph e).onTensor (coordinates Λ κ S z).val.1,
        (ofDiffeomorph e).onVector (coordinates Λ κ S z).val.2) :=
  Prod.ext (metric_natural e z.val.1) (vector_natural e z.val.2)
end naturality

#print axioms coordinates
#print axioms scalar_natural
#print axioms tensor_natural
#print axioms coordinates_natural
end
end ToposProof.Gravity.Families
