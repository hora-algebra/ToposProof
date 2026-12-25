import representation.SelfExtension
import representation.Classes

/-! Finite representation type forces every indecomposable to be rigid.

A brick is a nonzero diagram whose nonzero endomorphisms are invertible. A brick
with a nontrivial self-extension can be glued to itself any number of times, and
each tower is indecomposable. An indecomposable that is not a brick has a smaller
indecomposable with a nontrivial self-extension inside the kernel of one of its
endomorphisms. Descent on the dimension then finds a brick with a nontrivial
self-extension below any indecomposable which is not rigid. The quiver has
finitely many vertices and is otherwise arbitrary, and so is the field. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits
open Parallel (VertexFinite Classes realizeFinite retract_iso)
open OppRep (zero_iff indecomposable_iff)
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q] {A B V W : OppRep K Q}

theorem isIso_iff (f : A ⟶ B) : IsIso f ↔ ∀ i, Function.Bijective (f.app i) := by
  constructor
  · intro _ i
    exact Function.bijective_iff_has_inverse.mpr ⟨(inv f).app i,
      OppRep.Hom.at_eq (IsIso.hom_inv_id f) i, OppRep.Hom.at_eq (IsIso.inv_hom_id f) i⟩
  · intro h
    let d := OppRep.inverseIso f (fun i => Function.surjInv (h i).2)
      (fun i => Function.surjInv_eq (h i).2) (fun i => Function.leftInverse_surjInv (h i))
    exact inferInstanceAs (IsIso d.inv)

/-- A nonzero diagram whose nonzero endomorphisms are invertible. -/
def Brick (B : OppRep K Q) : Prop := ¬ IsZero B ∧ ∀ f : B ⟶ B, f = 0 ∨ IsIso f

theorem Brick.indecomposable (h : Brick B) : Indecomposable B := by
  refine indecomposable_iff.mpr ⟨h.1, fun f e => (h.2 f).imp id fun iso => ?_⟩
  have := iso
  exact (cancel_epi f).mp (e.trans (Category.comp_id f).symm)

section Tower

section Layers
variable {M : Type} [AddCommGroup M] [Module K M] {n : ℕ}

/-- The layer `k` of a column, zero beyond its length. -/
def coeff (K : Type) [Field K] {M : Type} [AddCommGroup M] [Module K M] {n : ℕ} (k : ℕ) :
    (Fin n → M) →ₗ[K] M := if h : k < n then LinearMap.proj ⟨k, h⟩ else 0

/-- A column concentrated in the layer `k`. -/
def put (K : Type) [Field K] {M : Type} [AddCommGroup M] [Module K M] {n : ℕ} (k : ℕ) :
    M →ₗ[K] (Fin n → M) := if h : k < n then LinearMap.single K (fun _ => M) ⟨k, h⟩ else 0

theorem coeff_fin (k : Fin n) (x : Fin n → M) : coeff K k x = x k := by simp [coeff]

theorem coeff_big {k : ℕ} (h : n ≤ k) (x : Fin n → M) : coeff K k x = 0 := by
  simp [coeff, Nat.not_lt.mpr h]

theorem layers_ext {x y : Fin n → M} (h : ∀ k, coeff K k x = coeff K k y) : x = y :=
  funext fun k => (coeff_fin k x).symm.trans ((h k).trans (coeff_fin k y))

theorem coeff_put (k : ℕ) (h : k < n) (b : M) : coeff K k (put K k b : Fin n → M) = b := by
  simp [coeff, put, h]

theorem coeff_put_ne {k m : ℕ} (h : m ≠ k) (b : M) :
    coeff K m (put K k b : Fin n → M) = 0 := by
  by_cases hm : m < n <;> by_cases hk : k < n <;> simp [coeff, put, hm, hk, h]

end Layers

/-- `n` copies of `B`, each glued to the previous one by the cocycle `c`. -/
abbrev tower (c : Cocycle B B) (n : ℕ) : OppRep K Q where
  V i := Fin n → B.V i
  arrow {i j} a := LinearMap.pi fun k =>
    (B.arrow a).comp (LinearMap.proj k) + (c ⟨i, j, a⟩).comp (coeff K (k + 1))

variable {c : Cocycle B B} {n : ℕ}

theorem coeff_arrow {i j : Q} (a : i ⟶ j) (x : Fin n → B.V j) (k : ℕ) :
    coeff K k ((tower c n).arrow a x) =
      B.arrow a (coeff K k x) + c ⟨i, j, a⟩ (coeff K (k + 1) x) := by
  by_cases h : k < n
  · exact (coeff_fin ⟨k, h⟩ _).trans (congrArg (fun y => B.arrow a y + _)
      (coeff_fin (K := K) ⟨k, h⟩ x).symm)
  · rw [coeff_big (by omega), coeff_big (by omega), coeff_big (by omega), map_zero, map_zero,
      add_zero]

theorem tower_finite (h : VertexFinite B) : VertexFinite (tower c n) := fun i => by
  have : Module.Finite K (B.V i) := h i
  exact inferInstanceAs (Module.Finite K (Fin n → B.V i))

-- The highest nonzero layer of a morphism would trivialize the cocycle.
theorem first_layer (hb : Brick B) (hc : c ∉ LinearMap.range (coboundary B B))
    (g : B ⟶ tower c n) (k : ℕ) (hk : 1 ≤ k) (i : Q) (x : B.V i) :
    coeff K k (g.app i x) = 0 := by
  suffices h : ∀ d k, n ≤ k + d → 1 ≤ k → ∀ i x, coeff K k (g.app i x) = 0 from
    h n k (Nat.le_add_left _ _) hk i x
  intro d
  induction d with
  | zero => exact fun k h _ i x => coeff_big h _
  | succ d ih =>
    intro k h hk
    have next := ih (k + 1) (by omega) (by omega)
    have layer (m : ℕ) {i j : Q} (a : i ⟶ j) (x : B.V j) : coeff K m (g.app i (B.arrow a x)) =
        B.arrow a (coeff K m (g.app j x)) + c ⟨i, j, a⟩ (coeff K (m + 1) (g.app j x)) := by
      rw [g.commute, coeff_arrow]
    let u : B ⟶ B := ⟨fun i => (coeff K k).comp (g.app i), fun {i j} a x => by
      change coeff K k (g.app i (B.arrow a x)) = B.arrow a (coeff K k (g.app j x))
      rw [layer, next, map_zero, add_zero]⟩
    rcases hb.2 u with z | iso
    · exact fun i x => OppRep.Hom.at_eq z i x
    · exfalso
      apply hc
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      refine ⟨fun i => -((coeff K m).comp ((g.app i).comp ((inv u).app i))),
        funext fun ⟨i, j, a⟩ => LinearMap.ext fun x => ?_⟩
      have back : coeff K (m + 1) (g.app j ((inv u).app j x)) = x :=
        OppRep.Hom.at_eq (IsIso.inv_hom_id u) j x
      change B.arrow a (-(coeff K m (g.app j ((inv u).app j x)))) -
        -(coeff K m (g.app i ((inv u).app i (B.arrow a x)))) = c ⟨i, j, a⟩ x
      rw [(inv u).commute, layer, back, map_neg]
      abel

theorem bottom {i : Q} {x : Fin (n + 1) → B.V i} (h : ∀ k, 1 ≤ k → coeff K k x = 0) :
    put K 0 (coeff K 0 x) = x := by
  apply layers_ext (K := K)
  intro k
  by_cases z : k = 0
  · subst z
    exact coeff_put 0 (Nat.succ_pos n) _
  · rw [coeff_put_ne z, h k (Nat.one_le_iff_ne_zero.mpr z)]

-- An idempotent killing the bottom layer kills the layers one by one.
theorem kill (hb : Brick B) (hc : c ∉ LinearMap.range (coboundary B B))
    (f : tower c n ⟶ tower c n) (e : ∀ i x, f.app i (f.app i x) = f.app i x)
    (z : ∀ i (x : Fin n → B.V i), (∀ k, 1 ≤ k → coeff K k x = 0) → f.app i x = 0) : f = 0 := by
  suffices h : ∀ m, ∀ i (x : Fin n → B.V i), (∀ k, m + 1 ≤ k → coeff K k x = 0) →
      f.app i x = 0 from
    OppRep.Hom.ext fun i x => h n i x fun k hk => coeff_big (by omega) _
  intro m
  induction m with
  | zero => exact z
  | succ m ih =>
    intro i x hx
    by_cases hm : m + 1 < n
    · let g : B ⟶ tower c n := ⟨fun i => (f.app i).comp (put K (m + 1)), fun {i j} a b => by
        change f.app i (put K (m + 1) (B.arrow a b)) =
          (tower c n).arrow a (f.app j (put K (m + 1) b))
        rw [← f.commute, eq_comm, ← sub_eq_zero, ← map_sub]
        apply ih
        intro k hk
        rw [map_sub, coeff_arrow, coeff_put_ne (m := k + 1) (by omega), map_zero, add_zero]
        by_cases hk' : k = m + 1
        · subst hk'
          rw [coeff_put _ hm, coeff_put _ hm, sub_self]
        · rw [coeff_put_ne hk', coeff_put_ne hk', map_zero, sub_self]⟩
      have low : f.app i (x - put K (m + 1) (coeff K (m + 1) x)) = 0 := by
        apply ih
        intro k hk
        rw [map_sub]
        by_cases hk' : k = m + 1
        · subst hk'
          rw [coeff_put _ hm, sub_self]
        · rw [coeff_put_ne hk', hx k (by omega), sub_self]
      rw [map_sub, sub_eq_zero] at low
      rw [← e, low]
      exact z i _ fun k hk => first_layer hb hc g k hk i _
    · refine ih i x fun k hk => ?_
      by_cases hk' : k = m + 1
      · exact coeff_big (by omega) _
      · exact hx k (by omega)

theorem tower_indec (hb : Brick B) (hc : c ∉ LinearMap.range (coboundary B B)) :
    Indecomposable (tower c (n + 1)) := by
  apply indecomposable_iff.mpr
  constructor
  · intro h
    apply hb.1
    apply (zero_iff _).mpr
    intro i x
    exact congrFun ((zero_iff _).mp h i fun _ => x) 0
  · intro f e
    have idem := OppRep.Hom.at_eq e
    let l : B ⟶ tower c (n + 1) := ⟨fun i => put K 0, fun {i j} a b => by
      apply layers_ext (K := K)
      intro k
      rw [coeff_arrow, coeff_put_ne (m := k + 1) (by omega), map_zero, add_zero]
      by_cases z : k = 0
      · subst z
        rw [coeff_put _ (Nat.succ_pos n), coeff_put _ (Nat.succ_pos n)]
      · rw [coeff_put_ne z, coeff_put_ne z, map_zero]⟩
    have low := first_layer hb hc (l ≫ f)
    let u : B ⟶ B := ⟨fun i => (coeff K 0).comp ((l ≫ f).app i), fun {i j} a b => by
      change coeff K 0 ((l ≫ f).app i (B.arrow a b)) = B.arrow a (coeff K 0 ((l ≫ f).app j b))
      rw [(l ≫ f).commute, coeff_arrow, low _ (le_refl 1), map_zero, add_zero]⟩
    have hu (i) (b : B.V i) : f.app i (put K 0 b) = put K 0 (u.app i b) :=
      (bottom fun k hk => low k hk i b).symm
    have uu : u ≫ u = u := by
      apply OppRep.Hom.ext
      intro i b
      change coeff K 0 (f.app i (put K 0 (u.app i b))) = coeff K 0 (f.app i (put K 0 b))
      rw [← hu]
      exact congrArg (coeff K 0) (idem i _)
    rcases (indecomposable_iff.mp hb.indecomposable).2 u uu with z | o
    · left
      apply kill hb hc f idem
      intro i x hx
      rw [← bottom hx, hu, z]
      exact map_zero _
    · right
      let g : tower c (n + 1) ⟶ tower c (n + 1) :=
        ⟨fun i => LinearMap.id - f.app i, fun {i j} a x => by
          change (tower c (n + 1)).arrow a x - f.app i ((tower c (n + 1)).arrow a x) =
            (tower c (n + 1)).arrow a (x - f.app j x)
          rw [f.commute, map_sub]⟩
      have g0 : g = 0 := by
        apply kill hb hc g
        · intro i x
          change (x - f.app i x) - f.app i (x - f.app i x) = x - f.app i x
          have h : f.app i (f.app i x) = f.app i x := idem i x
          rw [map_sub, h, sub_self, sub_zero]
        · intro i x hx
          change x - f.app i x = 0
          rw [← bottom hx, hu, o]
          exact sub_self _
      exact OppRep.Hom.ext fun i x => (sub_eq_zero.mp (OppRep.Hom.at_eq g0 i x)).symm

theorem tower_dimension (hf : VertexFinite B) {i : Q} {x : B.V i} (hx : x ≠ 0) {m n : ℕ}
    (d : tower c m ≅ tower c n) : m = n := by
  have : Module.Finite K (B.V i) := hf i
  let u : (Fin m → B.V i) ≃ₗ[K] (Fin n → B.V i) :=
    LinearEquiv.ofLinearMap (d.hom.app i) (d.inv.app i)
      (LinearMap.ext (OppRep.Hom.at_eq d.inv_hom_id i))
      (LinearMap.ext (OppRep.Hom.at_eq d.hom_inv_id i))
  have h := u.finrank_eq
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul] at h
  have : Nontrivial (B.V i) := ⟨x, 0, hx⟩
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h

/-- A brick with a nontrivial self-extension gives infinitely many classes.
Neither the quiver nor the field need be finite. -/
theorem brick_infinite (hf : VertexFinite B) (hb : Brick B) (hr : ¬ Rigid B) :
    Infinite (Classes K Q) := by
  obtain ⟨c, hc⟩ : ∃ c, c ∉ LinearMap.range (coboundary B B) := by
    by_contra h
    exact hr fun c => not_not.mp (not_exists.mp h c)
  obtain ⟨i, x, hx⟩ : ∃ i, ∃ x : B.V i, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hb.1 ((zero_iff _).mpr h)
  let t (n : ℕ) : Classes K Q :=
    Quotient.mk _ (realizeFinite (tower c (n + 1)) (tower_finite hf) (tower_indec hb hc))
  refine Infinite.of_injective t fun m n h => ?_
  have d : Nonempty (realize (tower c (m + 1)) ≅ realize (tower c (n + 1))) := Quotient.exact h
  obtain ⟨k⟩ := (diagram_iso _ _).mp d
  exact Nat.succ_injective
    (tower_dimension hf hx (((quiverEquivalence K _).counitIso.app _).symm ≪≫ k))

end Tower

section Subdiagram

/-- Subspaces closed under the arrows. -/
abbrev restrictTo (A : OppRep K Q) (P : ∀ i, Submodule K (A.V i))
    (h : ∀ {i j : Q} (a : i ⟶ j), ∀ x ∈ P j, A.arrow a x ∈ P i) : OppRep K Q where
  V i := P i
  arrow a := (A.arrow a).restrict (h a)

def widen (A : OppRep K Q) {P P' : ∀ i, Submodule K (A.V i)} {h h'} (le : ∀ i, P i ≤ P' i) :
    restrictTo A P h ⟶ restrictTo A P' h' :=
  ⟨fun i => Submodule.inclusion (le i), fun _ _ => rfl⟩

theorem widen_injective {P P' : ∀ i, Submodule K (A.V i)} {h h'} (le : ∀ i, P i ≤ P' i) (i : Q) :
    Function.Injective ((widen A (h := h) (h' := h') le).app i) :=
  Submodule.inclusion_injective (le i)

abbrev image (f : A ⟶ B) : OppRep K Q :=
  restrictTo B (fun i => LinearMap.range (f.app i)) (by
    rintro i j a _ ⟨x, rfl⟩
    exact ⟨A.arrow a x, f.commute a x⟩)

abbrev kernel (f : A ⟶ B) : OppRep K Q :=
  restrictTo A (fun i => LinearMap.ker (f.app i)) (by
    intro i j a x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [f.commute, hx, map_zero])

def imageIn (f : A ⟶ B) : image f ⟶ B :=
  ⟨fun i => (LinearMap.range (f.app i)).subtype, fun _ _ => rfl⟩

def imageOut (f : A ⟶ B) : A ⟶ image f :=
  ⟨fun i => (f.app i).rangeRestrict, fun a x => Subtype.ext (f.commute a x)⟩

def kernelIn (f : A ⟶ B) : kernel f ⟶ A :=
  ⟨fun i => (LinearMap.ker (f.app i)).subtype, fun _ _ => rfl⟩

theorem image_exact (f : A ⟶ B) : ShortExact (kernelIn f) (imageOut f) where
  injective _ := Subtype.val_injective
  surjective i := (f.app i).surjective_rangeRestrict
  exact i := (Submodule.range_subtype _).trans (f.app i).ker_rangeRestrict.symm

theorem image_zero (f : A ⟶ B) (h : IsZero (image f)) : f = 0 :=
  OppRep.Hom.ext fun i x => congrArg Subtype.val ((zero_iff _).mp h i ⟨f.app i x, x, rfl⟩)

theorem image_finite (hB : VertexFinite B) (f : A ⟶ B) : VertexFinite (image f) := fun i => by
  have : Module.Finite K (B.V i) := hB i
  exact inferInstanceAs (Module.Finite K (LinearMap.range (f.app i)))

theorem kernel_finite (hA : VertexFinite A) (f : A ⟶ B) : VertexFinite (kernel f) := fun i => by
  have : Module.Finite K (A.V i) := hA i
  exact inferInstanceAs (Module.Finite K (LinearMap.ker (f.app i)))

end Subdiagram

/-- If `Ext(V, U)` vanishes, a map to `U` extends along the kernel of a map onto `V`. -/
theorem NoExt.extend {E U : OppRep K Q} (n : NoExt V U) {ι : W ⟶ E} {p : E ⟶ V}
    (x : ShortExact ι p) (r : W ⟶ U) : ∃ s : E ⟶ U, ι ≫ s = r := by
  choose l hl using fun i => (ι.app i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (x.injective i))
  choose t ht using fun i => (p.app i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (x.surjective i))
  let φ (i) : E.V i →ₗ[K] U.V i := (r.app i).comp (l i)
  have hφ (i) (w : W.V i) : φ i (ι.app i w) = r.app i w :=
    congrArg (r.app i) (LinearMap.congr_fun (hl i) w)
  obtain ⟨h, e⟩ := noExt_iff.mp n fun e => (coboundary E U φ e).comp (t e.2.1)
  have pι (i) (w : W.V i) : p.app i (ι.app i w) = 0 := by
    have m : ι.app i w ∈ LinearMap.range (ι.app i) := ⟨w, rfl⟩
    rwa [x.exact] at m
  refine ⟨⟨fun i => φ i - (h i).comp (p.app i), fun {i j} a y => ?_⟩,
    OppRep.Hom.ext fun i w => ?_⟩
  · have m : y - t j (p.app j y) ∈ LinearMap.ker (p.app j) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun (ht j) (p.app j y)).symm
    rw [← x.exact] at m
    obtain ⟨w, hw⟩ := m
    have z : coboundary E U φ ⟨i, j, a⟩ (y - t j (p.app j y)) = 0 := by
      rw [← hw, coboundary_apply, ← ι.commute, hφ, hφ, r.commute, sub_self]
    rw [map_sub, sub_eq_zero] at z
    have k := (e a (p.app j y)).trans z.symm
    rw [coboundary_apply, ← p.commute] at k
    change φ i (E.arrow a y) - h i (p.app i (E.arrow a y)) = U.arrow a (φ j y - h j (p.app j y))
    rw [map_sub, sub_eq_sub_iff_add_eq_add]
    have k' := sub_eq_sub_iff_add_eq_add.mp k
    rw [add_comm, ← k', add_comm]
  · change φ i (ι.app i w) - h i (p.app i (ι.app i w)) = r.app i w
    rw [pι, map_zero, sub_zero, hφ]

section Size
variable [Fintype Q]

/-- The total dimension. -/
def size (A : OppRep K Q) : ℕ := ∑ i, Module.finrank K (A.V i)

theorem size_mono (hB : VertexFinite B) (f : A ⟶ B) (h : ∀ i, Function.Injective (f.app i)) :
    size A ≤ size B := Finset.sum_le_sum fun i _ => by
  have : Module.Finite K (B.V i) := hB i
  exact LinearMap.finrank_le_finrank_of_injective (h i)

theorem size_epi (hA : VertexFinite A) (f : A ⟶ B) (h : ∀ i, Function.Surjective (f.app i)) :
    size B ≤ size A := Finset.sum_le_sum fun i _ => by
  have : Module.Finite K (A.V i) := hA i
  exact LinearMap.finrank_le_finrank_of_surjective (h i)

theorem size_iso (hA : VertexFinite A) (d : A ≅ B) : size A = size B := by
  have h := (isIso_iff d.hom).mp inferInstance
  have k := (isIso_iff d.inv).mp inferInstance
  exact le_antisymm (size_epi (fun i => by
    have : Module.Finite K (A.V i) := hA i
    exact Module.Finite.of_surjective _ (h i).2) d.inv fun i => (k i).2)
    (size_epi hA d.hom fun i => (h i).2)

theorem mono_iso (hB : VertexFinite B) (f : A ⟶ B) (h : ∀ i, Function.Injective (f.app i))
    (s : size B ≤ size A) : IsIso f := by
  have fB : ∀ i, Module.Finite K (B.V i) := hB
  have le (i) : Module.finrank K (A.V i) ≤ Module.finrank K (B.V i) :=
    LinearMap.finrank_le_finrank_of_injective (h i)
  have eq := (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp
    (le_antisymm (Finset.sum_le_sum fun i _ => le i) s)
  refine (isIso_iff f).mpr fun i => ⟨h i, LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj (h i), eq i (Finset.mem_univ i)]

theorem epi_iso (hA : VertexFinite A) (f : A ⟶ B) (h : ∀ i, Function.Surjective (f.app i))
    (s : size A ≤ size B) : IsIso f := by
  have fA : ∀ i, Module.Finite K (A.V i) := hA
  have fB (i) : Module.Finite K (B.V i) := Module.Finite.of_surjective _ (h i)
  have le (i) : Module.finrank K (B.V i) ≤ Module.finrank K (A.V i) :=
    LinearMap.finrank_le_finrank_of_surjective (h i)
  have eq := (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp
    (le_antisymm (Finset.sum_le_sum fun i _ => le i) s)
  exact (isIso_iff f).mpr fun i => ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (eq i (Finset.mem_univ i)).symm).mpr (h i), h i⟩

theorem kernel_smaller (hA : VertexFinite A) {f : A ⟶ B} (h : f ≠ 0) :
    size (kernel f) < size A := by
  by_contra s
  have iso := mono_iso hA (kernelIn f) (image_exact f).injective (Nat.not_lt.mp s)
  apply h
  apply OppRep.Hom.ext
  intro i x
  obtain ⟨y, rfl⟩ := ((isIso_iff _).mp iso i).2 x
  exact y.property

theorem image_smaller (hA : VertexFinite A) {f : A ⟶ A} (h : ¬ IsIso f) :
    size (image f) < size A := by
  by_contra s
  have iso := mono_iso hA (imageIn f) (fun _ => Subtype.val_injective) (Nat.not_lt.mp s)
  apply h
  refine (isIso_iff f).mpr fun i => ?_
  have : Module.Finite K (A.V i) := hA i
  have sur : Function.Surjective (f.app i) := fun x => by
    obtain ⟨⟨_, y, rfl⟩, rfl⟩ := ((isIso_iff _).mp iso i).2 x
    exact ⟨y, rfl⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr sur, sur⟩

theorem exists_least {α : Type*} (p : α → Prop) (m : α → ℕ) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → m a ≤ m b := by
  classical
  have h' : ∃ n, ∃ a, p a ∧ m a = n := h.imp' m fun a ha => ⟨a, ha, rfl⟩
  obtain ⟨a, ha, e⟩ := Nat.find_spec h'
  exact ⟨a, ha, fun b hb => e.trans_le (Nat.find_min' h' ⟨b, hb, rfl⟩)⟩

/-- A nonzero map into `N` stays nonzero after projection to an indecomposable
direct summand of `N`. -/
theorem summand {I N : OppRep K Q} (hN : VertexFinite N) (j : I ⟶ N) (hj : j ≠ 0) :
    ∃ (U : OppRep K Q) (i : U ⟶ N) (r : N ⟶ U),
      i ≫ r = 𝟙 U ∧ j ≫ r ≠ 0 ∧ VertexFinite U ∧ Indecomposable U := by
  obtain ⟨⟨U, i, r⟩, ⟨e, nz⟩, least⟩ := exists_least
    (fun t : Σ U : OppRep K Q, (U ⟶ N) × (N ⟶ U) => t.2.1 ≫ t.2.2 = 𝟙 t.1 ∧ j ≫ t.2.2 ≠ 0)
    (fun t => size t.1) ⟨⟨N, 𝟙 N, 𝟙 N⟩, Category.comp_id _, by simpa using hj⟩
  dsimp only at e nz least
  have hU : VertexFinite U := fun k => by
    have : Module.Finite K (N.V k) := hN k
    exact Module.Finite.of_surjective (r.app k)
      (Function.RightInverse.surjective (g := i.app k) (OppRep.Hom.at_eq e k))
  refine ⟨U, i, r, e, nz, hU, fun z => nz (z.eq_of_tgt _ _), fun Y Z d => ?_⟩
  have key {Y Z : OppRep K Q} (a : Y ⟶ U) (b : U ⟶ Y) (ab : a ≫ b = 𝟙 Y)
      (s : Z ⟶ U) (q : U ⟶ Z) (sq : s ≫ q = 𝟙 Z) (aq : a ≫ q = 0)
      (n : (j ≫ r) ≫ b ≠ 0) : IsZero Z := by
    have le : size U ≤ size Y := least ⟨Y, a ≫ i, r ≫ b⟩ ⟨by
      rw [Category.assoc, ← Category.assoc i, e, Category.id_comp, ab], by
      rwa [Category.assoc] at n⟩
    have := mono_iso hU a (fun k => Function.LeftInverse.injective (g := b.app k)
      (OppRep.Hom.at_eq ab k)) le
    have q0 : q = 0 := (cancel_epi a).mp (aq.trans comp_zero.symm)
    exact (IsZero.iff_id_eq_zero Z).mpr (by rw [← sq, q0, comp_zero])
  by_cases h : (j ≫ r) ≫ d.hom ≫ biprod.fst = 0
  · left
    refine key (biprod.inr ≫ d.inv) (d.hom ≫ biprod.snd) (by simp) (biprod.inl ≫ d.inv)
      (d.hom ≫ biprod.fst) (by simp) (by simp) fun h' => nz ?_
    apply (cancel_mono d.hom).mp
    rw [zero_comp]
    apply biprod.hom_ext
    · rw [Category.assoc, h, zero_comp]
    · rw [Category.assoc, h', zero_comp]
  · right
    exact key (biprod.inl ≫ d.inv) (d.hom ≫ biprod.fst) (by simp) (biprod.inr ≫ d.inv)
      (d.hom ≫ biprod.snd) (by simp) (by simp) h

/-- An indecomposable that is not a brick contains a strictly smaller
indecomposable with a nontrivial self-extension. -/
theorem descent (hV : VertexFinite V) (ind : Indecomposable V) (nb : ¬ Brick V) :
    ∃ U : OppRep K Q, VertexFinite U ∧ Indecomposable U ∧ size U < size V ∧ ¬ Rigid U := by
  obtain ⟨g, g0, gi⟩ : ∃ g : V ⟶ V, g ≠ 0 ∧ ¬ IsIso g := by
    by_contra h
    push Not at h
    exact nb ⟨ind.1, fun f => or_iff_not_imp_left.mpr (h f)⟩
  obtain ⟨f, f0, least⟩ := exists_least (fun f : V ⟶ V => f ≠ 0) (fun f => size (image f)) ⟨g, g0⟩
  have small : size (image f) < size V := (least g g0).trans_lt (image_smaller hV gi)
  have hI := image_finite hV f
  have nI : ¬ IsZero (image f) := fun h => f0 (image_zero f h)
  have square : f ≫ f = 0 := by
    by_contra s
    let t : image (f ≫ f) ⟶ image f := widen V fun i => by
      rintro _ ⟨x, rfl⟩
      exact ⟨f.app i x, rfl⟩
    have ti := mono_iso hI t (widen_injective _) (least _ s)
    let w : image f ⟶ image f := imageIn f ≫ imageOut f
    have : IsIso w := epi_iso hI w (fun i y => by
      obtain ⟨⟨_, x, rfl⟩, rfl⟩ := ((isIso_iff t).mp ti i).2 y
      exact ⟨⟨f.app i x, x, rfl⟩, rfl⟩) le_rfl
    obtain ⟨d⟩ := retract_iso ind nI (imageIn f) (imageOut f ≫ inv w) (by
      rw [← Category.assoc]
      exact IsIso.hom_inv_id w)
    exact small.ne (size_iso hV d).symm
  let j : image f ⟶ kernel f := widen V fun i => by
    rintro _ ⟨x, rfl⟩
    exact OppRep.Hom.at_eq square i x
  have hj : j ≠ 0 := fun h => nI ((zero_iff _).mpr fun i x =>
    Subtype.ext (congrArg (fun z : (kernel f).V i => (z : V.V i)) (OppRep.Hom.at_eq h i x)))
  obtain ⟨U, i, r, e, nz, hU, iU⟩ := summand (kernel_finite hV f) j hj
  have ii (k) : Function.Injective (i.app k) :=
    Function.LeftInverse.injective (g := r.app k) (OppRep.Hom.at_eq e k)
  have less : size U < size V :=
    (size_mono (kernel_finite hV f) i ii).trans_lt (kernel_smaller hV f0)
  refine ⟨U, hU, iU, less, fun rigid => ?_⟩
  -- The nonzero projection of the image is injective, since the image has least size.
  let m : image f ⟶ V := (j ≫ r) ≫ i ≫ kernelIn f
  have inj (k) : Function.Injective (m.app k) := by
    have h0 : imageOut f ≫ m ≠ 0 := by
      intro h
      apply nz
      apply OppRep.Hom.ext
      intro k y
      obtain ⟨x, rfl⟩ := (image_exact f).surjective k y
      have h := OppRep.Hom.at_eq h k x
      exact ii k ((image_exact f).injective k (h.trans ((map_zero ((kernelIn f).app k)).symm.trans
        (congrArg ((kernelIn f).app k) (map_zero (i.app k)).symm))))
    let t : image (imageOut f ≫ m) ⟶ image m := widen V fun k => by
      rintro _ ⟨x, rfl⟩
      exact ⟨(imageOut f).app k x, rfl⟩
    have le : size (image f) ≤ size (image m) := (least _ h0).trans
      (size_mono (image_finite hV m) t (widen_injective _))
    have iso := epi_iso hI (imageOut m) (image_exact m).surjective le
    exact fun x y h => ((isIso_iff _).mp iso k).1 (Subtype.ext h)
  have ext : NoExt (image f) U := NoExt.of_mono rigid (j ≫ r) fun k x y h =>
    inj k (congrArg (fun z => (kernelIn f).app k (i.app k z)) h)
  obtain ⟨s, hs⟩ := ext.extend (image_exact f) r
  obtain ⟨d⟩ := retract_iso ind iU.1 (i ≫ kernelIn f) s (by rw [Category.assoc, hs, e])
  exact less.ne (size_iso hV d).symm

end Size

variable [Finite Q]

/-- Below any indecomposable that is not rigid there is a brick that is not rigid. -/
theorem nonrigid_brick (hV : VertexFinite V) (ind : Indecomposable V)
    (h : ¬ (Brick V ∧ Rigid V)) : ∃ B : OppRep K Q, VertexFinite B ∧ Brick B ∧ ¬ Rigid B := by
  have := Fintype.ofFinite Q
  induction n : size V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    by_cases b : Brick V
    · exact ⟨V, hV, b, fun r => h ⟨b, r⟩⟩
    · obtain ⟨U, hU, iU, less, r⟩ := descent hV ind b
      exact ih _ (n ▸ less) hU iU (fun k => r k.2) rfl

/-- Finite representation type makes every indecomposable rigid. -/
theorem finite_implies_rigid (fin : Finite (Classes K Q)) (V : OppRep K Q)
    (hV : VertexFinite V) (ind : Indecomposable V) : Rigid V := by
  by_contra r
  obtain ⟨B, hB, b, rB⟩ := nonrigid_brick hV ind fun h => r h.2
  exact (brick_infinite hB b rB).not_finite fin

/-- If all indecomposables are rigid, all of them are bricks. -/
theorem brick_of_rigid
    (h : ∀ V : OppRep K Q, VertexFinite V → Indecomposable V → Rigid V)
    (V : OppRep K Q) (hV : VertexFinite V) (ind : Indecomposable V) : Brick V := by
  by_contra b
  obtain ⟨B, hB, bB, rB⟩ := nonrigid_brick hV ind fun k => b k.1
  exact rB (h B hB bB.indecomposable)

/-- The same criterion in terms of short exact sequences. -/
theorem finite_implies_splits (fin : Finite (Classes K Q)) {V E : OppRep K Q}
    (hV : VertexFinite V) (ind : Indecomposable V) {ι : V ⟶ E} {p : E ⟶ V}
    (x : ShortExact ι p) : ∃ s : V ⟶ E, s ≫ p = 𝟙 V :=
  (finite_implies_rigid fin V hV ind).section x

#print axioms brick_infinite
#print axioms finite_implies_rigid
#print axioms brick_of_rigid
end
end ToposProof.Representations
