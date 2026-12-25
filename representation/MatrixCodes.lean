import representation.FiniteTypeFormula
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! A declared universe of codes. A code at stage `i` gives a dimension to
every arrow into `i` and a matrix to every restriction between such arrows.
The entries are indexed by natural numbers and vanish outside the declared
size, so that restriction of codes is strictly functorial. The codes at a
stage form a small type, and they name every vertexwise finite-dimensional
space over that stage. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf Finset
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {i j k l : C.Obj}

/-- Matrices for the restrictions of a vector space over the stage `i`.
The number `entry v p a b` is the coefficient of the `a`th basis vector
over `v` followed by `p` in the restriction along `v` of the `b`th basis
vector over `p`. -/
@[ext] structure MatrixCode (K : Type) [Field K] (C : Small.{0}) (i : C.Obj) where
  dim : ∀ {j}, C.Hom j i → ℕ
  entry : ∀ {k j}, C.Hom k j → C.Hom j i → ℕ → ℕ → K
  row : ∀ {k j} (v : C.Hom k j) (p : C.Hom j i) a b, dim (C.comp v p) ≤ a → entry v p a b = 0
  column : ∀ {k j} (v : C.Hom k j) (p : C.Hom j i) a b, dim p ≤ b → entry v p a b = 0
  identity : ∀ {j} (p : C.Hom j i) a b, entry (C.id j) p a b = if a = b ∧ b < dim p then 1 else 0
  compose : ∀ {l k j} (w : C.Hom l k) (v : C.Hom k j) (p : C.Hom j i) a c,
    entry (C.comp w v) p a c =
      ∑ b ∈ range (dim (C.comp v p)), entry w (C.comp v p) a b * entry v p b c

namespace MatrixCode

/-- Restriction along `u` reads the matrices over arrows that factor through `u`. -/
def restrict (u : C.Hom j i) (c : MatrixCode K C i) : MatrixCode K C j where
  dim p := c.dim (C.comp p u)
  entry v p := c.entry v (C.comp p u)
  row v p a b h := c.row v _ a b (by rwa [← C.assoc])
  column v p a b h := c.column v _ a b h
  identity p := c.identity _
  compose w v p a b := by rw [c.compose, C.assoc]

/-- Vectors with `n` coordinates, extended by zero. -/
def fibre (K : Type) [Field K] (n : ℕ) : Submodule K (ℕ → K) where
  carrier := {f | ∀ a, n ≤ a → f a = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg a h := by rw [Pi.add_apply, hf a h, hg a h, add_zero]
  smul_mem' r f hf a h := by rw [Pi.smul_apply, hf a h, smul_zero]

theorem fibre_ext {n : ℕ} {f g : fibre K n} (h : ∀ a, f.1 a = g.1 a) : f = g :=
  Subtype.ext (funext h)

theorem fibre_finite (n : ℕ) : Module.Finite K (fibre K n) := by
  let f : fibre K n →ₗ[K] (Fin n → K) := (LinearMap.funLeft K K Fin.val).comp (fibre K n).subtype
  apply Module.Finite.of_injective f
  intro x y h
  apply fibre_ext
  intro a
  by_cases l : a < n
  · exact congrFun h ⟨a, l⟩
  · rw [x.2 a (not_lt.mp l), y.2 a (not_lt.mp l)]

/-- The space with the prescribed matrices. -/
def decode (c : MatrixCode K C i) : Linear K (slice C i) where
  space := {
    obj := fun x => fibre K (c.dim x.2)
    res := fun {x y} v f => ⟨fun a => ∑ b ∈ range (c.dim y.2), c.entry v.1 y.2 a b * f.1 b,
      fun a h => sum_eq_zero fun b _ => by rw [c.row _ _ _ _ (by rwa [v.2]), zero_mul]⟩
    identity := fun x f => fibre_ext fun a => by
      change ∑ b ∈ range (c.dim x.2), c.entry (C.id x.1) x.2 a b * f.1 b = f.1 a
      simp only [c.identity]
      by_cases h : a < c.dim x.2
      · rw [sum_eq_single_of_mem a (mem_range.mpr h) fun b _ n => by simp [n.symm]]
        simp [h]
      · rw [f.2 a (not_lt.mp h)]
        refine sum_eq_zero fun b m => ?_
        have n : a ≠ b := fun e => h (e ▸ mem_range.mp m)
        simp [n]
    compose := fun {x y z} u v f => fibre_ext fun a => by
      change ∑ d ∈ range (c.dim z.2), c.entry (C.comp u.1 v.1) z.2 a d * f.1 d =
        ∑ b ∈ range (c.dim y.2), c.entry u.1 y.2 a b *
          ∑ d ∈ range (c.dim z.2), c.entry v.1 z.2 b d * f.1 d
      simp only [c.compose, v.2, sum_mul, mul_sum, mul_assoc]
      exact sum_comm }
  group := fun x => (fibre K (c.dim x.2)).addCommGroup
  action := fun x => (fibre K (c.dim x.2)).module
  add := fun {x y} v f g => fibre_ext fun a => by
    change ∑ b ∈ range (c.dim y.2), c.entry v.1 y.2 a b * (f.1 b + g.1 b) =
      (∑ b ∈ range (c.dim y.2), c.entry v.1 y.2 a b * f.1 b) +
        ∑ b ∈ range (c.dim y.2), c.entry v.1 y.2 a b * g.1 b
    simp only [mul_add, sum_add_distrib]
  scale := fun {x y} v r f => fibre_ext fun a => by
    change ∑ b ∈ range (c.dim y.2), c.entry v.1 y.2 a b * (r * f.1 b) =
      r * ∑ b ∈ range (c.dim y.2), c.entry v.1 y.2 a b * f.1 b
    rw [mul_sum]
    exact sum_congr rfl fun b _ => mul_left_comm _ _ _

end MatrixCode

/-- The universe of matrix codes. -/
def matrixCodes (K : Type) [Field K] (C : Small.{0}) : CodeFamily K C where
  codes := {
    obj := MatrixCode K C
    res := MatrixCode.restrict
    identity := fun i c => by
      apply MatrixCode.ext
      · funext j p
        exact congrArg c.dim (C.comp_id p)
      · funext k j v p
        exact congrArg (c.entry v) (C.comp_id p)
    compose := fun u v c => by
      apply MatrixCode.ext
      · funext j p
        exact congrArg c.dim (C.assoc p u v).symm
      · funext k j w p
        exact congrArg (c.entry w) (C.assoc p u v).symm }
  decode := MatrixCode.decode
  natural _ _ := ⟨{
    hom := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
    inv := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
    hom_inv_id := Linear.Hom.ext fun _ _ => rfl
    inv_hom_id := Linear.Hom.ext fun _ _ => rfl }⟩

theorem matrixCodes_finite : (matrixCodes K C).Finite :=
  fun c x => MatrixCode.fibre_finite (K := K) (MatrixCode.dim c x.2)

/-! ## Coordinates -/

namespace MatrixCode
open Module
section
variable {V W : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- A chosen basis, continued by zero. -/
def vec (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
    (n : ℕ) : V := if h : n < finrank K V then finBasis K V ⟨n, h⟩ else 0

/-- Coordinates in the chosen basis, continued by zero. -/
def coord (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V] :
    V →ₗ[K] fibre K (finrank K V) where
  toFun x := ⟨fun a => if h : a < finrank K V then (finBasis K V).repr x ⟨a, h⟩ else 0,
    fun a h => dite_eq_right (c := a < finrank K V) (not_lt.mpr h)⟩
  map_add' x y := fibre_ext fun a => by
    change (if h : a < finrank K V then (finBasis K V).repr (x + y) ⟨a, h⟩ else 0) =
      (if h : a < finrank K V then (finBasis K V).repr x ⟨a, h⟩ else 0) +
        if h : a < finrank K V then (finBasis K V).repr y ⟨a, h⟩ else 0
    split <;> simp
  map_smul' r x := fibre_ext fun a => by
    change (if h : a < finrank K V then (finBasis K V).repr (r • x) ⟨a, h⟩ else 0) =
      r * if h : a < finrank K V then (finBasis K V).repr x ⟨a, h⟩ else 0
    split <;> simp

theorem coord_vec (a b : ℕ) :
    (coord K (vec K V b)).1 a = if a = b ∧ b < finrank K V then 1 else 0 := by
  change (if h : a < finrank K V then (finBasis K V).repr (vec K V b) ⟨a, h⟩ else 0) = _
  unfold vec
  by_cases hb : b < finrank K V
  · by_cases ha : a < finrank K V
    · simp [ha, hb, Finsupp.single_apply, eq_comm]
    · have n : a ≠ b := fun e => ha (e ▸ hb)
      simp [ha, n]
  · simp [hb]

theorem sum_coord (x : V) : ∑ b ∈ range (finrank K V), (coord K x).1 b • vec K V b = x := by
  rw [← Fin.sum_univ_eq_sum_range (fun b => (coord K x).1 b • vec K V b)]
  refine Eq.trans (sum_congr rfl fun b _ => ?_) ((finBasis K V).sum_repr x)
  change (if h : (b : ℕ) < _ then _ else _) • (if h : (b : ℕ) < _ then _ else _) = _
  rw [dite_eq_left b.2, dite_eq_left b.2]

/-- The matrix of a linear map in the chosen coordinates. -/
theorem coord_map (T : V →ₗ[K] W) (x : V) (a : ℕ) : (coord K (T x)).1 a =
    ∑ b ∈ range (finrank K V), (coord K (T (vec K V b))).1 a * (coord K x).1 b := by
  let t : V →ₗ[K] K := (LinearMap.proj a).comp ((fibre K _).subtype.comp ((coord K).comp T))
  change t x = ∑ b ∈ range (finrank K V), t (vec K V b) * (coord K x).1 b
  conv_lhs => rw [← sum_coord (K := K) x, map_sum]
  exact sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, mul_comm]

def coordinates (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V] :
    V ≃ₗ[K] fibre K (finrank K V) :=
  LinearEquiv.ofBijective (coord K) <| by
    constructor
    · intro x y h
      rw [← sum_coord (K := K) x, h, sum_coord]
    · intro f
      refine ⟨∑ b ∈ range (finrank K V), f.1 b • vec K V b, fibre_ext fun a => ?_⟩
      let t : V →ₗ[K] K := (LinearMap.proj a).comp ((fibre K _).subtype.comp (coord K))
      change t _ = _
      rw [map_sum]
      have e : ∀ b, t (f.1 b • vec K V b) = f.1 b * if a = b ∧ b < finrank K V then 1 else 0 :=
        fun b => by rw [map_smul, smul_eq_mul]; exact congrArg _ (coord_vec a b)
      simp only [e]
      by_cases h : a < finrank K V
      · rw [sum_eq_single_of_mem a (mem_range.mpr h) fun b _ n => by simp [n.symm]]
        simp [h]
      · rw [f.2 a (not_lt.mp h)]
        refine sum_eq_zero fun b m => ?_
        have n : a ≠ b := fun e => h (e ▸ mem_range.mp m)
        simp [n]

end

variable (A : Linear K (slice C i)) [∀ x, Module.Finite K (A.space.obj x)]

/-- Two names of the same object of the slice give the same coordinates. -/
theorem coord_cast {p q : C.Hom k i} (h : p = q) {y : (slice C i).Obj} (v : C.Hom k y.1)
    (hp : C.comp v y.2 = p) (x : A.space.obj y) (a : ℕ) :
    (coord K (V := A.space.obj ⟨k, p⟩) (A.space.res ⟨v, hp⟩ x)).1 a =
      (coord K (V := A.space.obj ⟨k, q⟩) (A.space.res ⟨v, hp.trans h⟩ x)).1 a := by
  subst h
  rfl

/-- The matrices of a space in chosen bases. -/
def encode : MatrixCode K C i where
  dim {j} p := finrank K (A.space.obj ⟨j, p⟩)
  entry {k j} v p a b := (coord K (V := A.space.obj ⟨k, C.comp v p⟩)
    (A.space.res (j := ⟨j, p⟩) ⟨v, rfl⟩ (vec K _ b))).1 a
  row _ _ a _ h := (coord K _).2 a h
  column {k j} v p a b h := by
    rw [vec, dite_eq_right (not_lt.mpr h)]
    let t : A.space.obj ⟨j, p⟩ →ₗ[K] A.space.obj ⟨k, C.comp v p⟩ := A.res ⟨v, rfl⟩
    exact congrArg (fun f => f.1 a) (map_zero ((coord K).comp t))
  identity {j} p a b := by
    rw [coord_cast A (C.id_comp p) (y := ⟨j, p⟩)]
    exact (congrArg (fun x => (coord K x).1 a) (A.space.identity ⟨j, p⟩ _)).trans (coord_vec a b)
  compose {l k j} w v p a c := by
    rw [coord_cast A (C.assoc w v p) (y := ⟨j, p⟩)]
    refine (congrArg (fun x => (coord K x).1 a) (A.space.compose (i := ⟨l, C.comp w (C.comp v p)⟩)
      (j := ⟨k, C.comp v p⟩) (k := ⟨j, p⟩) ⟨w, rfl⟩ ⟨v, rfl⟩ _)).trans ?_
    exact coord_map (V := A.space.obj ⟨k, C.comp v p⟩)
      (W := A.space.obj ⟨l, C.comp w (C.comp v p)⟩) (A.res ⟨w, rfl⟩) _ a

theorem decode_encode : Nonempty ((encode A).decode ≅ A) := by
  let e := fun x => coordinates (K := K) (A.space.obj x)
  have natural : ∀ {x y} (v : (slice C i).Hom x y) (z : A.space.obj y),
      e x (A.space.res v z) = (encode A).decode.space.res v (e y z) := by
    intro x y v z
    apply fibre_ext
    intro a
    refine (coord_map (A.res v) z a).trans (sum_congr rfl fun b _ => ?_)
    exact congrArg (· * _) (coord_cast A v.2 v.1 rfl _ a).symm
  exact ⟨{
    hom := ⟨fun x => (e x).symm.toLinearMap, fun {x y} v z => by
      apply (e x).injective
      exact ((e x).apply_symm_apply _).trans
        ((congrArg _ ((e y).apply_symm_apply z)).symm.trans (natural v _).symm)⟩
    inv := ⟨fun x => (e x).toLinearMap, natural⟩
    hom_inv_id := Linear.Hom.ext fun x z => (e x).apply_symm_apply z
    inv_hom_id := Linear.Hom.ext fun x z => (e x).symm_apply_apply z }⟩

end MatrixCode

theorem matrixCodes_complete : (matrixCodes K C).Complete := fun A fin =>
  haveI := fin
  ⟨MatrixCode.encode A, MatrixCode.decode_encode A⟩

/-- The candidate for finite type: for some external number `n` the internal
statement that at most `n` classes of primitive codes exist is valid. -/
def InternallyFiniteType (K : Type) [Field K] (C : Small.{0}) : Prop :=
  ∃ n, (matrixCodes K C).AtMost n

/-- The meaning of the candidate, without reference to codes. -/
theorem internallyFiniteType_iff : InternallyFiniteType K C ↔
    ∃ n, ∀ i, ∃ c : Fin n → Linear K (slice C i),
      (∀ k x, Module.Finite K ((c k).space.obj x)) ∧ Covers n i c :=
  exists_congr fun n =>
    CodeFamily.atMost_iff_covers matrixCodes_finite matrixCodes_complete n

/-- Any finite and complete family of codes gives the same notion. -/
theorem internallyFiniteType_codes {F : CodeFamily K C} (hf : F.Finite) (hc : F.Complete) :
    InternallyFiniteType K C ↔ ∃ n, F.AtMost n :=
  exists_congr fun n =>
    CodeFamily.atMost_congr matrixCodes_finite matrixCodes_complete hf hc n

#print axioms matrixCodes_finite
#print axioms matrixCodes_complete
#print axioms internallyFiniteType_iff
#print axioms internallyFiniteType_codes
end
end ToposProof.Representations
