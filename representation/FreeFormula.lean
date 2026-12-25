import representation.Internal
import representation.Pointwise
import representation.Slices
import representation.FiniteSyntax
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The meaning of the formula `finiteFree n` in a presheaf topos. At a
stage `i` it asks for a basis of the fibre over `i` whose restriction along
every arrow into `i` is again a basis. Equivalently the fibre has dimension
`n` and all restrictions out of it are bijective, or the space becomes
isomorphic to the constant space `K^n` on the slice over `i`. The only
covering used here is that of the terminal object by the representables. -/
namespace ToposProof.Presheaf
open Base Model FiniteSyntax
universe u
variable {C : Small.{u}} {i j : C.Obj} {M : Model (category C)} {g : Ctx} {a b : Ty}

theorem forced_all_imp (p q : Form (a :: g)) (ρ : At M g i) :
    Forced (.bind .all (.bin .imp p q)) ρ ↔
      ∀ j (u : C.Hom j i) (x : (M.obj a : Presheaf C).obj j),
        Forced p ((ρ.res u).cons x) → Forced q ((ρ.res u).cons x) := by
  rw [forced_all]
  constructor
  · intro h j u x hp
    have e := (forced_imp _ _ _).mp (h j u x) j (C.id j)
    rw [At.res_id] at e
    exact e hp
  · intro h j u x
    apply (forced_imp _ _ _).mpr
    intro k v
    rw [At.res_cons, At.res_comp]
    exact h k _ _

theorem forced_all_all (p : Form (b :: a :: g)) (ρ : At M g i) :
    Forced (.bind .all (.bind .all p)) ρ ↔
      ∀ j (u : C.Hom j i) (x : (M.obj a : Presheaf C).obj j) (y : (M.obj b : Presheaf C).obj j),
        Forced p (((ρ.res u).cons x).cons y) := by
  rw [forced_all]
  constructor
  · intro h j u x y
    have e := (forced_all _ _).mp (h j u x) j (C.id j) y
    rwa [At.res_id] at e
  · intro h j u x
    apply (forced_all _ _).mpr
    intro k v y
    rw [At.res_cons, At.res_comp]
    exact h k _ _ y

/-- An element of a power is a tuple of elements. -/
def tuple : (n : ℕ) → (M.obj (pow a n) : Presheaf C).obj i ≃ (Fin n → (M.obj a : Presheaf C).obj i)
  | 0 => ⟨fun _ => Fin.elim0, fun _ => PUnit.unit, fun _ => rfl, fun _ => funext fun k => k.elim0⟩
  | n + 1 => {
      toFun := fun x => Fin.snoc (α := fun _ => (M.obj a : Presheaf C).obj i) (tuple n x.1) x.2
      invFun := fun f => ((tuple n).symm fun k => f k.castSucc, f (Fin.last n))
      left_inv := fun x => by
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Equiv.symm_apply_apply]
        rfl
      right_inv := fun f => by
        funext k
        refine Fin.lastCases ?_ (fun k => ?_) k <;> simp }

theorem tuple_castSucc (n : ℕ) (x : (M.obj (pow a (n + 1)) : Presheaf C).obj i) (k : Fin n) :
    tuple (n + 1) x k.castSucc = tuple n x.1 k :=
  Fin.snoc_castSucc (α := fun _ => (M.obj a : Presheaf C).obj i) _ _ _

theorem tuple_last (n : ℕ) (x : (M.obj (pow a (n + 1)) : Presheaf C).obj i) :
    tuple (n + 1) x (Fin.last n) = x.2 :=
  Fin.snoc_last (α := fun _ => (M.obj a : Presheaf C).obj i) _ _

theorem tuple_res (u : C.Hom j i) : (n : ℕ) → (x : (M.obj (pow a n) : Presheaf C).obj i) →
    (k : Fin n) → tuple n ((M.obj (pow a n) : Presheaf C).res u x) k =
      (M.obj a : Presheaf C).res u (tuple n x k)
  | 0, _, k => k.elim0
  | n + 1, x, k => by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [tuple_last, tuple_last]
      rfl
    · rw [tuple_castSucc, tuple_castSucc]
      exact tuple_res u n x.1 k

end ToposProof.Presheaf

namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model
open FiniteSyntax (combination coordinates finiteFree pow plusV smulV zeroV app₂)
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {i j : C.Obj}

namespace Linear
variable (A : Linear K C)

/-- The operations of the space at a stage. -/
abbrev at_ (i : C.Obj) : At A.symbols.model VectorSyntax.ctx i := At.of A.symbols.ops i

theorem at_res (u : C.Hom j i) : (A.at_ i).res u = A.at_ j := At.of_res _ u

/-- Tuples of scalars and of vectors at a stage. -/
def scalars (i : C.Obj) (n : ℕ) :
    (A.symbols.model.obj (pow FiniteSyntax.R n) : Presheaf C).obj i ≃ (Fin n → K) := tuple n

def vectors (i : C.Obj) (n : ℕ) :
    (A.symbols.model.obj (pow FiniteSyntax.V n) : Presheaf C).obj i ≃ (Fin n → A.space.obj i) :=
  tuple n

/-! The operation symbols denote the operations of the fibre. The hypotheses
only say which element of the exponential a term names, so the lemmas apply in
any context extending that of the theory. -/
section Operations
variable {A} {g : Ctx} {ρ : At A.symbols.model g i}

theorem value_plus {p : Tm g (FiniteSyntax.op FiniteSyntax.V FiniteSyntax.V FiniteSyntax.V)}
    (hp : value p ρ = (A.at_ i).get plusV) (s t : Tm g FiniteSyntax.V) :
    value (app₂ p s t) ρ =
      @HAdd.hAdd (A.space.obj i) (A.space.obj i) _ _ (value s ρ) (value t ρ) := by
  rw [value_app, value_app, hp]
  exact congrArg (fun x : A.space.obj i => x + (show A.space.obj i from value t ρ))
    (A.space.identity i (value s ρ))

theorem value_smul {p : Tm g (FiniteSyntax.op FiniteSyntax.R FiniteSyntax.V FiniteSyntax.V)}
    (hp : value p ρ = (A.at_ i).get smulV) (s : Tm g FiniteSyntax.R) (t : Tm g FiniteSyntax.V) :
    value (app₂ p s t) ρ =
      @HSMul.hSMul K (A.space.obj i) _ _ (value s ρ) (value t ρ) := by
  rw [value_app, value_app, hp]
  rfl

theorem value_combination
    {z : Tm g FiniteSyntax.V}
    {p : Tm g (FiniteSyntax.op FiniteSyntax.V FiniteSyntax.V FiniteSyntax.V)}
    {s : Tm g (FiniteSyntax.op FiniteSyntax.R FiniteSyntax.V FiniteSyntax.V)}
    (hz : value z ρ = (A.at_ i).get zeroV) (hp : value p ρ = (A.at_ i).get plusV)
    (hs : value s ρ = (A.at_ i).get smulV) :
    (n : ℕ) → (a : Tm g (pow FiniteSyntax.R n)) → (v : Tm g (pow FiniteSyntax.V n)) →
    value (combination z p s n a v) ρ =
      ∑ k, A.scalars i n (value a ρ) k • A.vectors i n (value v ρ) k
  | 0, _, _ => by
    rw [combination, hz, Fin.sum_univ_zero]
    rfl
  | n + 1, a, v => by
    rw [combination, value_plus hp, value_smul hs, value_combination hz hp hs n,
      Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
    · exact (congrArg₂ (fun (r : K) (x : A.space.obj i) => r • x)
        (tuple_castSucc n _ k) (tuple_castSucc n _ k)).symm
    · exact (congrArg₂ (fun (r : K) (x : A.space.obj i) => r • x)
        (tuple_last n _) (tuple_last n _)).symm

/-- The equation between a variable and a linear combination. -/
theorem combination_forced {z : Var g FiniteSyntax.V}
    {p : Var g (FiniteSyntax.op FiniteSyntax.V FiniteSyntax.V FiniteSyntax.V)}
    {s : Var g (FiniteSyntax.op FiniteSyntax.R FiniteSyntax.V FiniteSyntax.V)}
    (hz : ρ.get z = (A.at_ i).get zeroV) (hp : ρ.get p = (A.at_ i).get plusV)
    (hs : ρ.get s = (A.at_ i).get smulV) (n : ℕ) (x : Var g FiniteSyntax.V)
    (a : Var g (pow FiniteSyntax.R n)) (v : Var g (pow FiniteSyntax.V n)) :
    Forced (.bin .eq (.var x) (combination (.var z) (.var p) (.var s) n (.var a) (.var v))) ρ ↔
      @Eq (A.space.obj i) (ρ.get x)
        (∑ k, A.scalars i n (ρ.get a) k • A.vectors i n (ρ.get v) k) := by
  rw [forced_eq, value_combination ((value_var _ _).trans hz) ((value_var _ _).trans hp)
    ((value_var _ _).trans hs)]
  simp only [value_var]
  rfl

end Operations

/-- Every vector is a unique combination of the given ones. -/
def Coordinates {V : Type} [AddCommGroup V] [Module K V] {n : ℕ} (v : Fin n → V) : Prop :=
  Function.Bijective fun a : Fin n → K => ∑ k, a k • v k

theorem coordinates_basis {V : Type} [AddCommGroup V] [Module K V] {n : ℕ} (v : Fin n → V) :
    Coordinates (K := K) v ↔ ∃ b : Module.Basis (Fin n) K V, ∀ k, b k = v k := by
  constructor
  · intro h
    let l : (Fin n → K) →ₗ[K] V := Fintype.linearCombination K v
    have hl : Function.Bijective l := h
    refine ⟨.ofEquivFun (LinearEquiv.ofBijective l hl).symm, fun k => ?_⟩
    simp [l, Fintype.linearCombination_apply]
  · rintro ⟨b, hb⟩
    have e : (fun a : Fin n → K => ∑ k, a k • v k) = b.equivFun.symm := by
      funext a
      simp only [Module.Basis.equivFun_symm_apply, hb]
    rw [Coordinates, e]
    exact b.equivFun.symm.bijective

/-- A chosen tuple and a vector at the same stage. -/
theorem coordinates_forced (n : ℕ)
    (v : (A.symbols.model.obj (pow FiniteSyntax.V n) : Presheaf C).obj i) (x : A.space.obj i) :
    Forced (coordinates n) (((A.at_ i).cons v).cons (a := FiniteSyntax.V) x) ↔
      ∃ a : Fin n → K, x = ∑ k, a k • A.vectors i n v k ∧
        ∀ j (u : C.Hom j i) (b : Fin n → K),
          A.space.res u x = ∑ k, b k • A.space.res u (A.vectors i n v k) → b = a := by
  rw [coordinates, forced_ex]
  refine (A.scalars i n).exists_congr fun a => ?_
  rw [forced_and, forced_all_imp]
  refine and_congr (combination_forced (by rfl) (by rfl) (by rfl) _ _ _ _)
    (forall_congr' fun j => forall_congr' fun u => (A.scalars j n).forall_congr fun b => ?_)
  have e {a} (w : Var VectorSyntax.ctx a) : ((A.at_ i).res u).get w = (A.at_ j).get w := by
    rw [at_res]
  refine imp_congr ((combination_forced (by exact e zeroV) (by exact e plusV)
    (by exact e smulV) _ _ _ _).trans ?_) ?_
  · refine Eq.congr rfl (Finset.sum_congr rfl fun k _ => ?_)
    exact congrArg (fun y : A.space.obj j => A.scalars j n b k • y) (tuple_res u n v k)
  · rw [forced_eq, value_var, value_var]
    have r : A.scalars i n a = A.scalars j n ((A.symbols.model.obj (pow FiniteSyntax.R n) :
        Presheaf C).res u a) := funext fun k => (tuple_res u n a k).symm
    rw [r]
    exact (A.scalars j n).injective.eq_iff.symm

/-- The formula at a stage. One tuple over `i` restricts to a basis along every arrow. -/
theorem finiteFree_forced (n : ℕ) (i : C.Obj) :
    Forced (finiteFree n) (A.at_ i) ↔ ∃ b : Module.Basis (Fin n) K (A.space.obj i),
      ∀ j (u : C.Hom j i), ∃ b' : Module.Basis (Fin n) K (A.space.obj j),
        ∀ k, b' k = A.space.res u (b k) := by
  have key : Forced (finiteFree n) (A.at_ i) ↔ ∃ v : Fin n → A.space.obj i,
      ∀ j (u : C.Hom j i), Coordinates (K := K) fun k => A.space.res u (v k) := by
    rw [finiteFree, forced_ex]
    refine (A.vectors i n).exists_congr fun v => ?_
    rw [forced_all]
    simp only [At.res_cons, at_res]
    constructor
    · intro h j u
      have h' (x : A.space.obj j) := (A.coordinates_forced n _ x).mp (h j u x)
      have r (k : Fin n) : A.vectors j n ((A.symbols.model.obj (pow FiniteSyntax.V n) :
          Presheaf C).res u v) k = A.space.res u (A.vectors i n v k) := tuple_res u n v k
      simp only [r] at h'
      constructor
      · intro a b hab
        obtain ⟨c, -, hc⟩ := h' (∑ k, a k • A.space.res u (A.vectors i n v k))
        have id' (y) := A.space.identity j y
        rw [hc j (C.id j) a (by simp only [id']), hc j (C.id j) b (by simpa only [id'] using hab)]
      · intro x
        obtain ⟨a, ha, -⟩ := h' x
        exact ⟨a, ha.symm⟩
    · intro h j u x
      apply (A.coordinates_forced n _ x).mpr
      have r (k : Fin n) : A.vectors j n ((A.symbols.model.obj (pow FiniteSyntax.V n) :
          Presheaf C).res u v) k = A.space.res u (A.vectors i n v k) := tuple_res u n v k
      simp only [r]
      obtain ⟨a, ha⟩ := (h j u).2 x
      refine ⟨a, ha.symm, fun l w b hb => (h l (C.comp w u)).1 ?_⟩
      simp only [A.space.compose]
      rw [← hb, ← ha]
      change A.res w _ = _
      simp only [map_sum, map_smul]
      rfl
  rw [key]
  constructor
  · rintro ⟨v, h⟩
    have h' := h i (C.id i)
    simp only [A.space.identity] at h'
    obtain ⟨b, hb⟩ := (coordinates_basis v).mp h'
    refine ⟨b, fun j u => ?_⟩
    simp only [hb]
    exact (coordinates_basis _).mp (h j u)
  · rintro ⟨b, h⟩
    exact ⟨b, fun j u => (coordinates_basis _).mpr (h j u)⟩

/-- The formula is valid exactly when every stage has a basis that stays a
basis along every arrow. -/
theorem finiteFree_iff (n : ℕ) :
    Holds (eval (finiteFree n) A.symbols.ops) ↔
      ∀ i, ∃ b : Module.Basis (Fin n) K (A.space.obj i), ∀ j (u : C.Hom j i),
        ∃ b' : Module.Basis (Fin n) K (A.space.obj j), ∀ k, b' k = A.space.res u (b k) :=
  (holds_forced _ _).trans (forall_congr' (A.finiteFree_forced n))

/-- At a stage: the fibre has dimension `n` and every restriction from it is bijective. -/
theorem finiteFree_forced_rank (n : ℕ) (i : C.Obj) :
    Forced (finiteFree n) (A.at_ i) ↔
      (Module.Finite K (A.space.obj i) ∧ Module.finrank K (A.space.obj i) = n) ∧
        ∀ j (u : C.Hom j i), Function.Bijective (A.space.res u) := by
  rw [finiteFree_forced]
  constructor
  · rintro ⟨b, h⟩
    refine ⟨⟨.of_basis b, by simpa using Module.finrank_eq_card_basis b⟩, fun j u => ?_⟩
    obtain ⟨b', hb⟩ := h j u
    have e : A.res u = (b.equiv b' (Equiv.refl _)).toLinearMap :=
      b.ext fun k => by simp [hb, res]
    change Function.Bijective (A.res u)
    rw [e]
    exact (b.equiv b' (Equiv.refl _)).bijective
  · rintro ⟨⟨hf, hn⟩, h⟩
    refine ⟨Module.finBasisOfFinrankEq K _ hn, fun j u => ?_⟩
    exact ⟨(Module.finBasisOfFinrankEq K _ hn).map (.ofBijective (A.res u) (h j u)), fun k => rfl⟩

theorem finiteFree_iff_rank (n : ℕ) :
    Holds (eval (finiteFree n) A.symbols.ops) ↔
      (∀ i, Module.Finite K (A.space.obj i) ∧ Module.finrank K (A.space.obj i) = n) ∧
        ∀ i j (u : C.Hom j i), Function.Bijective (A.space.res u) := by
  rw [holds_forced, ← forall_and]
  exact forall_congr' (A.finiteFree_forced_rank n)

variable {A}

/-- A linear natural map that is bijective on every fibre is an isomorphism. -/
def isoOfBijective {A B : Linear K C} (f : A ⟶ B)
    (h : ∀ i, Function.Bijective (f.app i)) : A ≅ B where
  hom := f
  inv := {
    app := fun i => (LinearEquiv.ofBijective (f.app i) (h i)).symm
    natural := fun {i j} u x => by
      apply (h i).1
      rw [f.natural]
      exact ((LinearEquiv.ofBijective (f.app i) (h i)).apply_symm_apply _).trans
        (congrArg (B.space.res u)
          ((LinearEquiv.ofBijective (f.app j) (h j)).apply_symm_apply x).symm) }
  hom_inv_id := Hom.ext fun i x => (LinearEquiv.ofBijective (f.app i) (h i)).symm_apply_apply x
  inv_hom_id := Hom.ext fun i x => (LinearEquiv.ofBijective (f.app i) (h i)).apply_symm_apply x

theorem bijective_of_iso {A B : Linear K C} (d : A ≅ B) (i : C.Obj) :
    Function.Bijective (d.hom.app i) :=
  Function.bijective_iff_has_inverse.mpr ⟨d.inv.app i,
    fun x => congrArg (fun f : A ⟶ A => f.app i x) d.hom_inv_id,
    fun x => congrArg (fun f : B ⟶ B => f.app i x) d.inv_hom_id⟩

variable (A)

/-- At a stage the formula says that the space is constant with fibre `K^n` on the slice. -/
theorem finiteFree_forced_constant (n : ℕ) (i : C.Obj) :
    Forced (finiteFree n) (A.at_ i) ↔
      Nonempty (A.over i ≅ (constant C K (Fin n → K)).over i) := by
  rw [finiteFree_forced_rank]
  constructor
  · rintro ⟨⟨hf, hn⟩, h⟩
    let e : (Fin n → K) ≃ₗ[K] A.space.obj i := (Module.finBasisOfFinrankEq K _ hn).equivFun.symm
    let f : (constant C K (Fin n → K)).over i ⟶ A.over i := {
      app := fun x => (A.res x.2).comp e.toLinearMap
      natural := fun {x y} u a => by
        obtain ⟨u, hu⟩ := u
        change A.space.res x.2 (e a) = A.space.res u (A.space.res y.2 (e a))
        rw [← A.space.compose, hu] }
    exact ⟨(isoOfBijective f fun x => (h x.1 x.2).comp e.bijective).symm⟩
  · rintro ⟨d⟩
    let top : (slice C i).Obj := ⟨i, C.id i⟩
    let e : A.space.obj i ≃ₗ[K] (Fin n → K) := .ofBijective (d.hom.app top) (bijective_of_iso d top)
    refine ⟨⟨.equiv e.symm, e.finrank_eq.trans (Module.finrank_fin_fun K)⟩, fun j u => ?_⟩
    let x : (slice C i).Obj := ⟨j, u⟩
    let v : (slice C i).Hom x top := ⟨u, C.comp_id u⟩
    have e' : d.hom.app x ∘ A.space.res u = d.hom.app top := funext fun y => d.hom.natural v y
    exact (bijective_of_iso d x).of_comp_iff' _ |>.mp (e' ▸ bijective_of_iso d top)

/-- Local freeness is isomorphism with a constant space over every stage. -/
theorem finiteFree_iff_constant (n : ℕ) :
    Holds (eval (finiteFree n) A.symbols.ops) ↔ A.LocallyIso (constant C K (Fin n → K)) :=
  (holds_forced _ _).trans (forall_congr' (A.finiteFree_forced_constant n))

end Linear

/-- The same reading for a model of the module formulas. -/
theorem Internal.finiteFree_iff (A : Internal K C) (n : ℕ) :
    Holds (eval (finiteFree n) A.symbols.ops) ↔
      A.fibres.LocallyIso (Linear.constant C K (Fin n → K)) := by
  rw [← A.fibres.finiteFree_iff_constant, A.recover]

#print axioms Linear.finiteFree_iff
#print axioms Linear.finiteFree_iff_rank
#print axioms Linear.finiteFree_iff_constant
#print axioms Internal.finiteFree_iff
end
end ToposProof.Representations
