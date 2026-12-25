import representation.Pointwise
import representation.Slices
import representation.FiniteSyntax

/-! The internal formula "there is a linear isomorphism from V to W". An
element of the exponential over a stage `i` is a map between the
restrictions to the slice over `i`. Hence the formula holds at `i` exactly
when the two spaces become isomorphic over `i`, and it is valid exactly when
they are locally isomorphic. Global points of the predicate `inversePair`
are global isomorphisms. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model FiniteSyntax
noncomputable section
variable {K : Type} [Field K] {C D : Small.{0}} {i j : C.Obj}

/-! ## The formula at a stage -/

section Stage
variable {M : Model (category C)} {g : Ctx} {a b c : Ty}

/-- Two consecutive universal quantifiers need only one change of stage. -/
theorem forced_all₂ (p : Form (b :: a :: g)) (ρ : At M g i) :
    Forced (.bind .all (.bind .all p)) ρ ↔
      ∀ j (u : C.Hom j i) (x : (M.obj a : Presheaf C).obj j) (y : (M.obj b : Presheaf C).obj j),
        Forced p (((ρ.res u).cons x).cons y) := by
  constructor
  · intro h j u x y
    have e := (forced_all _ _).mp ((forced_all _ _).mp h j u x) j (C.id j) y
    rwa [At.res_id] at e
  · intro h
    refine (forced_all _ _).mpr fun j u x => (forced_all _ _).mpr fun k v y => ?_
    rw [At.res_cons, At.res_comp]
    exact h _ _ _ _

/-- A named binary operation is computed in the fibre. -/
theorem value_named₂ (f : Map (prod (M.obj a) (M.obj b)) (M.obj c)) (t : Tm g (op a b c))
    (ρ : At M g i) (h : value t ρ = (named₂ f).app (i := i) PUnit.unit)
    (x : Tm g a) (y : Tm g b) :
    value (app₂ t x y) ρ = f.app (i := i) (value x ρ, value y ρ) := by
  rw [value_app, value_app, h]
  change f.app ((M.obj a : Presheaf C).res (C.id i) (value x ρ), value y ρ) = _
  rw [identity]

theorem named₂_res {X Y Z : Presheaf C} (f : Map (prod X Y) Z) (u : C.Hom j i) :
    (expo X (expo Y Z)).res u ((named₂ f).app PUnit.unit) = (named₂ f).app PUnit.unit :=
  ((named₂ f).natural u PUnit.unit).symm

/-- A function applied under two quantifiers uses its component at the new stage. -/
theorem value_run (f : Tm g (.arr a b)) (ρ : At M g i) (u : C.Hom j i) {d e : Ty}
    (x : (M.obj d : Presheaf C).obj j) (y : (M.obj e : Presheaf C).obj j) (t : Tm (e :: d :: g) a) :
    value (.bin .app (wk (wk f)) t) (((ρ.res u).cons x).cons y) =
      (value f ρ).run u (value t (((ρ.res u).cons x).cons y)) := by
  rw [value_app, value_wk, value_wk, value_res]
  change (value f ρ).run (C.comp (C.id j) u) _ = _
  rw [C.id_comp]

/-- The formula `respects` says that a coherent family preserves both operations
at every arrow into the stage. -/
theorem forced_respects (f : Tm g (.arr a b)) (plus : Tm g (op a a a)) (smul : Tm g (op R a a))
    (plus' : Tm g (op b b b)) (smul' : Tm g (op R b b)) (ρ : At M g i)
    (P : Map (prod (M.obj a) (M.obj a)) (M.obj a)) (S : Map (prod (M.obj R) (M.obj a)) (M.obj a))
    (P' : Map (prod (M.obj b) (M.obj b)) (M.obj b)) (S' : Map (prod (M.obj R) (M.obj b)) (M.obj b))
    (hP : value plus ρ = (named₂ P).app (i := i) PUnit.unit)
    (hS : value smul ρ = (named₂ S).app (i := i) PUnit.unit)
    (hP' : value plus' ρ = (named₂ P').app (i := i) PUnit.unit)
    (hS' : value smul' ρ = (named₂ S').app (i := i) PUnit.unit) :
    Forced (respects f plus smul plus' smul') ρ ↔
      (∀ j (u : C.Hom j i) (x y : (M.obj a : Presheaf C).obj j),
        (value f ρ).run u (P.app (x, y)) =
          P'.app ((value f ρ).run u x, (value f ρ).run u y)) ∧
      ∀ j (u : C.Hom j i) (c : (M.obj R : Presheaf C).obj j) (x : (M.obj a : Presheaf C).obj j),
        (value f ρ).run u (S.app (c, x)) = S'.app (c, (value f ρ).run u x) := by
  have lift {d e t₁ t₂ t₃ : Ty} {q : Tm g (op t₁ t₂ t₃)}
      {Q : Map (prod (M.obj t₁) (M.obj t₂)) (M.obj t₃)}
      (h : value q ρ = (named₂ Q).app (i := i) PUnit.unit) {j} (u : C.Hom j i)
      (x : (M.obj d : Presheaf C).obj j) (y : (M.obj e : Presheaf C).obj j) :
      value (wk (wk q)) (((ρ.res u).cons x).cons y) = (named₂ Q).app (i := j) PUnit.unit := by
    rw [value_wk, value_wk, value_res, h]
    exact named₂_res Q u
  rw [respects, forced_and, forced_all₂, forced_all₂]
  refine and_congr (forall_congr' fun j => forall_congr' fun u => forall_congr' fun x =>
    forall_congr' fun y => ?_) (forall_congr' fun j => forall_congr' fun u =>
    forall_congr' fun x => forall_congr' fun y => ?_)
  · rw [forced_eq, value_run, value_named₂ P _ _ (lift hP u x y),
      value_named₂ P' _ _ (lift hP' u x y), value_run, value_run, value_var, value_var]
    rfl
  · rw [forced_eq, value_run, value_named₂ S _ _ (lift hS u x y),
      value_named₂ S' _ _ (lift hS' u x y), value_run, value_var, value_var]
    rfl

theorem forced_cancels (f : Tm g (.arr a b)) (h : Tm g (.arr b a)) (ρ : At M g i) :
    Forced (cancels f h) ρ ↔ ∀ j (u : C.Hom j i) (x : (M.obj a : Presheaf C).obj j),
      (value h ρ).run u ((value f ρ).run u x) = x := by
  rw [cancels, forced_all]
  refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun x => ?_
  rw [forced_eq, value_app, value_app, value_wk, value_wk, value_res, value_res, value_var]
  change (value h ρ).run (C.comp (C.id j) u) ((value f ρ).run (C.comp (C.id j) u) x) = x ↔ _
  rw [C.id_comp]

end Stage

/-! ## Two spaces in one model -/

variable (A B : Linear K C)

/-- The scalars and the two spaces interpret the three sorts. -/
abbrev isoModel : Model (category C) := ⟨fun
  | 0 => const C K
  | 1 => A.space
  | _ => B.space⟩

def isoEnv : (isoModel A B).Env isoCtx (category C).one :=
  ((isoModel A B).taut []).cons (a := op R W W) (named₂ B.smul)
  |>.cons (a := op W W W) (named₂ B.plus)
  |>.cons (a := op R V V) (named₂ A.smul)
  |>.cons (a := op V V V) (named₂ A.plus)

variable {A B}

/-- The parameters of `inversePair` at a stage. -/
def pairAt (φ : (expo A.space B.space).obj i) (ψ : (expo B.space A.space).obj i) :
    At (isoModel A B) (.arr W V :: .arr V W :: isoCtx) i :=
  ((At.of (isoEnv A B) i).cons (a := .arr V W) φ).cons (a := .arr W V) ψ

/-- The two families are linear and mutually inverse at every arrow into the stage. -/
structure InverseAt (φ : (expo A.space B.space).obj i) (ψ : (expo B.space A.space).obj i) :
    Prop where
  add : ∀ j (u : C.Hom j i) (x y : A.space.obj j), φ.run u (x + y) = φ.run u x + φ.run u y
  scale : ∀ j (u : C.Hom j i) (c : K) (x : A.space.obj j), φ.run u (c • x) = c • φ.run u x
  left : ∀ j (u : C.Hom j i) (x : A.space.obj j), ψ.run u (φ.run u x) = x
  right : ∀ j (u : C.Hom j i) (y : B.space.obj j), φ.run u (ψ.run u y) = y

theorem forced_inversePair (φ : (expo A.space B.space).obj i)
    (ψ : (expo B.space A.space).obj i) : Forced inversePair (pairAt φ ψ) ↔ InverseAt φ ψ := by
  have r := forced_respects (M := isoModel A B) (a := V) (b := W) (.var (.s .z))
    (.var (.s (.s .z))) (.var (.s (.s (.s .z)))) (.var (.s (.s (.s (.s .z)))))
    (.var (.s (.s (.s (.s (.s .z)))))) (pairAt φ ψ) A.plus A.smul B.plus B.smul
    (value_var _ _) (value_var _ _) (value_var _ _) (value_var _ _)
  rw [inversePair, forced_and, forced_and, forced_cancels, forced_cancels, r, value_var, value_var]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h => ⟨⟨h.add, h.scale⟩, h.left, h.right⟩⟩

/-! ## Coherent families and maps over the slice -/

/-- A map over the slice is a coherent family of linear maps. -/
def familyOf (f : A.over i ⟶ B.over i) : (expo A.space B.space).obj i where
  run {j} u x := f.app ⟨j, u⟩ x
  natural {j k} u v x :=
    (f.natural (i := (⟨k, C.comp v u⟩ : (slice C i).Obj)) (j := ⟨j, u⟩) ⟨v, rfl⟩ x).symm

/-- A coherent family that is linear at every arrow is a map over the slice. -/
def mapOf (φ : (expo A.space B.space).obj i)
    (add : ∀ j (u : C.Hom j i) (x y : A.space.obj j), φ.run u (x + y) = φ.run u x + φ.run u y)
    (scale : ∀ j (u : C.Hom j i) (c : K) (x : A.space.obj j), φ.run u (c • x) = c • φ.run u x) :
    A.over i ⟶ B.over i where
  app z := { toFun := φ.run z.2, map_add' := add _ z.2, map_smul' := scale _ z.2 }
  natural {_ w} u x := (congrArg (fun v => φ.run v (A.space.res u.1 x)) u.2.symm).trans
    (φ.natural w.2 u.1 x).symm

theorem InverseAt.add_back {φ : (expo A.space B.space).obj i} {ψ : (expo B.space A.space).obj i}
    (h : InverseAt φ ψ) (j) (u : C.Hom j i) (x y : B.space.obj j) :
    ψ.run u (x + y) = ψ.run u x + ψ.run u y := by
  conv_lhs => rw [← h.right j u x, ← h.right j u y, ← h.add, h.left]

theorem InverseAt.scale_back {φ : (expo A.space B.space).obj i}
    {ψ : (expo B.space A.space).obj i} (h : InverseAt φ ψ) (j) (u : C.Hom j i) (c : K)
    (x : B.space.obj j) : ψ.run u (c • x) = c • ψ.run u x := by
  conv_lhs => rw [← h.right j u x, ← h.scale, h.left]

/-- Inverse pairs in the exponentials over `i` are the isomorphisms over the slice. -/
def stageEquiv (A B : Linear K C) (i : C.Obj) : (A.over i ≅ B.over i) ≃
    { p : (expo A.space B.space).obj i × (expo B.space A.space).obj i //
      Forced inversePair (pairAt p.1 p.2) } where
  toFun d := ⟨(familyOf d.hom, familyOf d.inv), (forced_inversePair _ _).mpr {
    add := fun _ _ _ _ => map_add _ _ _
    scale := fun _ _ _ _ => map_smul _ _ _
    left := fun j u x => congrArg (fun f : A.over i ⟶ A.over i => f.app ⟨j, u⟩ x) d.hom_inv_id
    right := fun j u x =>
      congrArg (fun f : B.over i ⟶ B.over i => f.app ⟨j, u⟩ x) d.inv_hom_id }⟩
  invFun p :=
    have h := (forced_inversePair _ _).mp p.2
    { hom := mapOf p.1.1 h.add h.scale
      inv := mapOf p.1.2 h.add_back h.scale_back
      hom_inv_id := Linear.Hom.ext fun z x => h.left z.1 z.2 x
      inv_hom_id := Linear.Hom.ext fun z x => h.right z.1 z.2 x }
  left_inv _ := Iso.ext (Linear.Hom.ext fun _ _ => rfl)
  right_inv _ := rfl

/-- The formula holds at `i` exactly when the spaces are isomorphic over the slice. -/
theorem forced_isomorphic (A B : Linear K C) (i : C.Obj) :
    Forced isomorphic (At.of (isoEnv A B) i) ↔ Nonempty (A.over i ≅ B.over i) := by
  rw [isomorphic, forced_ex]
  constructor
  · rintro ⟨φ, h⟩
    obtain ⟨ψ, h⟩ := (forced_ex _ _).mp h
    exact ⟨(stageEquiv A B i).symm ⟨(φ, ψ), h⟩⟩
  · rintro ⟨d⟩
    have h := (stageEquiv A B i d).2
    exact ⟨_, (forced_ex _ _).mpr ⟨_, h⟩⟩

/-- The internal formula expresses local isomorphism. -/
theorem iso_formula (A B : Linear K C) :
    Holds (eval isomorphic (isoEnv A B)) ↔ A.LocallyIso B := by
  rw [holds_forced]
  exact forall_congr' (forced_isomorphic A B)

/-! ## Global witnesses -/

/-- The parameters of `inversePair` given by global points of the two exponentials. -/
def pairEnv (f : Map (const C PUnit) (expo A.space B.space))
    (h : Map (const C PUnit) (expo B.space A.space)) :
    (isoModel A B).Env (.arr W V :: .arr V W :: isoCtx) (category C).one :=
  ((isoEnv A B).cons (a := .arr V W) f).cons (a := .arr W V) h

theorem pairEnv_at (f : Map (const C PUnit) (expo A.space B.space))
    (h : Map (const C PUnit) (expo B.space A.space)) (i : C.Obj) :
    At.of (pairEnv f h) i = pairAt (f.app PUnit.unit) (h.app PUnit.unit) := by
  apply At.ext
  intro _ v
  match v with
  | .z => rfl
  | .s .z => rfl
  | .s (.s _) => rfl

/-- The component of a global point at an arrow is its component at the source. -/
theorem point_run {X Y : Presheaf C} (f : Map (const C PUnit) (expo X Y)) (u : C.Hom j i)
    (x : X.obj j) : (f.app (i := i) PUnit.unit).run u x =
      (f.app (i := j) PUnit.unit).run (C.id j) x := by
  have e := congrArg (fun φ : Family X Y j => φ.run (C.id j) x) (f.natural u PUnit.unit)
  change _ = (f.app (i := i) PUnit.unit).run (C.comp (C.id j) u) x at e
  rw [C.id_comp] at e
  exact e.symm

theorem point_natural {X Y : Presheaf C} (f : Map (const C PUnit) (expo X Y)) (u : C.Hom j i)
    (x : X.obj i) : (f.app (i := j) PUnit.unit).run (C.id j) (X.res u x) =
      Y.res u ((f.app (i := i) PUnit.unit).run (C.id i) x) := by
  rw [(f.app (i := i) PUnit.unit).natural, C.comp_id, point_run f u]

/-- Global isomorphisms are the global points of the predicate `inversePair`. -/
def globalEquiv (A B : Linear K C) : (A ≅ B) ≃
    { p : Map (const C PUnit) (expo A.space B.space) × Map (const C PUnit) (expo B.space A.space) //
      Holds (eval inversePair (pairEnv p.1 p.2)) } where
  toFun d := ⟨(named d.hom.map, named d.inv.map), (holds_forced _ _).mpr fun i => by
    rw [pairEnv_at]
    exact (stageEquiv A B i ((Linear.pullFunctor (forget C i)).mapIso d)).2⟩
  invFun p :=
    have h := fun i => (forced_inversePair _ _).mp ((pairEnv_at p.1.1 p.1.2 i) ▸
      (holds_forced _ _).mp p.2 i)
    { hom := {
        app := fun i => {
          toFun := (p.1.1.app (i := i) PUnit.unit).run (C.id i)
          map_add' := (h i).add _ _
          map_smul' := (h i).scale _ _ }
        natural := point_natural p.1.1 }
      inv := {
        app := fun i => {
          toFun := (p.1.2.app (i := i) PUnit.unit).run (C.id i)
          map_add' := (h i).add_back _ _
          map_smul' := (h i).scale_back _ _ }
        natural := point_natural p.1.2 }
      hom_inv_id := Linear.Hom.ext fun i x => (h i).left _ _ x
      inv_hom_id := Linear.Hom.ext fun i x => (h i).right _ _ x }
  left_inv _ := Iso.ext (Linear.Hom.ext fun _ _ => rfl)
  right_inv p := Subtype.ext (Prod.ext
    (Map.ext fun _ _ => Family.ext fun _ u x => (point_run p.1.1 u x).symm)
    (Map.ext fun _ _ => Family.ext fun _ u x => (point_run p.1.2 u x).symm))

/-- The same predicate has a global witness exactly when there is a global isomorphism. -/
theorem global_witness (A B : Linear K C) :
    (∃ f h, Holds (eval inversePair (pairEnv (A := A) (B := B) f h))) ↔ Nonempty (A ≅ B) :=
  ⟨fun ⟨f, h, e⟩ => ⟨(globalEquiv A B).symm ⟨(f, h), e⟩⟩,
    fun ⟨d⟩ => ⟨_, _, (globalEquiv A B d).2⟩⟩

/-- A global isomorphism makes the existential formula valid. -/
theorem global_to_internal (d : A ≅ B) : Holds (eval isomorphic (isoEnv A B)) :=
  (iso_formula A B).mpr (Linear.locally_of_iso d)

/-- An isomorphism restricts to a linear equivalence at every stage. -/
def Linear.isoAt (d : A ≅ B) (i : C.Obj) : A.space.obj i ≃ₗ[K] B.space.obj i :=
  .ofLinearMap (d.hom.app i) (d.inv.app i)
    (LinearMap.ext fun x => congrArg (fun f : B ⟶ B => f.app i x) d.inv_hom_id)
    (LinearMap.ext fun x => congrArg (fun f : A ⟶ A => f.app i x) d.hom_inv_id)

/-! ## Restriction -/

/-- The global witness of an isomorphism has, at stage `i`, the value that
belongs to its restriction to the slice over `i`. -/
theorem comparison_stage (d : A ≅ B) (i : C.Obj) :
    ((globalEquiv A B d).1.1.app (i := i) PUnit.unit,
      (globalEquiv A B d).1.2.app (i := i) PUnit.unit) =
      (stageEquiv A B i ((Linear.pullFunctor (forget C i)).mapIso d)).1 := rfl

/-- Restriction of witnesses along an arrow is restriction of isomorphisms between slices. -/
theorem stage_restrict (d : A.over i ≅ B.over i) (u : C.Hom j i) :
    (stageEquiv A B j ((Linear.pullFunctor (post u)).mapIso d)).1 =
      ((expo A.space B.space).res u (stageEquiv A B i d).1.1,
        (expo B.space A.space).res u (stageEquiv A B i d).1.2) := rfl

namespace Linear

theorem LocallyIso.refl (A : Linear K C) : A.LocallyIso A := fun _ => ⟨Iso.refl _⟩

theorem LocallyIso.symm (h : A.LocallyIso B) : B.LocallyIso A := fun i => (h i).map Iso.symm

theorem LocallyIso.trans {E : Linear K C} (h : A.LocallyIso B) (k : B.LocallyIso E) :
    A.LocallyIso E := fun i => (h i).elim fun d => (k i).map (d ≪≫ ·)

theorem locallyIso_equivalence : Equivalence (LocallyIso (K := K) (C := C)) :=
  ⟨LocallyIso.refl, LocallyIso.symm, LocallyIso.trans⟩

end Linear

/-- A functor carries the slice over `k` to the slice over its value. -/
def SiteMap.onSlice (F : SiteMap D C) (k : D.Obj) : SiteMap (slice D k) (slice C (F.obj k)) where
  obj x := ⟨F.obj x.1, F.hom x.2⟩
  hom u := ⟨F.hom u.1, by rw [← F.comp, u.2]⟩
  id _ := Subtype.ext (F.id _)
  comp _ _ := Subtype.ext (F.comp _ _)

/-- Local isomorphism is stable under restriction along any functor of sites. -/
theorem Linear.LocallyIso.pull (F : SiteMap D C) (h : A.LocallyIso B) :
    (A.pull F).LocallyIso (B.pull F) :=
  fun k => (h (F.obj k)).map (Linear.pullFunctor (F.onSlice k)).mapIso

/-- Validity of the formula is stable under restriction along any functor of sites. -/
theorem iso_formula_pull (F : SiteMap D C) (h : Holds (eval isomorphic (isoEnv A B))) :
    Holds (eval isomorphic (isoEnv (A.pull F) (B.pull F))) :=
  (iso_formula _ _).mpr (((iso_formula _ _).mp h).pull F)

/-- With a terminal stage there is no difference between local and global isomorphism. -/
theorem iso_formula_terminal (t : C.Obj) (into : ∀ j, C.Hom j t)
    (unique : ∀ {j} (u v : C.Hom j t), u = v) (A B : Linear K C) :
    Holds (eval isomorphic (isoEnv A B)) ↔ Nonempty (A ≅ B) := by
  refine ⟨fun h => ?_, fun ⟨d⟩ => global_to_internal d⟩
  let graph : SiteMap C (slice C t) := {
    obj := fun j => ⟨j, into j⟩
    hom := fun u => ⟨u, unique _ _⟩
    id := fun _ => rfl
    comp := fun _ _ => rfl }
  exact ((iso_formula A B).mp h t).map (Linear.pullFunctor graph).mapIso

/-- Over a slice the formula is valid exactly when there is an isomorphism. -/
theorem iso_formula_slice (i : C.Obj) (A B : Linear K (slice C i)) :
    Holds (eval isomorphic (isoEnv A B)) ↔ Nonempty (A ≅ B) :=
  iso_formula_terminal (C := slice C i) ⟨i, C.id i⟩ (fun x => ⟨x.2, C.comp_id _⟩)
    (fun u v => Subtype.ext (by
      have hu := u.2
      have hv := v.2
      rw [C.comp_id] at hu hv
      exact hu.trans hv.symm)) A B

/-- Validity can be tested after restriction to all slices. -/
theorem iso_formula_over (A B : Linear K C) : Holds (eval isomorphic (isoEnv A B)) ↔
    ∀ i, Holds (eval isomorphic (isoEnv (A.over i) (B.over i))) := by
  rw [iso_formula]
  exact forall_congr' fun i => (iso_formula_slice i _ _).symm

#print axioms iso_formula
#print axioms forced_isomorphic
#print axioms global_witness
#print axioms iso_formula_slice
#print axioms iso_formula_pull
#print axioms Linear.locallyIso_equivalence
end
end ToposProof.Representations
