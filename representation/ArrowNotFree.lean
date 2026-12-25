import representation.FreeFormula
import representation.Standard

/-! One arrow and local finite freeness. The quiver `Vertex Unit` has a single
edge `target ⟶ source`, and a presheaf restricts along it from the fibre at
`source` to the fibre at `target`. So a diagram `X → Y` has the fibre `X` at
`source` and `Y` at `target`. The only arrow into `target` is the identity,
while `source` also sees the edge. Consequently at stage `target` local
freeness only counts the dimension of `Y`, and at stage `source` it also asks
that the map be bijective. -/
namespace ToposProof.Representations.Parallel
open Presheaf Base Model Vertex FiniteSyntax CategoryTheory
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {X Y : Type} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- The vector presheaf of a single linear map. -/
abbrev arrowSpace (f : X →ₗ[K] Y) : Linear K (pathSite (Vertex Unit)) := (one f).object

/-- Restriction along the edge is the map itself. -/
theorem res_edge (f : X →ₗ[K] Y) (x : X) :
    (arrowSpace f).space.res (Quiver.Hom.toPath (edge ())) x = f x :=
  oneEdge K _ (one f) (edge ()) x

/-- No edge ends at the vertex `target`. -/
theorem into_target {i : Vertex Unit} (p : Quiver.Path i target) :
    ∃ h : target = i, h ▸ p = (.nil : Quiver.Path (target : Vertex Unit) target) := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ a => cases a

theorem into_source {i : Vertex Unit} (p : Quiver.Path i source) :
    (∃ h : source = i, h ▸ p = (.nil : Quiver.Path (source : Vertex Unit) source)) ∨
      ∃ h : target = i, h ▸ p = Quiver.Hom.toPath (edge ()) := by
  cases p with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons q a =>
    cases a
    obtain ⟨rfl, h⟩ := into_target q
    exact .inr ⟨rfl, congrArg (·.cons (edge ())) h⟩

theorem target_forced (f : X →ₗ[K] Y) (n : ℕ) :
    Forced (finiteFree n) ((arrowSpace f).at_ target) ↔
      Module.Finite K Y ∧ Module.finrank K Y = n := by
  rw [Linear.finiteFree_forced_rank]
  refine ⟨fun h => h.1, fun h => ⟨h, fun j u => ?_⟩⟩
  obtain ⟨rfl, h⟩ := into_target u
  obtain rfl : u = .nil := h
  have e : (arrowSpace f).space.res (.nil : Quiver.Path (target : Vertex Unit) target) = id :=
    funext ((arrowSpace f).space.identity target)
  rw [e]
  exact Function.bijective_id

theorem source_forced (f : X →ₗ[K] Y) (n : ℕ) :
    Forced (finiteFree n) ((arrowSpace f).at_ source) ↔
      (Module.Finite K X ∧ Module.finrank K X = n) ∧ Function.Bijective f := by
  rw [Linear.finiteFree_forced_rank]
  have e : (arrowSpace f).space.res (Quiver.Hom.toPath (edge ())) = f := funext (res_edge f)
  refine ⟨fun h => ⟨h.1, e ▸ h.2 target (Quiver.Hom.toPath (edge ()))⟩,
    fun h => ⟨h.1, fun j u => ?_⟩⟩
  rcases into_source u with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · obtain rfl : u = .nil := h'
    have e : (arrowSpace f).space.res (.nil : Quiver.Path (source : Vertex Unit) source) = id :=
      funext ((arrowSpace f).space.identity source)
    rw [e]
    exact Function.bijective_id
  · obtain rfl : u = Quiver.Hom.toPath (edge ()) := h'
    rw [e]
    exact h.2

/-- A linear map is locally free of rank `n` exactly when it is an
isomorphism between spaces of dimension `n`. -/
theorem arrow_free (f : X →ₗ[K] Y) (n : ℕ) :
    Holds (eval (finiteFree n) (arrowSpace f).symbols.ops) ↔
      (Module.Finite K X ∧ Module.finrank K X = n) ∧ Function.Bijective f := by
  rw [holds_forced]
  refine ⟨fun h => (source_forced f n).mp (h source), fun h i => ?_⟩
  cases i with
  | source => exact (source_forced f n).mpr h
  | target =>
    refine (target_forced f n).mpr ?_
    let e := LinearEquiv.ofBijective f h.2
    have := h.1.1
    exact ⟨.equiv e, e.finrank_eq.symm.trans h.1.2⟩

/-- `K → 0` has finite dimension at both vertices, but no rank. It is free of
rank 0 at the stage `target` and of no rank at the stage `source`. -/
theorem left_not_free (K : Type) [Field K] :
    VertexFinite (L K) ∧
    (∀ n, ¬ Holds (eval (finiteFree n) (L K).object.symbols.ops)) ∧
    (∀ n, Forced (finiteFree n) ((L K).object.at_ target) ↔ n = 0) ∧
    ∀ n, ¬ Forced (finiteFree n) ((L K).object.at_ source) := by
  have no : ¬ Function.Bijective (0 : K →ₗ[K] (PUnit : Type)) := fun h =>
    one_ne_zero (α := K) (h.1 rfl)
  refine ⟨standard_finite K .left, fun n h => no ((arrow_free _ n).mp h).2, fun n => ?_,
    fun n h => no ((source_forced _ n).mp h).2⟩
  refine (target_forced (0 : K →ₗ[K] (PUnit : Type)) n).trans ?_
  rw [Module.finrank_zero_of_subsingleton]
  exact ⟨fun h => h.2.symm, fun h => ⟨inferInstance, h.symm⟩⟩

/-- `0 → K` likewise. It is free of rank 1 at the stage `target`. -/
theorem right_not_free (K : Type) [Field K] :
    VertexFinite (R K) ∧
    (∀ n, ¬ Holds (eval (finiteFree n) (R K).object.symbols.ops)) ∧
    (∀ n, Forced (finiteFree n) ((R K).object.at_ target) ↔ n = 1) ∧
    ∀ n, ¬ Forced (finiteFree n) ((R K).object.at_ source) := by
  have no : ¬ Function.Bijective (0 : (PUnit : Type) →ₗ[K] K) := fun h => by
    obtain ⟨x, hx⟩ := h.2 1
    exact zero_ne_one hx
  refine ⟨standard_finite K .right, fun n h => no ((arrow_free _ n).mp h).2, fun n => ?_,
    fun n h => no ((source_forced _ n).mp h).2⟩
  refine (target_forced (0 : (PUnit : Type) →ₗ[K] K) n).trans ?_
  rw [Module.finrank_self]
  exact ⟨fun h => h.2.symm, fun h => ⟨inferInstance, h.symm⟩⟩

/-- `K → K` with the identity is free of rank 1 and of no other rank. -/
theorem identity_free (K : Type) [Field K] (n : ℕ) :
    Holds (eval (finiteFree n) (IdLine K).object.symbols.ops) ↔ n = 1 := by
  refine (arrow_free (LinearMap.id : K →ₗ[K] K) n).trans ?_
  rw [Module.finrank_self]
  exact ⟨fun h => h.1.2.symm, fun h => ⟨⟨inferInstance, h.symm⟩, Function.bijective_id⟩⟩

/-! ## Points do not cover -/

/-- An object of the site as a point of the topos. Restriction along it takes the fibre. -/
def vertexPoint (i : C.Obj) : SiteMap pointSite C where
  obj _ := i
  hom _ := C.id i
  id _ := rfl
  comp _ _ := (C.id_comp _).symm

theorem point_free (A : Linear K C) (i : C.Obj) (n : ℕ) :
    Holds (eval (finiteFree n) (A.pull (vertexPoint i)).symbols.ops) ↔
      Module.Finite K (A.space.obj i) ∧ Module.finrank K (A.space.obj i) = n := by
  rw [Linear.finiteFree_iff_rank]
  refine ⟨fun h => h.1 (), fun h => ⟨fun _ => h, fun _ _ _ => ?_⟩⟩
  have e : A.space.res (C.id i) = id := funext (A.space.identity i)
  change Function.Bijective (A.space.res (C.id i))
  rw [e]
  exact Function.bijective_id

/-- The two vertices detect equality of maps of presheaves on the arrow. -/
theorem points_faithful {A B : Linear K C} (f g : A ⟶ B)
    (h : ∀ i, (Linear.pullFunctor (vertexPoint i)).map f =
      (Linear.pullFunctor (vertexPoint i)).map g) : f = g :=
  Linear.Hom.ext fun i x => congrArg (fun t : A.pull (vertexPoint i) ⟶ B.pull (vertexPoint i) =>
    t.app () x) (h i)

/-- The zero map `K → K` is free of rank 1 at each of the two points and is
free of no rank on the arrow. The vertices are jointly faithful, but freeness
at both of them does not give freeness. A cover of the terminal presheaf must
contain an element over the vertex whose slice sees the arrow. -/
theorem points_not_cover (K : Type) [Field K] :
    (∀ i, Holds (eval (finiteFree 1)
      ((arrowSpace (0 : K →ₗ[K] K)).pull (vertexPoint i)).symbols.ops)) ∧
    ∀ n, ¬ Holds (eval (finiteFree n) (arrowSpace (0 : K →ₗ[K] K)).symbols.ops) := by
  constructor
  · intro i
    rw [point_free]
    cases i
    · exact ⟨(inferInstance : Module.Finite K K), Module.finrank_self K⟩
    · exact ⟨(inferInstance : Module.Finite K K), Module.finrank_self K⟩
  · intro n h
    exact one_ne_zero (α := K) (((arrow_free _ n).mp h).2.1 rfl)

#print axioms left_not_free
#print axioms right_not_free
#print axioms identity_free
#print axioms points_not_cover
end
end ToposProof.Representations.Parallel
