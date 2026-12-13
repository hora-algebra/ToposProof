import representation.Standard

/-! A nonzero arrow contains the identity line as a retract.
A zero arrow with a live endpoint contains the corresponding simple
diagram. This argument uses an external dual functional. -/
namespace ToposProof.Representations.Parallel
open CategoryTheory CategoryTheory.Limits Vertex
noncomputable section
variable {K I X Y : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem nonzero_case (f : X →ₗ[K] Y) (h : Indecomposable (one f))
    (x : X) (hx : f x ≠ 0) : Nonempty (one f ≅ IdLine K) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx
  let i : IdLine K ⟶ one f :=
    square _ _ (LinearMap.toSpanSingleton K X x) (LinearMap.toSpanSingleton K Y (f x))
      (fun _ a => (map_smul f a x).symm)
  let r : one f ⟶ IdLine K := square _ _ (φ.comp f) φ fun _ _ => rfl
  apply retract_iso h (standard_indec K .both).1 i r
  apply OppRep.Hom.ext
  rintro (_|_) a
  · change K at a
    change φ (f (a • x)) = a
    rw [map_smul, map_smul, hφ, smul_eq_mul, mul_one]
  · change K at a
    change φ (a • f x) = a
    rw [map_smul, hφ, smul_eq_mul, mul_one]

theorem zero_left (h : Indecomposable (one (0 : X →ₗ[K] Y)))
    (x : X) (hx : x ≠ 0) : Nonempty (one (0 : X →ₗ[K] Y) ≅ L K) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx
  let i : L K ⟶ one (0 : X →ₗ[K] Y) :=
    square _ _ (LinearMap.toSpanSingleton K X x) 0 fun _ _ => rfl
  let r : one (0 : X →ₗ[K] Y) ⟶ L K := square _ _ φ 0 fun _ _ => rfl
  apply retract_iso h (left_indec K).1 i r
  apply OppRep.Hom.ext
  rintro (_|_) a
  · change K at a
    change φ (a • x) = a
    rw [map_smul, hφ, smul_eq_mul, mul_one]
  · rfl

theorem zero_right (h : Indecomposable (one (0 : X →ₗ[K] Y)))
    (y : Y) (hy : y ≠ 0) : Nonempty (one (0 : X →ₗ[K] Y) ≅ R K) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hy
  let i : R K ⟶ one (0 : X →ₗ[K] Y) :=
    square _ _ 0 (LinearMap.toSpanSingleton K Y y) fun _ _ => map_zero _
  let r : one (0 : X →ₗ[K] Y) ⟶ R K := square _ _ 0 φ fun _ _ => map_zero _
  apply retract_iso h (right_indec K).1 i r
  apply OppRep.Hom.ext
  rintro (_|_) a
  · rfl
  · change K at a
    change φ (a • y) = a
    rw [map_smul, hφ, smul_eq_mul, mul_one]

theorem classify (f : X →ₗ[K] Y) (h : Indecomposable (one f)) :
    ∃ s, Nonempty (one f ≅ standard K s) := by
  by_cases hn : ∃ x, f x ≠ 0
  · obtain ⟨x, hx⟩ := hn
    exact ⟨.both, nonzero_case f h x hx⟩
  have hf : f = 0 := LinearMap.ext fun x => Classical.byContradiction fun hx => hn ⟨x, hx⟩
  subst f
  by_cases hX : ∃ x : X, x ≠ 0
  · obtain ⟨x, hx⟩ := hX
    exact ⟨.left, zero_left h x hx⟩
  by_cases hY : ∃ y : Y, y ≠ 0
  · obtain ⟨y, hy⟩ := hY
    exact ⟨.right, zero_right h y hy⟩
  exfalso
  apply h.1
  apply (OppRep.zero_iff _).mpr
  rintro (_|_) x
  · exact Classical.byContradiction fun hx => hX ⟨x, hx⟩
  · exact Classical.byContradiction fun hx => hY ⟨x, hx⟩

-- Arbitrary objects of the representation category, including those
-- whose vertex spaces are presented as dependent families.
def presentation (A : OppRep K (Vertex I)) : A ≅ diagram (fun i => A.arrow (edge i)) where
  hom := {
    app := by rintro (_|_) <;> exact LinearMap.id
    commute := by rintro _ _ a x; cases a; rfl }
  inv := {
    app := by rintro (_|_) <;> exact LinearMap.id
    commute := by rintro _ _ a x; cases a; rfl }
  hom_inv_id := OppRep.Hom.ext (by rintro (_|_) x <;> rfl)
  inv_hom_id := OppRep.Hom.ext (by rintro (_|_) x <;> rfl)

theorem three_classes (A : OppRep K (Vertex Unit)) :
    Indecomposable A ↔ ∃! s, Nonempty (A ≅ standard K s) := by
  constructor
  · intro h
    let d : A ≅ one (A.arrow (edge ())) := presentation A
    obtain ⟨s, ⟨e⟩⟩ := classify _ (of_iso d h)
    refine ⟨s, ⟨d ≪≫ e⟩, ?_⟩
    rintro t ⟨u⟩
    exact standard_unique (u.symm ≪≫ d ≪≫ e)
  · rintro ⟨s, ⟨e⟩, _⟩
    exact of_iso e.symm (standard_indec K s)

theorem complex_single :
    (∀ s, VertexFinite (standard ℂ s) ∧ Indecomposable (standard ℂ s)) ∧
    (∀ A : OppRep ℂ (Vertex Unit), VertexFinite A →
      (Indecomposable A ↔ ∃! s, Nonempty (A ≅ standard ℂ s))) :=
  ⟨fun s => ⟨standard_finite _ s, standard_indec _ s⟩, fun A _ => three_classes A⟩

#print axioms three_classes
#print axioms complex_single
end
end ToposProof.Representations.Parallel
