import representation.RigidFinite

/-! Finite representation type is positivity of the Tits form. If V is a brick
with a cocycle c that is not a coboundary, then f ↦ f ∘ c embeds the
endomorphisms of V in its self-extensions, since they form a division algebra.
So the Tits form is at most zero on the dimension vector of V, and positivity
leaves only rigid indecomposables.

In finite type the dimension vector is a bijection from the isomorphism classes
of indecomposables onto the vectors of natural numbers on which the form is one.
The number of classes depends neither on the field nor on the orientation of
the edges. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits
open Parallel (VertexFinite Classes FiniteIndecomposable realizeFinite)
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q] {V : OppRep K Q}

/-- Composition of a cocycle with an endomorphism. -/
def compose (c : Cocycle V V) : Homs V V →ₗ[K] Cocycle V V where
  toFun f e := (f.val e.1).comp (c e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compose_injective (b : Brick V) {c : Cocycle V V}
    (n : c ∉ LinearMap.range (coboundary V V)) :
    Function.Injective ((LinearMap.range (coboundary V V)).mkQ.comp (compose c)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f z => ?_
  obtain ⟨h, e⟩ := (Submodule.Quotient.mk_eq_zero _ (x := compose c f)).mp z
  rcases b.2 (kernelHom V V f) with z | iso
  · exact homs_ext (OppRep.Hom.at_eq z)
  · let g := inv (kernelHom V V f)
    have gf (i) (x : V.V i) : g.app i (f.val i x) = x := OppRep.Hom.at_eq (IsIso.hom_inv_id _) i x
    refine (n ⟨fun i => (g.app i).comp (h i), funext fun ⟨i, j, a⟩ => LinearMap.ext fun x => ?_⟩).elim
    have k := congrArg (g.app i) (LinearMap.congr_fun (congrFun e ⟨i, j, a⟩) x)
    change V.arrow a (g.app j (h j x)) - g.app i (h i (V.arrow a x)) = c ⟨i, j, a⟩ x
    rw [← g.commute, ← map_sub]
    exact k.trans (gf i _)

section Euler
variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- The Tits form is at most zero on a brick with a nontrivial self-extension. -/
theorem brick_nonpos (hV : VertexFinite V) (b : Brick V) (r : ¬ Rigid V) :
    Tits.tits (edges Q) (Tits.cast (dimVec V)) ≤ 0 := by
  have (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  have fV : ∀ i, Module.Finite K (V.V i) := hV
  obtain ⟨c, n⟩ : ∃ c, c ∉ LinearMap.range (coboundary V V) := by
    by_contra h
    exact r fun c => not_not.mp (not_exists.mp h c)
  have le : homDim V V ≤ Module.finrank K (Ext V V) :=
    LinearMap.finrank_le_finrank_of_injective (compose_injective b n)
  rw [Tits.tits, euler_dim hV hV]
  omega

omit [∀ i j : Q, Finite (i ⟶ j)] in
theorem dimVec_ne (hV : VertexFinite V) (n : ¬ IsZero V) : dimVec V ≠ 0 := fun z =>
  (size_pos hV n).ne' (Finset.sum_eq_zero fun i _ => congrFun z i)

theorem rigid_of_tits (p : ∀ d : Q → ℕ, d ≠ 0 → 0 < Tits.tits (edges Q) (Tits.cast d))
    (hV : VertexFinite V) (ind : Indecomposable V) : Rigid V := by
  by_contra r
  obtain ⟨B, hB, b, rB⟩ := nonrigid_brick hV ind fun k => r k.2
  exact absurd (p _ (dimVec_ne hB b.1)) (brick_nonpos hB b rB).not_gt

end Euler

/-- A quiver with finitely many vertices has finite representation type over a field
exactly when it has finitely many edges and its Tits form is positive. -/
theorem finite_iff_tits (K Q : Type) [Field K] [Quiver.{0} Q] [Fintype Q] :
    Finite (Classes K Q) ↔ (∀ i j : Q, Finite (i ⟶ j)) ∧
      ∀ d : Q → ℕ, d ≠ 0 → 0 < Tits.tits (edges Q) (Tits.cast d) :=
  ⟨fun h => ⟨edges_finite (finite_implies_rigid h), (finite_roots h).1⟩,
    fun ⟨_, p⟩ => rigid_implies_finite fun _ hV ind => rigid_of_tits p hV ind⟩

/-- Only scalar endomorphisms leave no room for a decomposition. -/
theorem indec_of_scalar (hV : ¬ IsZero V) (one : homDim V V = 1) : Indecomposable V := by
  refine OppRep.indecomposable_iff.mpr ⟨hV, fun f e => ?_⟩
  let u : Homs V V := ⟨fun _ => LinearMap.id, (coboundary_eq_zero _).mpr fun _ _ => rfl⟩
  have hu : u ≠ 0 := fun z => hV ((OppRep.zero_iff V).mpr fun i x => homs_eq z i x)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).mp one ((kernelHom V V).symm f)
  have s (i) (x : V.V i) : c • x = f.app i x := homs_eq hc i x
  by_cases z : c = 0
  · left
    exact OppRep.Hom.ext fun i x => by
      rw [← s, z, zero_smul]
      rfl
  · right
    refine OppRep.Hom.ext fun i x => ?_
    have k : f.app i (f.app i x) = f.app i x := OppRep.Hom.at_eq e i x
    rw [← s i (f.app i x)] at k
    exact smul_right_injective _ z (k.trans (s i x).symm)

/-- The vectors of natural numbers on which the Tits form is one. -/
abbrev Roots (Q : Type) [Quiver.{0} Q] [Fintype Q] :=
  {d : Q → ℕ // Tits.tits (edges Q) (Tits.cast d) = 1}

/-- The dimension vector of an isomorphism class. -/
def classDim : Classes K Q → Q → ℕ :=
  Quotient.lift (fun X : FiniteIndecomposable K Q => dimVec (readDiagram X.val))
    fun _ _ ⟨d⟩ => dimVec_iso ((quiverEquivalence K Q).functor.mapIso d)

theorem classDim_realize (hV : VertexFinite V) (ind : Indecomposable V) :
    classDim (Quotient.mk _ (realizeFinite V hV ind)) = dimVec V :=
  dimVec_iso ((quiverEquivalence K Q).counitIso.app V)

section Roots
variable [Fintype Q]

theorem classDim_root (fin : Finite (Classes K Q)) (c : Classes K Q) :
    Tits.tits (edges Q) (Tits.cast (classDim c)) = 1 := by
  obtain ⟨X, rfl⟩ := Quotient.exists_rep c
  exact ((finite_roots fin).2.1 _ X.property.1 ((read_indec _).mp X.property.2)).2

/-- In finite type the dimension vector is a bijection from the classes of
indecomposables onto the roots of the Tits form. -/
theorem roots_bijective (fin : Finite (Classes K Q)) :
    Function.Bijective (fun c => ⟨classDim c, classDim_root fin c⟩ : Classes K Q → Roots Q) := by
  have rigid := finite_implies_rigid fin
  have := edges_finite rigid
  constructor
  · intro c d e
    obtain ⟨X, rfl⟩ := Quotient.exists_rep c
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep d
    obtain ⟨t⟩ := (finite_roots fin).2.2 _ _ X.property.1 Y.property.1
      ((read_indec _).mp X.property.2) ((read_indec _).mp Y.property.2) (congrArg Subtype.val e)
    exact Quotient.sound ⟨(quiverEquivalence K Q).functor.preimageIso t⟩
  · rintro ⟨d, hd⟩
    obtain ⟨V, hV, rfl, r⟩ := exists_rigid rigid d
    have one : homDim V V = 1 := by
      have := euler_noExt hV hV r
      rw [Tits.tits] at hd
      omega
    have nz : ¬ IsZero V := fun z => by
      have zero : dimVec V = 0 := funext fun i => by
        have : Subsingleton (V.V i) := ⟨fun x y =>
          ((OppRep.zero_iff V).mp z i x).trans ((OppRep.zero_iff V).mp z i y).symm⟩
        exact Module.finrank_zero_of_subsingleton
      rw [zero] at hd
      simp [Tits.tits, Tits.euler, Tits.cast] at hd
    exact ⟨Quotient.mk _ (realizeFinite V hV (indec_of_scalar nz one)),
      Subtype.ext (classDim_realize hV _)⟩

theorem card_roots (fin : Finite (Classes K Q)) : Nat.card (Classes K Q) = Nat.card (Roots Q) :=
  Nat.card_eq_of_bijective _ (roots_bijective fin)

end Roots

section Graph
variable {P : Type} [Quiver.{0} P]

/-- A bijection of the vertices under which the edges between any two vertices,
counted in both directions, correspond. Orientations are ignored. -/
def SameGraph (f : P ≃ Q) : Prop :=
  ∀ i j : P, Nonempty (((i ⟶ j) ⊕ (j ⟶ i)) ≃ ((f i ⟶ f j) ⊕ (f j ⟶ f i)))

theorem SameGraph.edges {f : P ≃ Q} (h : SameGraph f) (e : ∀ i j : P, Finite (i ⟶ j)) :
    ∀ i j : Q, Finite (i ⟶ j) := by
  intro i j
  obtain ⟨i, rfl⟩ := f.surjective i
  obtain ⟨j, rfl⟩ := f.surjective j
  obtain ⟨t⟩ := h i j
  have := Finite.of_equiv _ t
  exact Finite.of_injective (Sum.inl : _ → (f i ⟶ f j) ⊕ (f j ⟶ f i)) Sum.inl_injective

variable [Fintype P] [Fintype Q]

theorem SameGraph.tits {f : P ≃ Q} (h : SameGraph f) (eP : ∀ i j : P, Finite (i ⟶ j))
    (x : Q → ℤ) : Tits.tits (Representations.edges P) (x ∘ f) =
      Tits.tits (Representations.edges Q) x := by
  have eQ := h.edges eP
  have count (i j : P) : (Representations.edges P i j : ℤ) + Representations.edges P j i =
      Representations.edges Q (f i) (f j) + Representations.edges Q (f j) (f i) := by
    obtain ⟨t⟩ := h j i
    have := Nat.card_congr t
    rw [Nat.card_sum, Nat.card_sum] at this
    exact_mod_cast this
  have double {ι : Type} [Fintype ι] (m : ι → ι → ℕ) (y : ι → ℤ) :
      2 * ∑ i, ∑ j, m i j * (y i * y j) = ∑ i, ∑ j, ((m i j : ℤ) + m j i) * (y i * y j) := by
    have swap : ∑ i, ∑ j, (m i j : ℤ) * (y i * y j) = ∑ i, ∑ j, (m j i : ℤ) * (y i * y j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [add_mul, Finset.sum_add_distrib]
    rw [← swap]
    ring
  have cross : ∑ i, ∑ j, ((Representations.edges P i j : ℤ) + Representations.edges P j i) *
        ((x ∘ f) i * (x ∘ f) j) =
      ∑ i, ∑ j, ((Representations.edges Q i j : ℤ) + Representations.edges Q j i) *
        (x i * x j) := by
    refine Fintype.sum_equiv f _ _ fun i => Fintype.sum_equiv f _ _ fun j => ?_
    rw [count]
    rfl
  have squares : ∑ i, (x ∘ f) i * (x ∘ f) i = ∑ i, x i * x i :=
    Fintype.sum_equiv f _ _ fun _ => rfl
  have a := double (Representations.edges P) (x ∘ f)
  have b := double (Representations.edges Q) x
  simp only [Tits.tits, Tits.euler, squares]
  linarith

omit [Fintype P] [Fintype Q] in
theorem SameGraph.symm {f : P ≃ Q} (h : SameGraph f) : SameGraph f.symm := fun i j => by
  have t := h (f.symm i) (f.symm j)
  rw [f.apply_symm_apply, f.apply_symm_apply] at t
  exact t.map Equiv.symm

theorem SameGraph.finite {f : P ≃ Q} (h : SameGraph f) (K L : Type) [Field K] [Field L]
    (fin : Finite (Classes K P)) : Finite (Classes L Q) := by
  obtain ⟨e, p⟩ := (finite_iff_tits K P).mp fin
  refine (finite_iff_tits L Q).mpr ⟨h.edges e, fun d n => ?_⟩
  rw [← h.tits e]
  exact p (d ∘ f) fun z => n (funext fun i => by simpa using congrFun z (f.symm i))

/-- Finite representation type depends neither on the field nor on the orientation. -/
theorem SameGraph.finite_iff {f : P ≃ Q} (h : SameGraph f) (K L : Type) [Field K] [Field L] :
    Finite (Classes K P) ↔ Finite (Classes L Q) := ⟨h.finite K L, h.symm.finite L K⟩

/-- The number of classes depends neither on the field nor on the orientation. It is
zero by convention when there are infinitely many. -/
theorem SameGraph.card {f : P ≃ Q} (h : SameGraph f) (K L : Type) [Field K] [Field L] :
    Nat.card (Classes K P) = Nat.card (Classes L Q) := by
  by_cases fin : Finite (Classes K P)
  · have e := ((finite_iff_tits K P).mp fin).1
    rw [card_roots fin, card_roots (h.finite K L fin)]
    exact Nat.card_congr ((Equiv.arrowCongr f (Equiv.refl ℕ)).subtypeEquiv fun d => by
      rw [← h.tits e]
      refine Eq.congr (congrArg _ (funext fun i => ?_)) rfl
      simp [Tits.cast])
  · have fin' : ¬ Finite (Classes L Q) := fun k => fin (h.symm.finite L K k)
    rw [not_finite_iff_infinite] at fin fin'
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

end Graph

/-- The special case of one quiver and two fields. -/
theorem card_field (K L Q : Type) [Field K] [Field L] [Quiver.{0} Q] [Finite Q] :
    (Finite (Classes K Q) ↔ Finite (Classes L Q)) ∧
      Nat.card (Classes K Q) = Nat.card (Classes L Q) := by
  have := Fintype.ofFinite Q
  have h : SameGraph (Equiv.refl Q) := fun _ _ => ⟨Equiv.refl _⟩
  exact ⟨h.finite_iff K L, h.card K L⟩

#print axioms finite_iff_tits
#print axioms roots_bijective
#print axioms card_roots
#print axioms SameGraph.finite_iff
#print axioms SameGraph.card
#print axioms card_field
end
end ToposProof.Representations
