import representation.MinimalEnd
import representation.Classes

/-! Suppose every indecomposable diagram is rigid. An indecomposable V is then a
brick, and its endomorphisms form a division algebra acting on every V i, so its
dimension m divides the dimension vector and m² divides the value m of the Tits
form. Hence the value is one. Given two indecomposables with one dimension vector
d, an indecomposable summand J of the image of a nonzero map between them is a
quotient of the first and a subobject of the second. If e is its dimension vector
then the Tits form is at most zero on d - e, so d = e and both diagrams are
isomorphic to J. A positive form takes the value one only finitely often. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits
open Parallel (VertexFinite Classes)
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q] {A V W J : OppRep K Q}

/-- The endomorphisms of a diagram as an algebra of families of matrices. -/
def endos (V : OppRep K Q) : Subalgebra K (∀ i, Module.End K (V.V i)) where
  carrier := {f | ∀ {i j : Q} (a : i ⟶ j) (x : V.V j), f i (V.arrow a x) = V.arrow a (f j x)}
  mul_mem' {f _} hf hg _ _ a x := (congrArg (f _) (hg a x)).trans (hf a _)
  add_mem' hf hg _ _ a x := (congrArg₂ (· + ·) (hf a x) (hg a x)).trans
    (map_add (V.arrow a) _ _).symm
  algebraMap_mem' c _ _ a x := (map_smul (V.arrow a) c x).symm

def endosHoms (V : OppRep K Q) : endos V ≃ₗ[K] Homs V V where
  toFun f := ⟨f.val, (coboundary_eq_zero f.val).mpr f.property⟩
  invFun f := ⟨f.val, (coboundary_eq_zero f.val).mp f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem endos_unit (b : Brick V) (f : endos V) : IsUnit f ∨ f = 0 := by
  let g : V ⟶ V := ⟨f.val, f.property⟩
  rcases b.2 g with z | _
  · right
    exact Subtype.ext (funext fun i => LinearMap.ext (OppRep.Hom.at_eq z i))
  · left
    refine ⟨⟨f, ⟨(inv g).app, (inv g).commute⟩, ?_, ?_⟩, rfl⟩
    · exact Subtype.ext (funext fun i => LinearMap.ext
        (OppRep.Hom.at_eq (IsIso.inv_hom_id g) i))
    · exact Subtype.ext (funext fun i => LinearMap.ext
        (OppRep.Hom.at_eq (IsIso.hom_inv_id g) i))

/-- The dimension of the division algebra of a brick divides its dimension vector. -/
theorem brick_dvd [Finite Q] (hV : VertexFinite V) (b : Brick V) (i : Q) :
    homDim V V ∣ dimVec V i := by
  have := homs_finite hV hV
  have : Module.Finite K (endos V) := Module.Finite.equiv (endosHoms V).symm
  have : Nontrivial (endos V) := (endosHoms V).toEquiv.nontrivial_congr.mpr
    (Module.nontrivial_of_finrank_pos (homDim_pos hV b.1))
  let _ : DivisionRing (endos V) := DivisionRing.ofIsUnitOrEqZero (endos_unit b)
  let _ : Module (endos V) (V.V i) :=
    Module.compHom _ ((Pi.evalRingHom _ i).comp (endos V).val.toRingHom)
  have : IsScalarTower K (endos V) (V.V i) := ⟨fun _ _ _ => rfl⟩
  refine ⟨Module.finrank (endos V) (V.V i), ?_⟩
  rw [homDim, ← (endosHoms V).finrank_eq]
  exact (Module.finrank_mul_finrank K (endos V) (V.V i)).symm

section Euler
variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- A rigid brick is a root: its Tits form is one and its endomorphisms are scalars. -/
theorem brick_root (hV : VertexFinite V) (b : Brick V) (r : Rigid V) :
    homDim V V = 1 ∧ Tits.tits (edges Q) (Tits.cast (dimVec V)) = 1 := by
  choose e he using brick_dvd hV b
  have q : Tits.tits (edges Q) (Tits.cast (dimVec V)) = homDim V V := euler_noExt hV hV r
  have s : Tits.cast (dimVec V) = (homDim V V : ℤ) • Tits.cast e := funext fun i => by
    change ((dimVec V i : ℕ) : ℤ) = (homDim V V : ℤ) * (e i : ℕ)
    exact_mod_cast he i
  have p : (0 : ℤ) < homDim V V := Int.natCast_pos.mpr (homDim_pos hV b.1)
  have t := q
  rw [s, Tits.tits_smul] at t
  have u : (homDim V V : ℤ) * Tits.tits (edges Q) (Tits.cast e) = 1 :=
    mul_left_cancel₀ p.ne' (by linear_combination t)
  have one : (homDim V V : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right p.le u
  exact ⟨by exact_mod_cast one, q.trans one⟩

end Euler

theorem homDim_pos_iff [Finite Q] (hV : VertexFinite V) (hW : VertexFinite W) :
    0 < homDim V W ↔ ∃ f : V ⟶ W, f ≠ 0 := by
  have := homs_finite hV hW
  rw [homDim, Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨f, n⟩
    exact ⟨kernelHom V W f, fun z => n (homs_ext (OppRep.Hom.at_eq z))⟩
  · rintro ⟨f, n⟩
    exact ⟨(kernelHom V W).symm f, fun z => n (OppRep.Hom.ext (homs_eq z))⟩

section Finite
variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- Rigid diagrams with one dimension vector, on which the form is one, are isomorphic. -/
theorem root_unique (p : ∀ d : Q → ℕ, d ≠ 0 → 0 < Tits.tits (edges Q) (Tits.cast d))
    (one : ∀ J : OppRep K Q, VertexFinite J → Indecomposable J →
      Tits.tits (edges Q) (Tits.cast (dimVec J)) = 1)
    (hV : VertexFinite V) (hW : VertexFinite W) (iV : Indecomposable V)
    (rV : Rigid V) (rW : Rigid W) (e : dimVec V = dimVec W) : Nonempty (V ≅ W) := by
  have tV := one V hV iV
  have nz : 0 < homDim V W := by
    have h := euler_dim hV hW
    rw [← e] at h
    change Tits.tits _ _ = _ at h
    omega
  obtain ⟨f, hf⟩ := (homDim_pos_iff hV hW).mp nz
  obtain ⟨J, s, r, sr, nz, hJ, iJ⟩ := summand (image_finite hW f) (imageOut f) fun z => hf (by
    exact OppRep.Hom.ext fun i x => congrArg Subtype.val (OppRep.Hom.at_eq z i x))
  let g : V ⟶ J := imageOut f ≫ r
  let h : J ⟶ W := s ≫ imageIn f
  have sg (i) : Function.Surjective (g.app i) :=
    (Function.RightInverse.surjective (g := s.app i) (OppRep.Hom.at_eq sr i)).comp
      (f.app i).surjective_rangeRestrict
  have ih (i) : Function.Injective (h.app i) :=
    Subtype.val_injective.comp
      (Function.LeftInverse.injective (g := r.app i) (OppRep.Hom.at_eq sr i))
  have nh : h ≠ 0 := fun z => iJ.1 ((OppRep.zero_iff J).mpr fun i y =>
    ih i ((OppRep.Hom.at_eq z i y).trans (map_zero (h.app i)).symm))
  have eg := euler_noExt hV hJ (rV.of_epi g sg)
  have eh := euler_noExt hJ hW (rW.of_mono h ih)
  have pg := (homDim_pos_iff hV hJ).mpr ⟨g, nz⟩
  have ph := (homDim_pos_iff hJ hW).mpr ⟨h, nh⟩
  rw [← e] at eh
  have d := Tits.tits_sub (edges Q) (Tits.cast (dimVec V)) (Tits.cast (dimVec J))
  rw [tV, one J hJ iJ] at d
  have same : dimVec V = dimVec J := by
    by_contra n
    have := Tits.tits_pos p (x := Tits.cast (dimVec V) - Tits.cast (dimVec J)) fun z =>
      n (funext fun i => Int.ofNat_inj.mp (sub_eq_zero.mp (congrFun z i)))
    omega
  have size_eq {A B : OppRep K Q} (k : dimVec A = dimVec B) : size A = size B :=
    congrArg (fun d : Q → ℕ => ∑ i, d i) k
  have := epi_iso hV g sg (size_eq same).le
  have := mono_iso hW h ih (size_eq (e.symm.trans same)).le
  exact ⟨asIso g ≪≫ asIso h⟩

end Finite

theorem edges_finite [Finite Q]
    (h : ∀ V : OppRep K Q, VertexFinite V → Indecomposable V → Rigid V) (i j : Q) :
    Finite (i ⟶ j) := by
  have := arrows_finite h
  exact Finite.of_injective (fun a => (⟨i, j, a⟩ : Arrows Q)) fun a b e => by simpa using e

/-- If every vertexwise finite-dimensional indecomposable diagram is rigid, there are
finitely many of them up to isomorphism. The quiver has finitely many vertices. -/
theorem rigid_implies_finite [Finite Q]
    (h : ∀ V : OppRep K Q, VertexFinite V → Indecomposable V → Rigid V) :
    Finite (Classes K Q) := by
  have := Fintype.ofFinite Q
  have := edges_finite h
  have p := tits_positive h
  have one (J : OppRep K Q) (hJ : VertexFinite J) (iJ : Indecomposable J) :=
    (brick_root hJ (brick_of_rigid h J hJ iJ) (h J hJ iJ)).2
  have ind (c : Classes K Q) := (read_indec _).mp c.out.property.2
  have := (Tits.tits_finite p 1).to_subtype
  refine Finite.of_injective (β := {x : Q → ℤ | Tits.tits (edges Q) x ≤ 1})
    (fun c => ⟨Tits.cast (dimVec (readDiagram c.out.val)),
      (one _ c.out.property.1 (ind c)).le⟩) fun c d e => ?_
  have same : dimVec (readDiagram c.out.val) = dimVec (readDiagram d.out.val) :=
    funext fun i => Int.ofNat_inj.mp (congrFun (congrArg Subtype.val e) i)
  obtain ⟨t⟩ := root_unique p one c.out.property.1 d.out.property.1 (ind c)
    (h _ c.out.property.1 (ind c)) (h _ d.out.property.1 (ind d)) same
  rw [← Quotient.out_eq c, ← Quotient.out_eq d]
  exact Quotient.sound ⟨(quiverEquivalence K Q).functor.preimageIso t⟩

/-- Finite representation type is the splitting of all self-extensions of
indecomposables, for every field and every quiver with finitely many vertices. -/
theorem finite_iff_rigid (K Q : Type) [Field K] [Quiver.{0} Q] [Finite Q] :
    Finite (Classes K Q) ↔
      ∀ V : OppRep K Q, VertexFinite V → Indecomposable V → Rigid V :=
  ⟨finite_implies_rigid, rigid_implies_finite⟩

/-- The same criterion with short exact sequences. -/
theorem finite_iff_splits (K Q : Type) [Field K] [Quiver.{0} Q] [Finite Q] :
    Finite (Classes K Q) ↔ ∀ V : OppRep K Q, VertexFinite V → Indecomposable V →
      ∀ (E : OppRep K Q) (ι : V ⟶ E) (p : E ⟶ V), ShortExact ι p →
        ∃ s : V ⟶ E, s ≫ p = 𝟙 V :=
  (finite_iff_rigid K Q).trans
    (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => noExt_iff_splits)

/-- In finite representation type the Tits form is positive, every indecomposable is a
root with scalar endomorphisms, and its dimension vector determines it. -/
theorem finite_roots [Fintype Q] (fin : Finite (Classes K Q)) :
    (∀ d : Q → ℕ, d ≠ 0 → 0 < Tits.tits (edges Q) (Tits.cast d)) ∧
    (∀ V : OppRep K Q, VertexFinite V → Indecomposable V →
      homDim V V = 1 ∧ Tits.tits (edges Q) (Tits.cast (dimVec V)) = 1) ∧
    ∀ V W : OppRep K Q, VertexFinite V → VertexFinite W → Indecomposable V →
      Indecomposable W → dimVec V = dimVec W → Nonempty (V ≅ W) := by
  have h := finite_implies_rigid fin
  have := edges_finite h
  have p := tits_positive h
  have root (V : OppRep K Q) (hV : VertexFinite V) (iV : Indecomposable V) :=
    brick_root hV (brick_of_rigid h V hV iV) (h V hV iV)
  exact ⟨p, root, fun V W hV hW iV iW => root_unique p (fun J hJ iJ => (root J hJ iJ).2)
    hV hW iV (h V hV iV) (h W hW iW)⟩

#print axioms finite_roots
#print axioms brick_root
#print axioms root_unique
#print axioms rigid_implies_finite
#print axioms finite_iff_rigid
#print axioms finite_iff_splits
end
end ToposProof.Representations
