import representation.Decomposition
import representation.Parallel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! One-dimensional endomorphisms and the three standard diagrams.
Throughout, Indecomposable means no biproduct of two nonzero objects. -/
namespace ToposProof.Representations.Parallel
open CategoryTheory CategoryTheory.Limits Vertex
open OppRep (zero_iff indecomposable_iff)
noncomputable section
variable {K I Q : Type} [Field K] [Quiver.{0} Q]

theorem of_iso {A B : OppRep K Q} (d : A ≅ B) (h : Indecomposable A) :
    Indecomposable B :=
  ⟨fun e => h.1 (e.of_iso d), fun Y Z t => h.2 Y Z (d ≪≫ t)⟩

theorem retract_iso {A B : OppRep K Q} (h : Indecomposable A) (nz : ¬ IsZero B)
    (i : B ⟶ A) (r : A ⟶ B) (e : i ≫ r = 𝟙 B) : Nonempty (A ≅ B) := by
  have idem : (r ≫ i) ≫ (r ≫ i) = r ≫ i := by
    rw [Category.assoc, ← Category.assoc i, e, Category.id_comp]
  rcases (indecomposable_iff.mp h).2 _ idem with k|k
  · exfalso
    apply nz
    apply (IsZero.iff_id_eq_zero B).mpr
    have eq := congrArg (fun t => i ≫ t ≫ r) k
    rw [← Category.assoc, ← Category.assoc, e] at eq
    simpa [e] using eq
  · exact ⟨⟨r, i, k, e⟩⟩

theorem scalar (u : K →ₗ[K] K) (x : K) : u x = x * u 1 := by
  simpa only [smul_eq_mul, mul_one] using map_smul u x (1 : K)

theorem idem_scalar (u : K →ₗ[K] K) (h : ∀ x, u (u x) = u x) :
    (∀ x, u x = 0) ∨ (∀ x, u x = x) := by
  by_cases z : u 1 = 0
  · exact Or.inl fun x => (scalar u x).trans (by rw [z, mul_zero])
  · have one := (mul_eq_left₀ z).mp ((scalar u (u 1)).symm.trans (h 1))
    exact Or.inr fun x => (scalar u x).trans (by rw [one, mul_one])

def VertexFinite (A : OppRep K Q) := ∀ i, Module.Finite K (A.V i)

-- At least one identity arrow forces the two endomorphisms to agree.
theorem has_identity (F : I → K →ₗ[K] K) (i : I) (h : F i = LinearMap.id) :
    Indecomposable (diagram F) := by
  apply indecomposable_iff.mpr
  refine ⟨fun e => one_ne_zero (α := K) ((zero_iff _).mp e source (1 : K)), ?_⟩
  intro f e
  let s : K →ₗ[K] K := f.app source
  let t : K →ₗ[K] K := f.app target
  have same (x : K) : t x = s x := by
    have m : t (F i x) = F i (s x) := f.commute (edge i) x
    rw [h] at m
    exact m
  rcases idem_scalar s (OppRep.Hom.at_eq e source) with z|o
  · left
    apply OppRep.Hom.ext
    rintro (_|_) x
    · exact z x
    · exact (same x).trans (z x)
  · right
    apply OppRep.Hom.ext
    rintro (_|_) x
    · exact o x
    · exact (same x).trans (o x)

inductive Shape where
  | left | right | both
  deriving DecidableEq

abbrev one {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (f : X →ₗ[K] Y) := diagram (fun _ : Unit => f)

abbrev L (K : Type) [Field K] := one (0 : K →ₗ[K] (PUnit : Type))
abbrev R (K : Type) [Field K] := one (0 : (PUnit : Type) →ₗ[K] K)
abbrev IdLine (K : Type) [Field K] := one (LinearMap.id : K →ₗ[K] K)

def standard (K : Type) [Field K] : Shape → OppRep K (Vertex Unit)
  | .left => L K
  | .right => R K
  | .both => IdLine K

theorem left_indec (K : Type) [Field K] : Indecomposable (L K) := by
  apply indecomposable_iff.mpr
  refine ⟨fun e => one_ne_zero (α := K) ((zero_iff _).mp e source (1 : K)), ?_⟩
  intro f e
  rcases idem_scalar (K := K) (f.app source) (OppRep.Hom.at_eq e source) with z|o
  · left
    apply OppRep.Hom.ext
    rintro (_|_) x
    · exact z x
    · rfl
  · right
    apply OppRep.Hom.ext
    rintro (_|_) x
    · exact o x
    · rfl

theorem right_indec (K : Type) [Field K] : Indecomposable (R K) := by
  apply indecomposable_iff.mpr
  refine ⟨fun e => one_ne_zero (α := K) ((zero_iff _).mp e target (1 : K)), ?_⟩
  intro f e
  rcases idem_scalar (K := K) (f.app target) (OppRep.Hom.at_eq e target) with z|o
  · left
    apply OppRep.Hom.ext
    rintro (_|_) x
    · rfl
    · exact z x
  · right
    apply OppRep.Hom.ext
    rintro (_|_) x
    · rfl
    · exact o x

theorem standard_indec (K : Type) [Field K] (s : Shape) :
    Indecomposable (standard K s) := by
  cases s
  · exact left_indec _
  · exact right_indec _
  · exact has_identity (lineArrow K) () rfl

theorem standard_finite (K : Type) [Field K] (s : Shape) :
    VertexFinite (standard K s) := by
  intro i
  cases s <;> cases i <;> first | exact (inferInstance : Module.Finite K K)
                                | exact (inferInstance : Module.Finite K (PUnit : Type))

-- Vertexwise support is invariant under categorical isomorphism.
theorem vertex_nonzero {A B : OppRep K Q} (d : A ≅ B) (i : Q) {x : A.V i}
    (hx : x ≠ 0) : d.hom.app i x ≠ 0 := by
  intro h
  have inv : d.inv.app i (d.hom.app i x) = x := OppRep.Hom.at_eq d.hom_inv_id i x
  exact hx (inv.symm.trans ((congrArg (d.inv.app i) h).trans (map_zero _)))

theorem standard_unique {s t : Shape} (d : standard K s ≅ standard K t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact False.elim (vertex_nonzero d source (one_ne_zero (α := K)) rfl)
  · exact False.elim (vertex_nonzero d.symm target (one_ne_zero (α := K)) rfl)
  · exact False.elim (vertex_nonzero d target (one_ne_zero (α := K)) rfl)
  · rfl
  · exact False.elim (vertex_nonzero d.symm source (one_ne_zero (α := K)) rfl)
  · exact False.elim (vertex_nonzero d target (one_ne_zero (α := K)) rfl)
  · exact False.elim (vertex_nonzero d source (one_ne_zero (α := K)) rfl)
  · rfl

#print axioms standard_indec
#print axioms standard_finite
#print axioms standard_unique
end
end ToposProof.Representations.Parallel
