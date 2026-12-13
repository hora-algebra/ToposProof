import representation.ShearExact
import representation.ShearInternal
import representation.GroupEquivalence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Exactness and nonsplitting in mathlib's abelian category of representations.
Compare the two arrows with morphisms of internal models. -/
namespace ToposProof.Representations.Shear
open CategoryTheory
noncomputable section

abbrev Line := Rep.of trivial
abbrev Middle := Rep.of representation
abbrev incl : Line ⟶ Middle := Rep.ofHom inclusion
abbrev proj : Middle ⟶ Line := Rep.ofHom quotient

def extension : ShortComplex (Rep.{0} ℂ G) :=
  ShortComplex.mk incl proj (by rfl)

abbrev forgetAction := forget₂ (Rep.{0} ℂ G) (ModuleCat.{0} ℂ)

def moduleSplitting : (extension.map forgetAction).Splitting where
  r := ModuleCat.ofHom dropSecond
  s := ModuleCat.ofHom liftZero
  f_r := by rfl
  s_g := by rfl
  id := by
    ext v
    change (v.1, (0 : ℂ)) + ((0, v.2) : Plane) = v
    exact Prod.ext (add_zero _) (zero_add _)

theorem short_exact : extension.ShortExact where
  exact := (extension.exact_map_iff_of_faithful forgetAction).mp moduleSplitting.shortExact.exact
  mono_f := (Rep.mono_iff_injective incl).mpr exact_sequence.1
  epi_g := (Rep.epi_iff_surjective proj).mpr exact_sequence.2.2

theorem no_splitting : ¬ Nonempty extension.Splitting := by
  rintro ⟨s⟩
  apply no_section s.s.hom
  intro x
  exact congrArg (fun f : Line ⟶ Line => f.hom x) s.s_g

abbrev E₀ := groupEquivalence ℂ G
abbrev internalIncl := E₀.inverse.map incl
abbrev internalProj := E₀.inverse.map proj

-- These are exactly the first-axis inclusion and second coordinate
-- on the interpreted complex vector spaces.
theorem same_maps (x : ℂ) (v : Plane) :
    E₀.inverse.obj Middle = A.internal ∧
    internalIncl.map.app (i := ()) x = ((x,0) : Plane) ∧
    internalProj.map.app (i := ()) v = v.2 := ⟨rfl, rfl, rfl⟩

theorem no_internal_section
    (s : E₀.inverse.obj Line ⟶ E₀.inverse.obj Middle)
    (h : s ≫ internalProj = 𝟙 _) : False := by
  obtain ⟨t, rfl⟩ := E₀.inverse.map_surjective s
  have e : t ≫ proj = 𝟙 Line := E₀.inverse.map_injective (by rw [E₀.inverse.map_comp, h, E₀.inverse.map_id])
  exact no_section t.hom fun x => congrArg (fun f : Line ⟶ Line => f.hom x) e

theorem no_internal_retraction
    (r : E₀.inverse.obj Middle ⟶ E₀.inverse.obj Line)
    (h : internalIncl ≫ r = 𝟙 _) : False := by
  obtain ⟨t, rfl⟩ := E₀.inverse.map_surjective r
  have e : incl ≫ t = 𝟙 Line := E₀.inverse.map_injective (by rw [E₀.inverse.map_comp, h, E₀.inverse.map_id])
  exact no_retraction t.hom fun x => congrArg (fun f : Line ⟶ Line => f.hom x) e

#print axioms short_exact
#print axioms no_splitting
#print axioms no_internal_section
#print axioms no_internal_retraction
end
end ToposProof.Representations.Shear
