import representation.Biprod
import Mathlib.Algebra.Module.Submodule.EqLocus

/-! Turn the inverse laws of the internal splitting packet into a
biproduct isomorphism of quiver diagrams. -/
namespace ToposProof.Representations.OppRep
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q] {A B : OppRep K Q}

abbrev part (f g : A ⟶ A) : OppRep K Q where
  V i := (f.app i).eqLocus (g.app i)
  arrow {i j} a := ((A.arrow a).comp ((f.app j).eqLocus (g.app j)).subtype).codRestrict
    ((f.app i).eqLocus (g.app i)) (by
      intro x
      change f.app i (A.arrow a x.val) = g.app i (A.arrow a x.val)
      rw [f.commute, g.commute, LinearMap.mem_eqLocus.mp x.property])

def incl (f g : A ⟶ A) : part f g ⟶ A :=
  ⟨fun i => ((f.app i).eqLocus (g.app i)).subtype, fun _ _ => rfl⟩

abbrev parts (f : A ⟶ A) := direct (part f 0) (part f (𝟙 A))
abbrev sum (f : A ⟶ A) : parts f ⟶ A := copair (incl f 0) (incl f (𝟙 A))

-- The inverse is forced to be linear and natural by injectivity of the sum.
def inverseIso (t : B ⟶ A) (s : ∀ i, A.V i → B.V i)
    (h : ∀ i x, t.app i (s i x) = x) (k : ∀ i y, s i (t.app i y) = y) : A ≅ B := by
  have inj (i) : Function.Injective (t.app i) := Function.LeftInverse.injective (k i)
  let l (i) : A.V i →ₗ[K] B.V i := {
    toFun := s i
    map_add' := fun x y => inj i (by rw [h, map_add, h, h])
    map_smul' := fun a x => inj i (by simp only [RingHom.id_apply, h, map_smul]) }
  let u : A ⟶ B := {
    app := l
    commute := by
      intro i j a x
      apply inj i
      change t.app i (s i _) = t.app i (B.arrow a (s j x))
      rw [h, t.commute, h] }
  exact ⟨u, t, Hom.ext h, Hom.ext k⟩

theorem splitByPacket (f : A ⟶ A) (e : f ≫ f = f) :
    Nonempty (A ≅ part f 0 ⊞ part f (𝟙 A)) := by
  obtain ⟨s, _, _, h, k⟩ := path_split f (Hom.at_eq e)
  let u : A ≅ parts f := inverseIso (sum f) (fun i x => s.app (i := i) x)
    (fun i x => congrArg (fun v => v.app (i := i) x) h)
    (fun i y => congrArg (fun v => v.app (i := i) y) k)
  exact ⟨u ≪≫ directIso _ _⟩

theorem idem_of_indecomposable (ha : Indecomposable A) (f : A ⟶ A) (e : f ≫ f = f) :
    f = 0 ∨ f = 𝟙 A := by
  obtain ⟨d⟩ := splitByPacket f e
  rcases ha.2 _ _ d with h|h
  · right
    apply Hom.ext
    intro i x
    have hx := (zero_iff _).mp h i
      ⟨x - f.app i x, LinearMap.mem_eqLocus.mpr (by
        change f.app i (x - f.app i x) = 0
        have idem : f.app i (f.app i x) = f.app i x := Hom.at_eq e i x
        rw [map_sub, idem, sub_self])⟩
    exact (sub_eq_zero.mp (congrArg Subtype.val hx)).symm
  · left
    apply Hom.ext
    intro i x
    have hx := (zero_iff _).mp h i
      ⟨f.app i x, LinearMap.mem_eqLocus.mpr (Hom.at_eq e i x)⟩
    exact congrArg Subtype.val hx

theorem indecomposable_iff :
    Indecomposable A ↔ ¬ IsZero A ∧ ∀ f : A ⟶ A, f ≫ f = f → f = 0 ∨ f = 𝟙 A := by
  refine ⟨fun h => ⟨h.1, idem_of_indecomposable h⟩, ?_⟩
  rintro ⟨hn, h⟩
  refine ⟨hn, ?_⟩
  intro Y Z d
  let e : A ⟶ A := d.hom ≫ biprod.fst ≫ biprod.inl ≫ d.inv
  have idem : e ≫ e = e := by simp [e]
  rcases h e idem with h0|h1
  · left
    apply (IsZero.iff_id_eq_zero Y).mpr
    have eq := congrArg (fun t => biprod.inl ≫ d.inv ≫ t ≫ d.hom ≫ biprod.fst) h0
    simpa [e] using eq
  · right
    apply (IsZero.iff_id_eq_zero Z).mpr
    have eq := congrArg (fun t => biprod.inr ≫ d.inv ≫ t ≫ d.hom ≫ biprod.snd) h1
    simpa [e] using eq.symm

#print axioms splitByPacket
#print axioms indecomposable_iff
#print axioms idem_of_indecomposable
end
end ToposProof.Representations.OppRep
