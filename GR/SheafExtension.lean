import GR.LocalMap

/-!
# Extension across a local isomorphism

Every morphism into a sheaf extends uniquely along a locally
surjective map that reflects equality locally. The formula on a
lift is independent of a choice of representative.
-/
noncomputable section
namespace GR.Synthetic.Formal.LocalIso
universe u v w
variable {A B C : Stage} {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}
  {f : Morph X Y} (h : LocalIso f) (s : IsSheaf Z) (g : Morph X Z)

def Respects (f : Morph X Y) (g : Morph X Z) {A : Stage} (y : Y.obj A) (z : Z.obj A) :=
  ∀ {B : Stage} (φ : Arrow A B) (x : X.obj B), f.app x = Y.map φ y → Z.map φ z = g.app x

include h s in
theorem existsUnique (y : Y.obj A) : ∃! z, Respects f g y z := by
  let pick {B : Stage} (φ : Arrow A B) (a : (liftable f y).holds φ) : X.obj B := a.choose
  have rep {B : Stage} (φ : Arrow A B) (a : (liftable f y).holds φ) :
      f.app (pick φ a) = Y.map φ y := a.choose_spec
  let m : FamilyOn Z (liftable f y) := {
    val φ a := g.app (pick φ a)
    natural φ a ψ := by
      rw [g.natural]
      apply EqualLocally.into g s
      apply h.reflect
      rw [← f.natural,rep,rep,Y.composition] }
  obtain ⟨z,hz,u⟩ := s _ (h.onto y) m
  exact ⟨z,fun φ x hx => (hz φ ⟨x,hx⟩).trans
    (EqualLocally.into g s (h.reflect ((rep φ ⟨x,hx⟩).trans hx.symm))),
    fun w hw => u w fun φ a => hw φ _ (rep φ a)⟩

def extend (h : LocalIso f) (s : IsSheaf Z) (g : Morph X Z) : Morph Y Z where
  app y := (h.existsUnique s g y).choose
  natural {A B} φ y := by
    apply (h.existsUnique s g (Y.map φ y)).choose_spec.2
    intro C ψ x e
    rw [← Z.composition]
    exact (h.existsUnique s g y).choose_spec.1 _ x (e.trans (Y.composition φ ψ y).symm)

theorem extend_app (x : X.obj A) : (h.extend s g).app (f.app x) = g.app x := by
  have e := (h.existsUnique s g (f.app x)).choose_spec.1 (Arrow.id A) x (Y.identity _).symm
  rw [Z.identity] at e
  exact e

include h s in
theorem ext {a b : Morph Y Z} (e : a.comp f = b.comp f) : a = b := by
  apply Morph.ext
  intro A y
  apply s.separated (h.onto y)
  rintro B φ ⟨x,hx⟩
  rw [a.natural,b.natural,← hx]
  exact congrArg (fun k => k.app x) e

def universal (h : LocalIso f) (s : IsSheaf Z) : Morph Y Z ≃ Morph X Z where
  toFun a := a.comp f
  invFun := h.extend s
  left_inv _ := h.ext s (Morph.ext fun _ x => h.extend_app s _ x)
  right_inv b := Morph.ext fun _ x => h.extend_app s b x

def iso (h : LocalIso f) (hx : IsSheaf X) (hy : IsSheaf Y) : Iso X Y where
  component _ := {
    toFun := f.app
    invFun := (h.extend hx (Morph.id X)).app
    left_inv x := h.extend_app hx _ x
    right_inv y := by
      have e : f.comp (h.extend hx (Morph.id X)) = Morph.id Y :=
        h.ext hy (Morph.ext fun _ x => congrArg f.app (h.extend_app hx (Morph.id X) x))
      exact congrArg (fun k => k.app y) e }
  natural := f.natural

end GR.Synthetic.Formal.LocalIso
