import GR.SheafKL

/-!
# Cartesian closed structure on sheaves

These are exactly the products and function objects used in the
internal path calculation. In the exponential only the codomain
needs to be a sheaf.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v
variable {A B C : Stage} {X : Space.{u}} {Y : Space.{v}}

theorem IsSheaf.prod (h : IsSheaf X) (k : IsSheaf Y) : IsSheaf (product X Y) := by
  intro A S c m
  obtain ⟨x,hx,u⟩ := h S c ⟨fun φ a => (m.val φ a).1,
    fun φ a ψ => congrArg Prod.fst (m.natural φ a ψ)⟩
  obtain ⟨y,hy,v⟩ := k S c ⟨fun φ a => (m.val φ a).2,
    fun φ a ψ => congrArg Prod.snd (m.natural φ a ψ)⟩
  exact ⟨(x,y), fun φ a => Prod.ext (hx φ a) (hy φ a),fun p hp =>
    Prod.ext (u p.1 fun φ a => congrArg Prod.fst (hp φ a))
      (v p.2 fun φ a => congrArg Prod.snd (hp φ a))⟩

variable {S : Truth A} (m : FamilyOn (exponential X Y) S)

def FamilyOn.applied (φ : Arrow A B) (x : X.obj B) : FamilyOn Y (Truth.reindex φ S) where
  val {C} ψ a := (m.val (ψ.comp φ) a).app (Arrow.id C) (X.map ψ x)
  natural {C E} ψ a η := by
    rw [Family.natural, ← X.composition]
    have e := m.natural (ψ.comp φ) a η
    exact congrArg (fun F : Family X Y E => F.app (Arrow.id E) (X.map (η.comp ψ) x)) e

theorem IsSheaf.exp (h : IsSheaf Y) (X : Space.{u}) : IsSheaf (exponential X Y) := by
  intro A S c m
  let f {B : Stage} (φ : Arrow A B) (x : X.obj B) :=
    (h _ (c.pull φ) (m.applied φ x)).choose
  have e {B C : Stage} (φ : Arrow A B) (x : X.obj B) (ψ : Arrow B C) (a : S.holds (ψ.comp φ)) :
      Y.map ψ (f φ x) = (m.val (ψ.comp φ) a).app (Arrow.id C) (X.map ψ x) :=
    (h _ (c.pull φ) (m.applied φ x)).choose_spec.1 ψ a
  have n {B C : Stage} (φ : Arrow A B) (ψ : Arrow B C) (x : X.obj B) :
      Y.map ψ (f φ x) = f (ψ.comp φ) (X.map ψ x) := by
    apply h.separated (c.pull (ψ.comp φ))
    intro E η a
    rw [← Y.composition,e φ x (η.comp ψ) a,e _ _ _ a,X.composition]
    rfl
  refine ⟨⟨f,n⟩,?_,?_⟩
  · intro B φ a
    apply Family.ext
    intro C ψ x
    have eq := e (ψ.comp φ) x (Arrow.id C) (S.stable φ ψ a)
    rw [Y.identity,X.identity] at eq
    exact eq.trans (congrArg (fun F : Family X Y C => F.app (Arrow.id C) x)
      (m.natural φ a ψ)).symm
  · intro F hF
    apply Family.ext
    intro B φ x
    apply h.separated (c.pull φ)
    intro C ψ a
    change Y.map ψ (F.app φ x) = Y.map ψ (f φ x)
    rw [Family.natural,e φ x ψ a]
    exact congrArg (fun G : Family X Y C => G.app (Arrow.id C) (X.map ψ x)) (hF (ψ.comp φ) a)

theorem functions_sheaf : IsSheaf (exponential Delta R) := line_sheaf.exp Delta

theorem pair_sheaf : IsSheaf (product R R) := line_sheaf.prod line_sheaf

end GR.Synthetic.Formal
