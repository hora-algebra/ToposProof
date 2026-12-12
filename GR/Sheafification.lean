import GR.SheafExtension

/-!
# Sheafification by locally principal predicates

Send x to the predicate of being locally equal to x. A section of
the associated sheaf is an internal predicate that is locally of
this form. This construction also works on nonseparated presheaves.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v w
variable {A B : Stage} {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

abbrev subset (p : Predicate X) : Space.{u} where
  obj A := {x : X.obj A // p.test x}
  map φ x := ⟨X.map φ x.val,p.stable φ _ x.property⟩
  identity _ := Subtype.ext (X.identity _)
  composition φ ψ x := Subtype.ext (X.composition φ ψ x.val)

theorem subset_sheaf (s : IsSheaf X) {p : Predicate X} (h : Local p) : IsSheaf (subset p) := by
  intro A S c m
  obtain ⟨x,e,u⟩ := s _ c ⟨fun φ a => (m.val φ a).val,
    fun φ a ψ => congrArg Subtype.val (m.natural φ a ψ)⟩
  have hx : p.test x := by
    apply h
    apply c.mono
    intro B φ a
    change p.test (X.map φ x)
    rw [e φ a]
    exact (m.val φ a).property
  exact ⟨⟨x,hx⟩,fun φ a => Subtype.ext (e φ a),
    fun z hz => Subtype.ext (u z.val fun φ a => congrArg Subtype.val (hz φ a))⟩

def diag (X : Space.{u}) : Predicate (product X X) where
  test z := z.1 = z.2
  stable φ _ e := congrArg (X.map φ) e

def principal (X : Space.{u}) : Morph X (exponential X Truths) :=
  curry X X Truths (classifyLocal _ ⟨closure (diag X),closure_local _⟩)

theorem principal_reflect {x y : X.obj A} (e : (principal X).app x = (principal X).app y) :
    EqualLocally X x y := by
  let test := fun F : Family X Truths A => (F.app (Arrow.id A) y).val.holds (Arrow.id A)
  have k : test ((principal X).app x) ↔ test ((principal X).app y) :=
    Iff.of_eq (congrArg test e)
  change EqualLocally X (X.map (Arrow.id A) (X.map (Arrow.id A) x)) (X.map (Arrow.id A) y) ↔
    EqualLocally X (X.map (Arrow.id A) (X.map (Arrow.id A) y)) (X.map (Arrow.id A) y) at k
  simp only [X.identity] at k
  exact k.mpr (EqualLocally.of_eq rfl)

def locallyPrincipal (X : Space.{u}) : Predicate (exponential X Truths) :=
  closure ⟨fun y => ∃ x, (principal X).app x = y,
    fun φ _ h => by
      obtain ⟨x,rfl⟩ := h
      exact ⟨X.map φ x, ((principal X).natural _ _).symm⟩⟩

abbrev complete (X : Space.{u}) := subset (locallyPrincipal X)

def unitMap (X : Space.{u}) : Morph X (complete X) where
  app x := ⟨(principal X).app x,by
    intro T φ
    exact local_of_mem ⟨X.map φ x,((principal X).natural _ _).symm⟩⟩
  natural φ x := Subtype.ext ((principal X).natural φ x)

theorem complete_sheaf (X : Space.{u}) : IsSheaf (complete X) :=
  subset_sheaf (truths_sheaf.exp X) (closure_local _)

theorem unit_local (X : Space.{u}) : LocalIso (unitMap X) where
  onto y := Covers.mono y.property fun _ h => by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,Subtype.ext hx⟩
  reflect e := principal_reflect (congrArg Subtype.val e)

def extend (s : IsSheaf Y) : Morph X Y ≃ Morph (complete X) Y :=
  ((unit_local X).universal s).symm

theorem extend_value (s : IsSheaf Y) (f : Morph X Y) (x : X.obj A) :
    (extend s f).app ((unitMap X).app x) = f.app x :=
  (unit_local X).extend_app s _ _

def completeMap (f : Morph X Y) : Morph (complete X) (complete Y) :=
  extend (complete_sheaf _) ((unitMap _).comp f)

theorem complete_value (f : Morph X Y) (x : X.obj A) :
    (completeMap f).app ((unitMap X).app x) = (unitMap Y).app (f.app x) :=
  extend_value _ _ _

theorem complete_id (X : Space.{u}) : completeMap (Morph.id X) = Morph.id _ :=
  (unit_local X).ext (complete_sheaf _) (Morph.ext fun _ x => complete_value _ x)

theorem complete_comp (f : Morph X Y) (g : Morph Y Z) :
    completeMap (g.comp f) = (completeMap g).comp (completeMap f) :=
  (unit_local X).ext (complete_sheaf _) (Morph.ext fun _ x =>
    (complete_value _ x).trans ((complete_value g (f.app x)).symm.trans
      (congrArg (completeMap g).app (complete_value f x).symm)))

end GR.Synthetic.Formal
