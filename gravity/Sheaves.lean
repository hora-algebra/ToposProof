import GR.SheafTruth
import GR.SheafExponent
import metatheory.Description

/-!
# The category of sheaves on the formal-open site

Use all sheaves valued in Type 1. The existing smooth site has stages
in Type 1, so this universe is closed under the actual exponentials
used for infinitesimal paths. Morphisms are natural transformations.
-/
namespace ToposProof.Gravity
open GR.Synthetic GR.Synthetic.Formal
noncomputable section

structure Sheaf where
  space : Space.{1}
  sheaf : IsSheaf space

variable {S X Y Z : Sheaf} {A B : Stage}

abbrev Hom (X Y : Sheaf) := Morph X.space Y.space

def terminal : Sheaf where
  space := {
    obj _ := PUnit
    map _ x := x
    identity _ := rfl
    composition _ _ _ := rfl }
  sheaf := by
    intro A T c m
    exact ⟨PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩

abbrev pairSheaf (X Y : Sheaf) : Sheaf :=
  ⟨product X.space Y.space, IsSheaf.prod X.sheaf Y.sheaf⟩

abbrev functions (X Y : Sheaf) : Sheaf :=
  ⟨exponential X.space Y.space, IsSheaf.exp Y.sheaf _⟩

def eqSpace (f g : Hom X Y) : Space.{1} where
  obj A := {x : X.space.obj A // f.app x = g.app x}
  map u x := ⟨X.space.map u x.val, by rw [← f.natural, ← g.natural, x.property]⟩
  identity _ := Subtype.ext (X.space.identity _)
  composition u v _ := Subtype.ext (X.space.composition u v _)

theorem eq_sheaf (f g : Hom X Y) : IsSheaf (eqSpace f g) := by
  intro A T c m
  obtain ⟨x, hx, unique⟩ := X.sheaf T c
    ⟨fun u a => (m.val u a).val, fun u a v => congrArg Subtype.val (m.natural u a v)⟩
  have eq : f.app x = g.app x := by
    apply IsSheaf.separated Y.sheaf c
    intro B u a
    rw [f.natural, g.natural, hx u a]
    exact (m.val u a).property
  exact ⟨⟨x, eq⟩, fun u a => Subtype.ext (hx u a),
    fun y h => Subtype.ext (unique y.val (fun u a => congrArg Subtype.val (h u a)))⟩

abbrev equalizer (f g : Hom X Y) : Sheaf := ⟨eqSpace f g, eq_sheaf f g⟩

def incl (f g : Hom X Y) : Hom (equalizer f g) X :=
  ⟨fun x => x.val, fun _ _ => rfl⟩

def top (A : Stage) : Truths.obj A :=
  ⟨⟨fun _ => True, fun _ _ h => h⟩, fun _ _ => True.intro⟩

abbrev E : Base.{2,1} where
  Obj := Sheaf
  Hom := Hom
  ident X := Morph.id X.space
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  one := terminal
  bang _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  terminal _ := Morph.ext fun _ _ => rfl
  prod := pairSheaf
  fst _ _ := ⟨fun p => p.1, fun _ _ => rfl⟩
  snd _ _ := ⟨fun p => p.2, fun _ _ => rfl⟩
  pair x y := ⟨fun p => (x.app p,y.app p), fun u p => Prod.ext (x.natural u p) (y.natural u p)⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_eta _ := rfl
  exp := functions
  ev X Y := application X.space Y.space
  curry f := GR.Synthetic.curry _ _ _ f
  beta f := (GR.Synthetic.curry _ _ _).symm_apply_apply f
  eta g := (GR.Synthetic.curry _ _ _).apply_symm_apply g
  equalizer := equalizer
  incl := incl
  condition _ _ := Morph.ext fun _ x => x.property
  incl_mono := by
    intro X Y f g U s t h
    exact Morph.ext fun A x => Subtype.ext (congrArg (fun v : Hom U X => v.app (A := A) x) h)
  factor := by
    intro X Y f g U s h
    exact ⟨⟨fun x => ⟨s.app x, congrArg (fun v : Hom U Y => v.app x) h⟩,
      fun u x => Subtype.ext (s.natural u x)⟩, rfl⟩
  Ω := ⟨Truths, truths_sheaf⟩
  truth := ⟨fun _ => top _, fun _ _ => rfl⟩

#print axioms eq_sheaf
#print axioms E
end
end ToposProof.Gravity
