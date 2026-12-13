import representation.Categories
import Mathlib.RepresentationTheory.Rep.Basic

/-! The left-action convention on the opposite delooping gives the
usual category of representations, with mathlib's intertwining maps. -/
namespace ToposProof.Representations
open CategoryTheory
noncomputable section
variable {K G : Type} [Field K] [Group G]

def actionOf (X : Linear K (groupSite G)) : Representation K G (X.space.obj ()) where
  toFun g := X.res (i := ()) (j := ()) g
  map_one' := X.restrict_id ()
  map_mul' g h := X.restrict_comp (i := ()) (j := ()) (k := ()) g h

def intertwiner {X Y : Linear K (groupSite G)} (f : Linear.Hom X Y) :
    (actionOf X).IntertwiningMap (actionOf Y) where
  toLinearMap := f.app ()
  isIntertwining' g := LinearMap.ext (f.natural (i := ()) (j := ()) g)

def asNatural {X Y : Rep.{0} K G} (f : X ⟶ Y) :
    Linear.Hom (groupObject X.ρ) (groupObject Y.ρ) where
  app _ := f.hom.toLinearMap
  natural := Rep.hom_comm_apply f

variable (K G)

def toRep : Linear K (groupSite G) ⥤ Rep.{0} K G where
  obj X := Rep.of (actionOf X)
  map f := Rep.ofHom (intertwiner f)
  map_id _ := rfl
  map_comp _ _ := rfl

def fromRep : Rep.{0} K G ⥤ Linear K (groupSite G) where
  obj X := groupObject X.ρ
  map f := asNatural f
  map_id _ := Linear.Hom.ext fun _ _ => rfl
  map_comp _ _ := Linear.Hom.ext fun _ _ => rfl

def groupUnit (X : Linear K (groupSite G)) : X ≅ groupObject (actionOf X) where
  hom := ⟨fun | () => LinearMap.id, by rintro ⟨⟩ ⟨⟩ g x; rfl⟩
  inv := ⟨fun | () => LinearMap.id, by rintro ⟨⟩ ⟨⟩ g x; rfl⟩
  hom_inv_id := Linear.Hom.ext (by rintro ⟨⟩ x; rfl)
  inv_hom_id := Linear.Hom.ext (by rintro ⟨⟩ x; rfl)

def linearGroupEquivalence : Linear K (groupSite G) ≌ Rep.{0} K G where
  functor := toRep K G
  inverse := fromRep K G
  unitIso := NatIso.ofComponents (groupUnit K G)
    (fun _ => Linear.Hom.ext (by rintro ⟨⟩ x; rfl))
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun _ => rfl)
  functor_unitIso_comp _ := rfl

def groupEquivalence : Internal K (groupSite G) ≌ Rep.{0} K G :=
  (internalEquivalence K _).trans (linearGroupEquivalence K G)

#print axioms groupEquivalence
end
end ToposProof.Representations
