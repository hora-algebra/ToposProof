import representation.Categories

/-! Presheaves on the free category of Q give diagrams on the
opposite quiver. Recover every restriction by induction on paths. -/
namespace ToposProof.Representations
open CategoryTheory
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q]

namespace OppRep

theorem Hom.ext {A B : OppRep K Q} {f g : Hom A B}
    (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun i => LinearMap.ext (h i)

instance : Category (OppRep K Q) where
  Hom := Hom
  id _ := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨fun i => (g.app i).comp (f.app i), by
    intro i j u x
    exact (congrArg (g.app i) (f.commute u x)).trans (g.commute u _)⟩
  id_comp _ := Hom.ext fun _ _ => rfl
  comp_id _ := Hom.ext fun _ _ => rfl
  assoc _ _ _ := Hom.ext fun _ _ => rfl

end OppRep

abbrev onEdges (X : Linear K (pathSite Q)) : OppRep K Q where
  V := X.space.obj
  group := X.group
  action := X.action
  arrow a := X.res (Quiver.Hom.toPath a)

def edgeMap {X Y : Linear K (pathSite Q)} (f : Linear.Hom X Y) :
    OppRep.Hom (onEdges X) (onEdges Y) where
  app := f.app
  commute a := f.natural (Quiver.Hom.toPath a)

theorem allPaths (X : Linear K (pathSite Q)) {i j : Q} (p : Quiver.Path i j)
    (x : X.space.obj j) : (onEdges X).restrict p x = X.space.res p x := by
  induction p with
  | nil =>
    rw [OppRep.restrict]
    exact (X.space.identity _ x).symm
  | cons p a ih =>
    rw [OppRep.restrict]
    change (onEdges X).restrict p (X.space.res (Quiver.Hom.toPath a) x) = _
    rw [ih]
    have e := (X.space.compose p (Quiver.Hom.toPath a) x).symm
    simpa only [pathSite, Quiver.Hom.toPath, Quiver.Path.comp_cons, Quiver.Path.comp_nil] using e

variable (K Q)

def toEdges : Linear K (pathSite Q) ⥤ OppRep K Q where
  obj := onEdges
  map f := edgeMap f
  map_id _ := OppRep.Hom.ext fun _ _ => rfl
  map_comp _ _ := OppRep.Hom.ext fun _ _ => rfl

def fromEdges : OppRep K Q ⥤ Linear K (pathSite Q) where
  obj := OppRep.object
  map f := OppRep.Hom.transform f
  map_id _ := Linear.Hom.ext fun _ _ => rfl
  map_comp _ _ := Linear.Hom.ext fun _ _ => rfl

def pathUnit (X : Linear K (pathSite Q)) : X ≅ (onEdges X).object where
  hom := ⟨fun _ => LinearMap.id, fun p x => (allPaths X p x).symm⟩
  inv := ⟨fun _ => LinearMap.id, allPaths X⟩
  hom_inv_id := Linear.Hom.ext fun _ _ => rfl
  inv_hom_id := Linear.Hom.ext fun _ _ => rfl

theorem oneEdge (X : OppRep K Q) {i j : Q} (a : i ⟶ j) (x : X.V j) :
    (onEdges X.object).arrow a x = X.arrow a x := by
  change X.restrict (Quiver.Hom.toPath a) x = _
  simp only [Quiver.Hom.toPath, OppRep.restrict, LinearMap.comp_apply, LinearMap.id_apply]

def edgeCounit (X : OppRep K Q) : onEdges X.object ≅ X where
  hom := ⟨fun _ => LinearMap.id, oneEdge K Q X⟩
  inv := ⟨fun _ => LinearMap.id, fun a x => (oneEdge K Q X a x).symm⟩
  hom_inv_id := OppRep.Hom.ext fun _ _ => rfl
  inv_hom_id := OppRep.Hom.ext fun _ _ => rfl

def linearQuiverEquivalence : Linear K (pathSite Q) ≌ OppRep K Q where
  functor := toEdges K Q
  inverse := fromEdges K Q
  unitIso := NatIso.ofComponents (pathUnit K Q) (fun _ => Linear.Hom.ext fun _ _ => rfl)
  counitIso := NatIso.ofComponents (edgeCounit K Q) (fun _ => OppRep.Hom.ext fun _ _ => rfl)
  functor_unitIso_comp _ := OppRep.Hom.ext fun _ _ => rfl

def quiverEquivalence : Internal K (pathSite Q) ≌ OppRep K Q :=
  (internalEquivalence K _).trans (linearQuiverEquivalence K Q)

#print axioms allPaths
#print axioms quiverEquivalence
end
end ToposProof.Representations
