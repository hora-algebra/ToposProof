import gravity.Disk

/-! The exponential by a first-order disk represents prolongation after
sheafification. The base can be any test, including an iterated extension. -/
namespace ToposProof.Gravity.Disk
open GR.Synthetic GR.Synthetic.Formal
noncomputable section
universe u v
variable (L : Block) {A B : Stage} {X : Space.{u}} {Y : Space.{v}}

abbrev jet (X : Space.{u}) : Space.{u} where
  obj A := X.obj (L.extend A)
  map φ := X.map (L.map φ)
  identity := by intro A x; rw [L.map_id, X.identity]
  composition f g x := by rw [L.map_comp, X.composition]

def along (f : Morph X Y) : Morph (jet L X) (jet L Y) where
  app := f.app
  natural φ := f.natural (L.map φ)

abbrev test (U : Test) : Test := ⟨U.dim, U.dom, L :: U.shape⟩

theorem along_local {f : Morph X Y} (h : LocalIso f) : LocalIso (along L f) := by
  constructor
  · intro A y U φ p
    obtain ⟨V,i,m,x,hx⟩ := h.onto y (test L U) (L.map φ) p
    refine ⟨V,i,m,x,?_⟩
    change f.app x = Y.map (L.map ((U.res i).comp φ)) y
    rw [L.map_comp]
    exact hx
  · intro A x y e U φ p
    obtain ⟨V,i,m,u⟩ := h.reflect (x:=x) (y:=y) e (test L U) (L.map φ) p
    refine ⟨V,i,m,?_⟩
    change X.map (L.map ((U.res i).comp φ)) x = X.map (L.map ((U.res i).comp φ)) y
    rw [L.map_comp]
    exact u

abbrev members (X : Space.{u}) := exponential (W L).space X

variable (F : Family (W L).space (sampled X) A)

def get (U : Test) (φ : Arrow A U.alg) (t : pts L U.alg) : X.obj U.alg :=
  (F.app φ ((sample (raw L)).app t)).val U (Arrow.id _)

theorem get_natural (U V : Test) (φ : Arrow A U.alg) (ψ : Arrow U.alg V.alg) (t : pts L U.alg) :
    X.map ψ (get L F U φ t) = get L F V (ψ.comp φ) ((raw L).map ψ t) := by
  have e := F.natural φ ψ ((sample (raw L)).app t)
  exact ((F.app φ ((sample (raw L)).app t)).natural U V (Arrow.id U.alg) ψ).trans
    (congrArg (fun b : Sample X V.alg => b.val V (Arrow.id _)) e)

theorem get_full (φ : Arrow A B) (t : (W L).space.obj B) (U : Test) (ψ : Arrow B U.alg) :
    (F.app φ t).val U ψ = get L F U (ψ.comp φ) (t.val U ψ) := by
  have e := F.natural φ ψ t
  change _ = F.app _ ((sampled (raw L)).map ψ t) at e
  rw [sample_at t U ψ] at e
  exact congrArg (fun b : Sample X U.alg => b.val U (Arrow.id _)) e

def encode : Sample (jet L X) A where
  val U φ := get L F (test L U) ((L.includeConst _).comp φ) (generic L U.alg)
  natural U V φ ψ := by
    have h := get_natural L F (test L U) (test L V) ((L.includeConst _).comp φ)
      (L.map ψ) (generic L U.alg)
    have b : (L.map ψ).comp ((L.includeConst _).comp φ) =
        (L.includeConst _).comp (ψ.comp φ) := congrArg (fun k => k.comp φ) (const_map L ψ)
    erw [generic_map,b] at h
    exact h

def decode (z : Sample (jet L X) A) : Family (W L).space (sampled X) A where
  app φ t := {
    val U ψ := X.map (evaluate L (t.val U ψ)) (z.val U (ψ.comp φ))
    natural U V ψ η := by
      have e := t.natural U V ψ η
      rw [← X.composition,eval_map,e,X.composition]
      exact congrArg (X.map _) (z.natural U V (ψ.comp φ) η) }
  natural _ _ _ := rfl

theorem decode_encode : decode L (encode L F) = F := by
  apply Family.ext
  intro B φ t
  apply Sample.ext
  intro U ψ
  let k := ψ.comp φ
  let d := t.val U ψ
  let δ := evaluate L d
  have e := get_natural L F (test L U) U ((L.includeConst _).comp k) δ (generic L U.alg)
  have b : δ.comp ((L.includeConst _).comp k) = k :=
    congrArg (fun f => f.comp k) (eval_base L d)
  erw [b,eval_generic] at e
  exact e.trans (get_full L F φ t U ψ).symm

theorem retract (A : Stage) :
    (evaluate L (generic L A)).comp (L.map (L.includeConst A)) = Arrow.id _ := by
  apply L.arrow_ext
  · apply Arrow.ext
    intro a
    change L.evalRing _ _ (generic L A).property
      ((L.map (L.includeConst A)).hom ((L.includeConst A).hom a)) = (L.includeConst A).hom a
    rw [L.map_const, L.eval_const]
    rfl
  · intro i
    change (evaluate L (generic L A)).hom ((L.map (L.includeConst A)).hom _) =
      L.parameter A i
    rw [L.map_param]
    exact L.eval_param _ _ (generic L A).property i

theorem encode_decode (z : Sample (jet L X) A) : encode L (decode L z) = z := by
  apply Sample.ext
  intro U φ
  have e := z.natural U (test L U) φ (L.includeConst U.alg)
  change X.map (evaluate L (generic L U.alg))
    (z.val (test L U) ((L.includeConst U.alg).comp φ)) = _
  erw [← e]
  exact (X.composition _ _ _).symm.trans
    ((congrArg (fun p => X.map p (z.val U φ)) (retract L U.alg)).trans (X.identity _))

def samples (X : Space.{u}) : Iso (members L (sampled X)) (sampled (jet L X)) where
  component _ := ⟨encode L,decode L,decode_encode L,encode_decode L⟩
  natural _ _ := rfl

def disks (s : IsSheaf X) : Iso (members L X) (sampled (jet L X)) :=
  (expIso (W L).space (sampleIso s)).trans (samples L X)

def inject (X : Space.{u}) : Morph (jet L X) (members L (complete X)) :=
  (disks L (complete_sheaf X)).inv.comp
    ((sample (jet L (complete X))).comp (along L (unitMap X)))

theorem inject_local (X : Space.{u}) : LocalIso (inject L X) :=
  (local_inv _).comp ((sample_local _).comp (along_local L (unit_local X)))

def comparisonIso (X : Space.{u}) : Iso (complete (jet L X)) (members L (complete X)) :=
  comparison (unit_local _) (inject_local L X) (complete_sheaf _)
    (IsSheaf.exp (complete_sheaf X) (W L).space)

end
end ToposProof.Gravity.Disk
