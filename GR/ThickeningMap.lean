import GR.Thickening

/-!
# Mapping into a first-order thickening

An arrow into a block is determined by the common base and the maps
onto the individual dual axes, and compatible maps always assemble.
This supplies the constant inclusion and coefficientwise base change.
-/
noncomputable section
namespace GR.Synthetic.Formal.Block
open TrivSqZeroExt
open scoped DualNumber
variable (E : Block) {A B C : Stage} (f : Arrow C A) (g : E.Slot → Arrow C A.tangent)
  (same : ∀ i x, ((g i).hom x).fst = f.hom x)

def buildRing (same : ∀ i x, ((g i).hom x).fst = f.hom x) :
    C.ring →+* (E.extend A).ring where
  toFun x := E.pack A (f.hom x) (fun i => ((g i).hom x).snd)
  map_zero' := E.ext (by rw [base_pack,map_zero,map_zero])
    fun i => by rw [slope_pack,map_zero,snd_zero,slope_zero]
  map_one' := E.ext (by rw [base_pack,map_one,map_one])
    fun i => by rw [slope_pack,map_one,snd_one,slope_one]
  map_add' x y := E.ext (by simp only [base_pack,map_add])
    fun i => by simp only [slope_add,slope_pack,map_add,snd_add]
  map_mul' x y := E.ext (by simp only [base_pack,map_mul])
    fun i => by simp only [slope_mul,slope_pack,base_pack,map_mul,DualNumber.snd_mul,same]

theorem build_base (x : C.ring) : (E.base A).hom (E.buildRing f g same x) = f.hom x :=
  E.base_pack _ _

theorem build_ray (x : C.ring) (i : E.Slot) :
    (E.ray A i).hom (E.buildRing f g same x) = (g i).hom x := by
  apply TrivSqZeroExt.ext
  · rw [origin,build_base,same]
  · exact E.slope_pack _ _ i

def build (same : ∀ i x, ((g i).hom x).fst = f.hom x) : Arrow C (E.extend A) where
  hom := E.buildRing f g same
  real r := by
    apply E.ext
    · rw [build_base, f.real, (E.base A).real]
    · intro i
      unfold slope
      rw [build_ray, (g i).real, (E.ray A i).real]
  faces p hp := by
    obtain ⟨q,hq,rfl⟩ := E.reductions _ p hp
    have eq : (q.comp (E.base A).hom).comp (E.buildRing f g same) = q.comp f.hom :=
      RingHom.ext fun x => congrArg q (E.build_base f g same x)
    rw [eq]
    exact f.faces _ hq
  natural {I} _ {U} {x} hx a := by
    apply E.ext
    · rw [build_base,f.natural,(E.base A).natural]
      congr 2
      exact funext fun i => (E.build_base _ _ _ (x i)).symm
    · intro i
      unfold slope
      rw [build_ray,(g i).natural,(E.ray A i).natural]
      refine congrArg snd ?_
      congr 2
      exact funext fun j => (E.build_ray _ _ _ (x j) i).symm

def includeConst (A : Stage) : Arrow A (E.extend A) :=
  E.build (Arrow.id A) (fun _ => includeBase A) (fun _ _ => rfl)

theorem base_const (a : A.ring) : (E.base A).hom ((E.includeConst A).hom a) = a :=
  E.base_pack _ _

theorem slope_const (a : A.ring) (i : E.Slot) :
    E.slope A ((E.includeConst A).hom a) i = 0 := E.slope_pack _ _ i

def map {A B : Stage} (φ : Arrow A B) : Arrow (E.extend A) (E.extend B) :=
  E.build (φ.comp (E.base A)) (fun i => φ.tangent.comp (E.ray A i)) (by
    intro i x
    change (φ.tangent.hom ((E.ray A i).hom x)).fst = φ.hom ((E.base A).hom x)
    rw [Arrow.tangent_apply]
    exact congrArg φ.hom (E.origin _ _ _))

theorem base_map (φ : Arrow A B) (x : (E.extend A).ring) :
    (E.base B).hom ((E.map φ).hom x) = φ.hom ((E.base A).hom x) := E.base_pack _ _

theorem slope_map (φ : Arrow A B) (x : (E.extend A).ring) (i : E.Slot) :
    E.slope B ((E.map φ).hom x) i = φ.hom (E.slope A x i) := by
  unfold slope map build
  rw [build_ray]
  change (φ.tangent.hom _).snd = _
  rw [Arrow.tangent_apply]
  rfl

theorem map_id (A : Stage) : E.map (Arrow.id A) = Arrow.id (E.extend A) := by
  apply Arrow.ext
  intro x
  exact E.ext (E.base_map _ _) (E.slope_map _ _)

theorem map_comp (φ : Arrow A B) (ψ : Arrow B C) :
    E.map (ψ.comp φ) = (E.map ψ).comp (E.map φ) := by
  apply Arrow.ext
  intro x
  change _ = (E.map ψ).hom ((E.map φ).hom x)
  apply E.ext
  · rw [base_map,base_map,base_map]; rfl
  · intro i
    rw [slope_map,slope_map,slope_map]
    rfl

theorem map_const (φ : Arrow A B) (a : A.ring) :
    (E.map φ).hom ((E.includeConst A).hom a) = (E.includeConst B).hom (φ.hom a) := by
  apply E.ext
  · rw [base_map,base_const,base_const]
  · intro i
    rw [slope_map,slope_const,slope_const,map_zero]

end GR.Synthetic.Formal.Block
