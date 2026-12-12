import GR.EinsteinLocal

/-!
# Finite first-order thickenings for the site of formal opens

A block consists of a constant term and finitely many independent
first-order coefficients. The defining decomposition is verified here
for the dual-number extension and for an arbitrary finite fan of axes.
Iterating blocks retains mixed coefficients between different blocks.
-/
noncomputable section
namespace GR.Synthetic.Formal
open TrivSqZeroExt Fan
open scoped DualNumber

structure Block where
  Slot : Type
  [finite : Fintype Slot]
  extend : Stage → Stage
  base (A : Stage) : Arrow (extend A) A
  ray (A : Stage) : Slot → Arrow (extend A) A.tangent
  origin (A : Stage) (x : (extend A).ring) (i : Slot) :
    ((ray A i).hom x).fst = (base A).hom x
  reductions (A : Stage) (p : (extend A).ring →+* ℝ) (h : p ∈ (extend A).faces) :
    ∃ q ∈ A.faces, p = q.comp (base A).hom
  split (A : Stage) : Function.Bijective
    (fun x : (extend A).ring => ((base A).hom x,fun i => ((ray A i).hom x).snd))

attribute [instance] Block.finite

def dual : Block where
  Slot := Unit
  extend := Stage.tangent
  base := reduceBase
  ray A _ := Arrow.id A.tangent
  origin _ _ _ := rfl
  reductions _ _ h := by
    obtain ⟨q,hq,rfl⟩ := h
    exact ⟨q,hq,rfl⟩
  split A := by
    constructor
    · intro x y e
      have f : (x.fst,fun _ : Unit => x.snd) = (y.fst,fun _ : Unit => y.snd) := e
      have g := congrArg Prod.fst f
      have k := congrArg (fun t => t.2 ()) f
      exact TrivSqZeroExt.ext g k
    · exact fun y => ⟨dualPair y.1 (y.2 ()),rfl⟩

private def fanElement (A : Stage) (K : Type) (x : A.ring) (v : K → A.ring) :
    (Fan.stage A K).ring :=
  ⟨fun i => match i with
    | none => x
    | some k => dualPair x (v k), fun _ => rfl⟩

def axes (K : Type) [Fintype K] : Block where
  Slot := K
  extend A := Fan.stage A K
  base A := Fan.base A K
  ray A i := Fan.ray A i
  origin _ := Fan.origin
  reductions A _ h := by
    obtain ⟨_|k,q,hq,rfl⟩ := h
    · exact ⟨q,hq,rfl⟩
    · obtain ⟨p,hp,rfl⟩ := hq
      exact ⟨p,hp,RingHom.ext fun x => congrArg p (Fan.origin x k)⟩
  split A := by
    constructor
    · intro x y e
      have h : (Fan.base A K).hom x = (Fan.base A K).hom y := congrArg Prod.fst e
      apply (Fan.diagram A K).joint
      rintro (_|i)
      · exact h
      · exact TrivSqZeroExt.ext ((Fan.origin x i).trans (h.trans (Fan.origin y i).symm))
          (congrArg (fun t => t.2 i) e)
    · exact fun y => ⟨fanElement A K y.1 y.2,rfl⟩

namespace Block
variable (E : Block) {A B C : Stage}

def slope (A : Stage) (x : (E.extend A).ring) (i : E.Slot) : A.ring :=
  ((E.ray A i).hom x).snd

def components (A : Stage) :
    (E.extend A).ring ≃ A.ring × (E.Slot → A.ring) :=
  Equiv.ofBijective _ (E.split A)

def pack (A : Stage) (x : A.ring) (v : E.Slot → A.ring) : (E.extend A).ring :=
  (E.components A).symm (x,v)

theorem base_pack (a : A.ring) (v : E.Slot → A.ring) : (E.base A).hom (E.pack A a v) = a :=
  congrArg Prod.fst ((E.components A).apply_symm_apply (a,v))

theorem slope_pack (a : A.ring) (v : E.Slot → A.ring) (i : E.Slot) :
    E.slope A (E.pack A a v) i = v i :=
  congrArg (fun t => t.2 i) ((E.components A).apply_symm_apply (a,v))

theorem ext {x y : (E.extend A).ring} (h : (E.base A).hom x = (E.base A).hom y)
    (k : ∀ i, E.slope A x i = E.slope A y i) : x = y :=
  (E.split A).injective (Prod.ext h (funext k))

theorem slope_zero (i : E.Slot) : E.slope A 0 i = 0 := by simp [slope]
theorem slope_one (i : E.Slot) : E.slope A 1 i = 0 := by simp [slope]

theorem slope_add (x y : (E.extend A).ring) (i : E.Slot) :
    E.slope A (x+y) i = E.slope A x i + E.slope A y i := by simp [slope]

theorem slope_mul (x y : (E.extend A).ring) (i : E.Slot) :
    E.slope A (x*y) i = (E.base A).hom x * E.slope A y i + E.slope A x i * (E.base A).hom y := by
  simp only [slope,map_mul,DualNumber.snd_mul,E.origin]

theorem mixed_zero {x y : (E.extend A).ring}
    (hx : (E.base A).hom x = 0) (hy : (E.base A).hom y = 0) : x*y = 0 := by
  apply E.ext
  · rw [map_mul,hx,zero_mul,map_zero]
  · intro i
    rw [E.slope_mul,hx,hy,E.slope_zero,zero_mul,mul_zero,add_zero]

theorem real_reduction (p : (E.extend A).ring →+* ℝ) (x y : (E.extend A).ring)
    (h : (E.base A).hom x = (E.base A).hom y) : p x = p y := by
  have k : (E.base A).hom (x-y) = 0 := by rw [map_sub,h,sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact mul_self_eq_zero.mp (by rw [← map_mul,E.mixed_zero k k,map_zero])

end Block
end GR.Synthetic.Formal
