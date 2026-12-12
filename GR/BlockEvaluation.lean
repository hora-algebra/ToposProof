import GR.JointTaylor

/-!
# Substitution out of a first-order block

An arbitrary substitution on the base and a jointly square-zero list
of parameter values determine a smooth substitution of the extension.
-/
noncomputable section
namespace GR.Synthetic.Formal.Block
open GR.Smooth TrivSqZeroExt
open scoped Classical
variable (E : Block) {A B : Stage} (φ : Arrow A B) (t : E.Slot → B.ring) (h : JointZero t)

private theorem calc_prod {K R : Type} [Fintype K] [CommRing R] (a b : R) (u v s : K → R)
    (hs : JointZero s) :
    a*b + ∑ i, s i * (a * v i + u i * b) =
    (a + ∑ i, s i * u i) * (b + ∑ i, s i * v i) := by
  rw [add_mul, mul_add, mul_add, hs.products u v, add_zero, Finset.mul_sum, Finset.sum_mul,
    add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (a*b + ·) (Finset.sum_congr rfl fun i _ => by ring)

def evalRing (h : JointZero t) : (E.extend A).ring →+* B.ring where
  toFun x := φ.hom ((E.base A).hom x) + ∑ i, t i * φ.hom (E.slope A x i)
  map_zero' := by simp [slope_zero]
  map_one' := by simp [slope_one]
  map_add' x y := by
    simp only [slope_add,map_add,mul_add,Finset.sum_add_distrib]
    ring
  map_mul' x y := by
    simp only [slope_mul,map_add,map_mul]
    exact calc_prod _ _ (fun i => φ.hom (E.slope A x i))
      (fun i => φ.hom (E.slope A y i)) t h

theorem eval_formula (x : (E.extend A).ring) :
    E.evalRing φ t h x = φ.hom ((E.base A).hom x) + ∑ i, t i * φ.hom (E.slope A x i) := rfl

theorem eval_const (x : A.ring) :
    E.evalRing φ t h ((E.includeConst A).hom x) = φ.hom x := by
  simp [eval_formula, base_const, slope_const]

theorem eval_faces : (E.extend A).Reduction B.toBase (E.evalRing φ t h) := by
  intro p hp
  have eq : p.comp (E.evalRing φ t h) = (p.comp φ.hom).comp (E.base A).hom := by
    apply RingHom.ext
    intro x
    simp [eval_formula, h.reduced p]
  rw [eq]
  exact (E.base A).faces _ (φ.faces _ hp)

theorem slope_act {I : Type} [Fintype I] {U : Domain I} {x : I → (E.extend A).ring}
    (hx : (E.extend A).In U x) (f : Fn U) (i : E.Slot) :
    E.slope A ((E.extend A).act hx f) i =
      ∑ j, E.slope A (x j) i * A.act (hx.map (E.base A).faces) (d j f) := by
  unfold slope
  rw [Arrow.natural]
  change Stage.velocity (hx.map (E.ray A i).faces) f = _
  unfold Stage.velocity
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 3
  exact funext fun _ => E.origin _ _ _

def evaluate (h : JointZero t) : Arrow (E.extend A) B where
  hom := E.evalRing φ t h
  real r := by
    rw [← (E.includeConst A).real,eval_const,φ.real]
  faces := E.eval_faces φ t h
  natural {I} _ {U} {x} hx f := by
    have m := (hx.map (E.base A).faces).map φ.faces
    let v := fun i j => φ.hom (E.slope A (x j) i)
    have e := h.taylor m v Finset.univ f
    refine Eq.trans ?_ e.symm
    simp only [eval_formula, slope_act, v, map_sum, map_mul, Arrow.natural]

end GR.Synthetic.Formal.Block
