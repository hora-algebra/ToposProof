import GR.FormalCover

/-!
# Effective descent of all infinitesimal coefficients

If a cover is an equalizer on scalars it remains so after any block.
The resulting equalizer on iterated thickenings includes mixed terms.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
universe u
variable {B : Type u}

structure CoverDiagram (B : Type u) where
  whole : Stage
  part : B → Stage
  meet : B → B → Stage
  p (b : B) : Arrow whole (part b)
  l (b c : B) : Arrow (part b) (meet b c)
  r (b c : B) : Arrow (part c) (meet b c)

namespace CoverDiagram
variable (D : CoverDiagram B)

def Effective : Prop :=
  ScalarCover (fun b => (D.p b).hom) (fun b c => (D.l b c).hom) (fun b c => (D.r b c).hom)

def extend (E : Block) : CoverDiagram B where
  whole := E.extend D.whole
  part b := E.extend (D.part b)
  meet b c := E.extend (D.meet b c)
  p b := E.map (D.p b)
  l b c := E.map (D.l b c)
  r b c := E.map (D.r b c)

theorem extend_effective (E : Block) (h : D.Effective) : (D.extend E).Effective := by
  unfold Effective extend
  constructor
  · intro b c x
    have e : (D.l b c).comp (D.p b) = (D.r b c).comp (D.p c) := Arrow.ext (h.comm b c)
    have k := (E.map_comp (D.p b) (D.l b c)).symm.trans
      ((congrArg (E.map) e).trans (E.map_comp _ _))
    exact congrArg (fun a => a.hom x) k
  · intro x y eq
    apply E.ext
    · apply h.sep
      intro b
      exact (E.base_map (D.p b) x).symm.trans
        ((congrArg (E.base _).hom (eq b)).trans (E.base_map _ _))
    · intro i
      apply h.sep
      intro b
      exact (E.slope_map (D.p b) x i).symm.trans
        ((congrArg (fun a => E.slope (D.part b) a i) (eq b)).trans (E.slope_map _ _ i))
  · intro z k
    let x (b : B) := (E.base _).hom (z b)
    let v (i : E.Slot) (b : B) := E.slope (D.part b) (z b) i
    have kx (b c : B) : (D.l b c).hom (x b) = (D.r b c).hom (x c) :=
      (E.base_map (D.l b c) _).symm.trans
        ((congrArg (E.base _).hom (k b c)).trans (E.base_map _ _))
    have kv (i : E.Slot) (b c : B) : (D.l b c).hom (v i b) = (D.r b c).hom (v i c) :=
      (E.slope_map (D.l b c) _ i).symm.trans
        ((congrArg (fun a => E.slope (D.meet b c) a i) (k b c)).trans (E.slope_map _ _ i))
    obtain ⟨a,ha⟩ := h.glue x kx
    choose w hw using fun i => h.glue (v i) (kv i)
    refine ⟨E.pack D.whole a w,fun b => ?_⟩
    change (E.map (D.p b)).hom (E.pack D.whole a w) = z b
    apply E.ext
    · rw [E.base_map,E.base_pack]
      exact ha b
    · intro i
      rw [E.slope_map,E.slope_pack]
      exact hw i b

end CoverDiagram

variable {I : Type} [Fintype I] {U : Domain I} (s : Shape) (F : Cover U B)

def coverDiagram : CoverDiagram B where
  whole := stage s U
  part b := stage s (F.part b)
  meet b c := stage s (meet (F.part b) (F.part c))
  p b := cut s (F.sub b)
  l _ _ := cut s (fun _ h => h.1)
  r _ _ := cut s (fun _ h => h.2)

theorem sub_restriction {V : Domain I} (h : V.carrier ⊆ U.carrier) :
    (subArrow h).hom = restr h := RingHom.ext (sub_apply h)

theorem effective : (coverDiagram s F).Effective := by
  induction s with
  | nil =>
    change ScalarCover (fun b => (subArrow (F.sub b)).hom)
      (fun b c => (subArrow (U:=F.part b) (V:=meet (F.part b) (F.part c)) (fun _ h => h.1)).hom)
      (fun b c => (subArrow (U:=F.part c) (V:=meet (F.part b) (F.part c)) (fun _ h => h.2)).hom)
    convert F.equalizer using 1
    · exact funext fun b => sub_restriction (F.sub b)
    · exact funext fun b => funext fun c => sub_restriction
        (U:=F.part b) (V:=meet (F.part b) (F.part c)) (fun _ h => h.1)
    · exact funext fun b => funext fun c => sub_restriction
        (U:=F.part c) (V:=meet (F.part b) (F.part c)) (fun _ h => h.2)
  | cons E s ih => exact (coverDiagram s F).extend_effective E ih

end GR.Synthetic.Formal
