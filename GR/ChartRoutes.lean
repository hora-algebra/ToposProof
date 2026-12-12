import GR.PathTransport
import GR.RouteAlgebra

/-!
# Horizontal lifting twice in chart coordinates

The input is an arbitrary double path. Both lifts are obtained from
the unique horizontal extension theorem, with no prescribed value for
the mixed displacement of the base square.
-/
noncomputable section
namespace GR.Synthetic.Grid
open GR.Smooth TrivSqZeroExt Fan GR.Route
open scoped DualNumber
variable {I : Type} [Fintype I] {U : Domain I} {A : Stage} {x : Pt U A}
  {a b : TangentAt (openSpace U) x} (Γ : I → I → I → Functions U)

def atPoint (Γ : I → I → I → Functions U) (x : Pt U A) (k i j : I) :=
  read x (Γ k i j)

abbrev move (a b : TangentAt (openSpace U) x) :=
  (connect Γ).parallel (complete Γ) a b

theorem move_fst (a b : TangentAt (openSpace U) x) (i : I) :
    (coords a.val (move Γ a b) i).fst = coords x b i :=
  vel_fst ((connect Γ).lift (complete Γ) a b) i

theorem move_snd (a b : TangentAt (openSpace U) x) (i : I) :
    (coords a.val (move Γ a b) i).snd = -times (atPoint Γ x) (coords x a) (coords x b) i := by
  rw [times_gram]
  exact congrFun ((horizontal_iff _ _).mp
    ((connect Γ).lift_horizontal (complete Γ) a b)) i

def journey (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) : A.ring[ε][ε] :=
  coords s.point ((connect Γ).route (complete Γ) s t) i

def returning (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) : A.ring[ε][ε] :=
  coords s.point ((connect Γ).reverseRoute (complete Γ) s t) i

theorem returning_swap (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) :
    returning Γ s t i = (swapAxes A).hom (journey Γ s.transpose t i) :=
  congrArg snd (tangent_dp (swapAxes A)
    (((connect Γ).route (complete Γ) s.transpose t).val.val i))

theorem mixed_transpose (s : Square a b) : mixed s.transpose.point = mixed s.point := by
  funext i
  have h := congrArg (fun z : A.ring[ε][ε] => z.snd.snd) (swap_apply (s.point.val i))
  exact h

theorem journey_fst (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) :
    (journey Γ s t i).fst = coords a.val (move Γ a t) i :=
  move_fst Γ s.leg (move Γ a t) i

theorem journey_snd (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) :
    (journey Γ s t i).snd =
      -times (atPoint Γ a.val) (coords a.val s.leg) (coords a.val (move Γ a t)) i :=
  move_snd Γ s.leg (move Γ a t) i

theorem at_fst (a : TangentAt (openSpace U) x) (k i j : I) :
    (atPoint Γ a.val k i j).fst = atPoint Γ x k i j := path_const a (Γ k i j)

theorem journey_origin (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) :
    (journey Γ s t i).fst.fst = coords x t i := by rw [journey_fst,move_fst]

theorem journey_row (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) :
    (journey Γ s t i).fst.snd = -times (atPoint Γ x) (coords x a) (coords x t) i := by
  rw [journey_fst,move_snd]

theorem journey_col (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) :
    (journey Γ s t i).snd.fst = -times (atPoint Γ x) (coords x b) (coords x t) i := by
  rw [journey_snd, fst_neg]
  exact congrArg Neg.neg (times_fst _ _ _ _ _ _ (at_fst Γ a) (vel_fst s) (move_fst Γ a t) i)

variable [DecidableEq I]

def gradient (Γ : I → I → I → Functions U) (x : Pt U A) (l k i j : I) :=
  read x (diff l (Γ k i j))

theorem at_snd (a : TangentAt (openSpace U) x) (k i j : I) :
    (atPoint Γ a.val k i j).snd = ∑ l, coords x a l * gradient Γ x l k i j :=
  path_slope a (Γ k i j)

theorem journey_mixed (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) :
    (journey Γ s t i).snd.snd =
      corner (atPoint Γ x) (gradient Γ x) (coords x a) (coords x b) (mixed s.point) (coords x t) i := by
  rw [journey_snd, snd_neg]
  exact times_snd _ _ _ _ _ _ _ _ _ (at_fst Γ a) (at_snd Γ a)
    (vel_fst s) (vel_snd s) (move_fst Γ a t) (move_snd Γ a t) i

def curvatureVector (a b t : TangentAt (openSpace U) x) (i : I) :=
  ∑ k, ∑ l, coords x a k * coords x b l *
    (∑ j, read x (loopR diff_partial Γ i j k l) * coords x t j)

theorem read_riem (i j k l : I) (x : Pt U A) :
    read x (loopR diff_partial Γ i j k l) =
    riem (atPoint Γ x) (gradient Γ x) i j k l := by
  rw [loopR_eq]
  simp only [riem, atPoint, gradient, curvature, map_add, map_sum, map_mul, map_sub]

theorem route_difference (s : Square a b) (t : TangentAt (openSpace U) x) (i : I) :
    returning Γ s t i - journey Γ s t i =
      dualPair (dualPair 0 0) (dualPair 0 (curvatureVector Γ a b t i)) := by
  rw [returning_swap,swap_apply]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · simp only [fst_sub,dp_fst,journey_origin,sub_self]
  · simp only [fst_sub,snd_sub,dp_fst,dp_snd,journey_col,journey_row,sub_self]
  · simp only [snd_sub,fst_sub,dp_snd,dp_fst,journey_row,journey_col,sub_self]
  · simp only [snd_sub,dp_snd,journey_mixed,mixed_transpose,difference,curvatureVector,read_riem]

end GR.Synthetic.Grid
