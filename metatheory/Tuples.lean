import metatheory.Semantics

/-! A tuple of fields and a field of tuples have the same generalized
elements. Each slot can itself be a tensor, including an exponential. -/
namespace ToposProof
open Base
universe u v

inductive Tuple where
  | slot (a : Ty)
  | both (a b : Tuple)

namespace Tuple

@[reducible] def fibre : Tuple → Ty
  | .slot a => a
  | .both a b => .prod a.fibre b.fibre

@[reducible] def fields (v : Ty) : Tuple → Ty
  | .slot a => .arr v a
  | .both a b => .prod (a.fields v) (b.fields v)

variable {C : Base.{u,v}} (M : Model C) (v : Ty) {X Y : C.Obj}

def collect : (a : Tuple) → C.Hom (C.prod X (M.obj v)) (M.obj a.fibre) →
    C.Hom X (M.obj (a.fields v))
  | .slot _, f => C.curry f
  | .both a b, f => C.pair (collect a (f ≫ₜ C.fst _ _)) (collect b (f ≫ₜ C.snd _ _))

def display : (a : Tuple) → C.Hom X (M.obj (a.fields v)) →
    C.Hom (C.prod X (M.obj v)) (M.obj a.fibre)
  | .slot _, g => ap (C.fst _ _ ≫ₜ g) (C.snd _ _)
  | .both a b, g => C.pair (display a (g ≫ₜ C.fst _ _)) (display b (g ≫ₜ C.snd _ _))

theorem display_collect (a : Tuple) (f : C.Hom (C.prod X (M.obj v)) (M.obj a.fibre)) :
    a.display M v (a.collect M v f) = f := by
  induction a with
  | slot => exact C.beta f
  | both a b ia ib =>
    simp only [collect, display, pair_fst, pair_snd, ia, ib, pair_eta]

theorem collect_display (a : Tuple) (g : C.Hom X (M.obj (a.fields v))) :
    a.collect M v (a.display M v g) = g := by
  induction a with
  | slot => exact C.eta g
  | both a b ia ib =>
    simp only [collect, display, pair_fst, pair_snd, ia, ib, pair_eta]

theorem collect_pull (a : Tuple) (f : C.Hom (C.prod X (M.obj v)) (M.obj a.fibre))
    (p : C.Hom Y X) :
    p ≫ₜ a.collect M v f = a.collect M v (lift p (M.obj v) ≫ₜ f) := by
  induction a with
  | slot => exact curry_pull f p
  | both a b ia ib => simp only [collect, comp_pair, ia, ib, assoc]

theorem display_pull (a : Tuple) (g : C.Hom X (M.obj (a.fields v))) (p : C.Hom Y X) :
    a.display M v (p ≫ₜ g) = lift p (M.obj v) ≫ₜ a.display M v g := by
  rw [← display_collect M v a (lift p _ ≫ₜ _), ← collect_pull, collect_display]

#print axioms display_collect
#print axioms collect_display
#print axioms collect_pull
#print axioms display_pull
end Tuple
end ToposProof
