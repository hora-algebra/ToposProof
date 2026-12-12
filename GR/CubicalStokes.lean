import GR.BoxStokes
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Integration and Stokes on smooth cubical chains

A cell is a map from a neighbourhood of a box into the spacetime
sheaf, including plots which require many charts. Chains are formal
integer combinations. The sign of an upper face in direction i is
(-1)^i. The lower face has the opposite sign.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth Formal Formal.Forms Spacetime
open scoped ContDiff _root_.Manifold

structure Cell (X : Space.{0}) (n : ℕ) where
  box : Box n
  plot : Plot box.dom X

abbrev Chain (X : Space.{0}) (n : ℕ) := FreeAddCommGroup (Cell X n)

variable {X Y : Space.{0}} {n : ℕ}

def Cell.face (c : Cell X (n+1)) (i : Fin (n+1)) (upper : Bool) : Cell X n where
  box := c.box.face i upper
  plot := c.plot.comp (completeMap (realizeMap (c.box.inclusion i upper)))

def Cell.integrate (c : Cell X n) (a : DifferentialForm X n) : ℝ :=
  c.box.integral (param c.plot a)

def pair (a : DifferentialForm X n) : Chain X n →+ ℝ :=
  FreeAddCommGroup.lift (fun c => c.integrate a)

def incidence (i : Fin (n+1)) := (-1 : ℤ) ^ i.val

def Cell.boundary (c : Cell X (n+1)) : Chain X n :=
  ∑ i : Fin (n+1), incidence i •
    (FreeAddCommGroup.of (c.face i true) - FreeAddCommGroup.of (c.face i false))

def boundary : Chain X (n+1) →+ Chain X n := FreeAddCommGroup.lift Cell.boundary

theorem pair_cell (a : DifferentialForm X n) (c : Cell X n) :
    pair a (FreeAddCommGroup.of c) = c.integrate a :=
  FreeAddCommGroup.lift_apply_of _ _

theorem boundary_cell (c : Cell X (n+1)) :
    boundary (FreeAddCommGroup.of c) = c.boundary := FreeAddCommGroup.lift_apply_of _ _

theorem Cell.face_integrate (c : Cell X (n+1)) (a : DifferentialForm X n)
    (i : Fin (n+1)) (u : Bool) :
    (c.face i u).integrate a =
      (c.box.face i u).integral (c.box.onFace (param c.plot a) i u) := by
  unfold integrate face
  dsimp only
  rw [param_pre]
  rfl

def Cell.map (f : Morph (complete X) (complete Y)) (c : Cell X n) : Cell Y n :=
  ⟨c.box,f.comp c.plot⟩

def push (f : Morph (complete X) (complete Y)) : Chain X n →+ Chain Y n :=
  FreeAddCommGroup.lift (fun c => FreeAddCommGroup.of (c.map f))

theorem push_cell (f : Morph (complete X) (complete Y)) (c : Cell X n) :
    push f (FreeAddCommGroup.of c) = FreeAddCommGroup.of (c.map f) :=
  FreeAddCommGroup.lift_apply_of _ _

theorem push_boundary (f : Morph (complete X) (complete Y)) (c : Chain X (n+1)) :
    push f (boundary c) = boundary (push f c) := by
  suffices e : (push (n:=n) f).comp boundary = boundary.comp (push f) from
    DFunLike.congr_fun e c
  apply FreeAddCommGroup.lift_ext
  intro a
  simp only [AddMonoidHom.comp_apply,boundary_cell,push_cell,Cell.boundary,map_sum,map_zsmul,
    map_sub]
  rfl

theorem push_pair (f : Morph (complete X) (complete Y)) (a : DifferentialForm Y n)
    (c : Chain X n) : pair a (push f c) = pair (Forms.pull f a) c := by
  suffices e : (pair a).comp (push f) = pair (Forms.pull f a) from DFunLike.congr_fun e c
  apply FreeAddCommGroup.lift_ext
  intro b
  rw [AddMonoidHom.comp_apply,push_cell,pair_cell,pair_cell,Cell.integrate,Cell.integrate,
    param_pull]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (a : DifferentialForm (glued I M) n)

theorem Cell.stokes (c : Cell (glued I M) (n+1)) :
    c.integrate (exterior a) = pair a c.boundary := by
  rw [integrate,param_d, Box.stokes, Cell.boundary, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_sub, pair_cell, pair_cell, face_integrate, face_integrate]
  simp only [incidence, Box.sign, zsmul_eq_mul, Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem stokes (c : Chain (glued I M) (n+1)) :
    pair (exterior a) c = pair a (boundary c) := by
  suffices e : pair (exterior a) = (pair a).comp boundary from DFunLike.congr_fun e c
  apply FreeAddCommGroup.lift_ext
  intro b
  rw [AddMonoidHom.comp_apply,pair_cell,boundary_cell,Cell.stokes]

theorem exact_on_cycle (c : Chain (glued I M) (n+1)) (h : boundary c = 0) :
    pair (exterior a) c = 0 := by rw [stokes, h, map_zero]

end GR.Synthetic.Cubical
