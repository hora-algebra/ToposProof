import GR.DifferentialEquiv

/-!
# An equivalence of global solution spaces

Present each patch and each overlap of the same atlas using a different
differential ring. The proof transports the overlap maps and identifies
the two equalizers, including the metric, its inverse, and matter.
-/

namespace GR.Atlas
universe u v w x y
variable {I : Type u} [Fintype I] [DecidableEq I] {U : Type w} {W : Type x}
  {X : Atlas.{u,v,w,x} I U W}

structure Presentation (X : Atlas.{u,v,w,x} I U W) where
  patch : U → Patch.{u,y} I
  overlap : W → Patch.{u,y} I
  onPatch : ∀ p, DifferentialEquiv (X.patch p) (patch p)
  onOverlap : ∀ e, DifferentialEquiv (X.overlap e) (overlap e)

namespace Presentation

variable (P : X.Presentation)

abbrev atlas : Atlas I U W where
  patch := P.patch
  overlap := P.overlap
  src := X.src
  dst := X.dst
  left e := (P.onPatch (X.src e)).change (P.onOverlap e) (X.left e)
  right e := (P.onPatch (X.dst e)).change (P.onOverlap e) (X.right e)

def scalar : X.Scalar ≃ P.atlas.Scalar where
  toFun s := ⟨fun p => (P.onPatch p).ring (s.val p), by
    intro e
    exact ((P.onPatch _).change_apply (P.onOverlap e) (X.left e) _).trans
      ((congrArg (P.onOverlap e).ring (s.property e)).trans
        ((P.onPatch _).change_apply (P.onOverlap e) (X.right e) _).symm)⟩
  invFun s := ⟨fun p => (P.onPatch p).ring.symm (s.val p), by
    intro e
    apply (P.onOverlap e).ring.injective
    rw [← (P.onPatch _).change_apply, ← (P.onPatch _).change_apply,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact s.property e⟩
  left_inv s := Subtype.ext (funext fun p => (P.onPatch p).ring.symm_apply_apply (s.val p))
  right_inv s := Subtype.ext (funext fun p => (P.onPatch p).ring.apply_symm_apply (s.val p))

omit [Fintype I] [DecidableEq I] in
private theorem cancel_tensor {L N : Patch I} (r : DifferentialEquiv L N) (t : I → I → N.ring) :
    r.tensor (r.symm.tensor t) = t :=
  funext fun i => funext fun j => r.ring.apply_symm_apply (t i j)

def tensor : X.Tensor ≃ P.atlas.Tensor where
  toFun t := ⟨fun p => (P.onPatch p).tensor (t.val p), by
    intro e
    exact ((P.onPatch _).change_pull (P.onOverlap e) (X.left e) _).trans
      ((congrArg (P.onOverlap e).tensor (t.property e)).trans
        ((P.onPatch _).change_pull (P.onOverlap e) (X.right e) _).symm)⟩
  invFun t := ⟨fun p => (P.onPatch p).symm.tensor (t.val p), by
    intro e
    have h := t.property e
    have inj : Function.Injective (P.onOverlap e).tensor :=
      fun _ _ h => funext fun i => funext fun j => (P.onOverlap e).ring.injective
        (congrFun (congrFun h i) j)
    apply inj
    rw [← (P.onPatch _).change_pull, ← (P.onPatch _).change_pull, cancel_tensor, cancel_tensor]
    exact h⟩
  left_inv t := Subtype.ext (funext fun p => cancel_tensor (P.onPatch p).symm (t.val p))
  right_inv t := Subtype.ext (funext fun p => cancel_tensor (P.onPatch p) (t.val p))

end Presentation

theorem Geometry.determine {M N : X.Geometry} (g : M.g = N.g) : M = N := by
  have eq : M.h = N.h := by
    funext p
    have m := M.metric p
    rw [g] at m
    exact m.inverse_unique (N.metric p)
  have half : M.half = N.half := by
    funext p
    calc
      _ = M.half p * (N.half p + N.half p) := by rw [N.two, mul_one]
      _ = (M.half p + M.half p) * N.half p := by ring
      _ = N.half p := by rw [M.two, one_mul]
  cases M
  cases N
  congr

namespace Presentation
variable (P : X.Presentation)

def geometry : X.Geometry ≃ P.atlas.Geometry where
  toFun M := {
    g := P.tensor M.g
    h p := (P.onPatch p).tensor (M.h p)
    metric p := (P.onPatch p).metric (M.metric p)
    half p := (P.onPatch p).ring (M.half p)
    two p := by rw [← map_add, M.two, map_one] }
  invFun N := {
    g := P.tensor.symm N.g
    h p := (P.onPatch p).symm.tensor (N.h p)
    metric p := (P.onPatch p).symm.metric (N.metric p)
    half p := (P.onPatch p).ring.symm (N.half p)
    two p := by rw [← map_add, N.two, map_one] }
  left_inv M := Geometry.determine (P.tensor.symm_apply_apply M.g)
  right_inv N := Geometry.determine (P.tensor.apply_symm_apply N.g)

theorem connection (M : X.Geometry) (p : U) (a i j : I) :
    (P.geometry M).gamma p a i j = (P.onPatch p).ring (M.gamma p a i j) :=
  (P.onPatch p).connection _ _ _ a i j

theorem riemann (M : X.Geometry) (p : U) (a b i j : I) :
    (P.geometry M).holonomyTensor p a b i j = (P.onPatch p).ring (M.riem p a b i j) := by
  have e : (P.geometry M).gamma p = fun a i j => (P.onPatch p).ring (M.gamma p a i j) :=
    funext fun a => funext fun i => funext fun j => P.connection M p a i j
  rw [Geometry.holonomyTensor, e]
  exact (P.onPatch p).riemann (M.gamma p) a b i j

theorem field_iff (Λ κ : X.Scalar) (S : X.Tensor) (M : X.Geometry) :
    M.einsteinTensor Λ = X.scale κ S ↔
    (P.geometry M).einsteinTensor (P.scalar Λ) = P.atlas.scale (P.scalar κ) (P.tensor S) := by
  rw [M.field_iff, ← (P.geometry M).loop_field_iff]
  exact forall_congr' fun p => ((P.onPatch p).field _ _ _ _ _ _).symm

/-- The actual sets of metric solutions correspond, including all inverse
data. Global existence of solutions with prescribed Cauchy data is separate. -/
def solutions (Λ κ : X.Scalar) (S : X.Tensor) :
    {M : X.Geometry // M.einsteinTensor Λ = X.scale κ S} ≃
    {N : P.atlas.Geometry // N.einsteinTensor (P.scalar Λ) =
      P.atlas.scale (P.scalar κ) (P.tensor S)} :=
  P.geometry.subtypeEquiv (P.field_iff Λ κ S)

end Presentation
end GR.Atlas
