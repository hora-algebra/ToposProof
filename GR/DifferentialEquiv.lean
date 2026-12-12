import GR.LoopCurvature

/-!
# Changing the realization of a coordinate ring

A differential ring equivalence preserves and reflects local fields.
This is separate from a change of frame. Both operations commute in the
overlap comparison below.
-/

namespace GR
universe u v w x y

variable {I : Type u} [Fintype I] [DecidableEq I]
  {X : Patch.{u,v} I} {Y : Patch.{u,w} I} {U : Patch.{u,x} I} {V : Patch.{u,y} I}

structure DifferentialEquiv (X : Patch.{u,v} I) (Y : Patch.{u,w} I) where
  ring : X.ring ≃+* Y.ring
  comm (i : I) (f : X.ring) : Y.d i (ring f) = ring (X.d i f)

namespace DifferentialEquiv
variable (e : DifferentialEquiv X Y)

def symm : DifferentialEquiv Y X where
  ring := e.ring.symm
  comm i f := by
    apply e.ring.injective
    rw [← e.comm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

def tensor (g : I → I → X.ring) (i j : I) : Y.ring := e.ring (g i j)

theorem metric {g h : I → I → X.ring} (m : Metric g h) :
    Metric (e.tensor g) (e.tensor h) where
  symm i j := congrArg e.ring (m.symm i j)
  invSymm i j := congrArg e.ring (m.invSymm i j)
  inv i j := by
    simpa only [tensor, map_sum, map_mul, apply_ite e.ring, map_one, map_zero] using
      congrArg e.ring (m.inv i j)

omit [DecidableEq I] in
theorem connection (g h : I → I → X.ring) (half : X.ring) (a i j : I) :
    christoffel Y.d (e.tensor g) (e.tensor h) (e.ring half) a i j =
      e.ring (christoffel X.d g h half a i j) := by
  simp only [christoffel, tensor, e.comm, map_sum, map_mul, map_add, map_sub]

theorem riemann (Γ : I → I → I → X.ring) (a b i j : I) :
    loopR Y.partials (fun q s t => e.ring (Γ q s t)) a b i j =
      e.ring (curvature X.d Γ a b i j) := by
  simp only [loopR_eq, curvature, e.comm, map_sum, map_mul, map_add, map_sub]

theorem einstein_loop (g h : I → I → X.ring) (half Λ : X.ring) :
    einstein (e.tensor g) (e.tensor h) (ricci (loopR Y.partials
      (christoffel Y.d (e.tensor g) (e.tensor h) (e.ring half)))) (e.ring half) (e.ring Λ) =
    e.tensor (einstein g h (ricci (curvature X.d (christoffel X.d g h half))) half Λ) := by
  funext i j
  simp only [einstein, trace, ricci, loopR_eq, curvature, e.connection, e.comm]
  simp only [tensor, einstein, trace, ricci, curvature, map_sum, map_mul, map_add, map_sub]

theorem field (g h t : I → I → X.ring) (half Λ κ : X.ring) :
    Field (e.tensor g) (e.tensor h) (ricci (loopR Y.partials
      (christoffel Y.d (e.tensor g) (e.tensor h) (e.ring half)))) (e.tensor t)
      (e.ring half) (e.ring Λ) (e.ring κ) ↔
    Field g h (ricci (curvature X.d (christoffel X.d g h half))) t half Λ κ := by
  unfold Field
  rw [e.einstein_loop]
  simp only [tensor, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

def change (s : DifferentialEquiv U V) (r : Restriction X U) : Restriction Y V where
  f := (s.ring.toRingHom.comp r.f).comp e.ring.symm.toRingHom
  J := s.tensor r.J
  K := s.tensor r.K
  chart := by
    constructor
    · intro i f
      obtain ⟨x,rfl⟩ := e.ring.surjective f
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply, e.comm, s.comm, r.chart.chain, map_sum, map_mul, tensor]
    · intro a i j
      simp only [tensor, s.comm, r.chart.mixed a i j]
    · intro i j
      simpa only [tensor, map_sum, map_mul, apply_ite s.ring, map_one, map_zero] using
        congrArg s.ring (r.chart.jk i j)
    · intro i j
      simpa only [tensor, map_sum, map_mul, apply_ite s.ring, map_one, map_zero] using
        congrArg s.ring (r.chart.kj i j)

variable (s : DifferentialEquiv U V) (r : Restriction X U)

theorem change_apply (a : X.ring) : (e.change s r).f (e.ring a) = s.ring (r.f a) := by
  change s.ring (r.f (e.ring.symm (e.ring a))) = _
  rw [RingEquiv.symm_apply_apply]

theorem change_pull (g : I → I → X.ring) :
    pull (e.change s r).f (e.change s r).J (e.tensor g) = s.tensor (pull r.f r.J g) := by
  funext i j
  simp only [pull, tensor, change_apply, map_mul, map_sum]
  rfl

end DifferentialEquiv
end GR
