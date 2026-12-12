import GR.BilinearMatch
import GR.PerfectPairing

/-!
# Intrinsic metrics and their coordinate criterion

A covector on one fibre is any function respecting all finite combinations
constructed by infinitesimal gluing. Nondegeneracy means every covector
has a unique metric dual. The definition tests generalized points at all
stages. No extension of a tangent vector to a global field is required.
-/

noncomputable section
namespace GR.Synthetic
open Fan GR.PerfectPairing

universe u
variable {X : Space.{u}} {I : Type} {A : Stage} {x : X.obj A}

def IsCovector (x : X.obj A) (a : TangentAt X x → A.ring) : Prop :=
  ∀ {L : Type} [Fintype L] (h : Preserves X (Fan.diagram A L)) (c : L → A.ring)
    (v : L → TangentAt X x), a (combine h c v) = ∑ i, c i * a (v i)

def AtMetric (g : Bilinear X) (x : X.obj A) : Prop :=
  (∀ v w : TangentAt X x, Bilinear.value g v w = Bilinear.value g w v) ∧
  ∀ a, IsCovector x a → ∃! w, ∀ v, Bilinear.value g v w = a v

def IsMetric (g : Bilinear X) : Prop := ∀ (A : Stage) (x : X.obj A), AtMetric g x

abbrev MetricTensor (X : Space.{u}) := {g : Bilinear X // IsMetric g}

structure Frame (x : X.obj A) (I : Type) where
  basis : TangentAt X x ≃ (I → A.ring)
  linear {L : Type} [Fintype L] (h : Preserves X (Fan.diagram A L)) (c : L → A.ring)
    (v : L → TangentAt X x) (i : I) :
    basis (combine h c v) i = ∑ j, c j * basis (v j) i

namespace Frame
variable (F : Frame (X:=X) x I) [Fintype I] [DecidableEq I]

def basisVector (i : I) : TangentAt X x := F.basis.symm (axis i)

theorem resolve (h : Preserves X (Fan.diagram A I)) (v : TangentAt X x) :
    combine h (F.basis v) F.basisVector = v := by
  apply F.basis.injective
  funext i
  rw [F.linear]
  simp [basisVector, axis]

theorem covector_components (h : Preserves X (Fan.diagram A I)) (a : TangentAt X x → A.ring)
    (ha : IsCovector x a) (v : TangentAt X x) :
    a v = form (fun i => a (F.basisVector i)) (F.basis v) :=
  (congrArg a (F.resolve h v)).symm.trans (ha h _ _)

omit [DecidableEq I] in
theorem covector (a : I → A.ring) : IsCovector x (fun v => form a (F.basis v)) := by
  intro L _ h c v
  simp only [form, F.linear, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

variable (g : Bilinear X) (b : I → I → A.ring)
  (rep : ∀ v w, Bilinear.value g v w = gram b (F.basis v) (F.basis w))

include rep in
theorem criterion (h : Preserves X (Fan.diagram A I)) :
    AtMetric g x ↔ ∃ k, Metric b k := by
  constructor
  · intro m
    apply metric_of_solves
    · intro v w
      simpa only [rep, Equiv.apply_symm_apply] using m.1 (F.basis.symm v) (F.basis.symm w)
    · intro a
      obtain ⟨w,hw,_⟩ := m.2 (fun v => form a (F.basis v)) (fun h => F.covector a h)
      refine ⟨F.basis w, fun v => ?_⟩
      simpa only [rep, Equiv.apply_symm_apply] using hw (F.basis.symm v)
  · rintro ⟨k,m⟩
    constructor
    · intro v w
      rw [rep,rep,symmetric _ m.symm]
    · intro a ha
      obtain ⟨w,hw,uniq⟩ := solve m (fun i => a (F.basisVector i))
      refine ⟨F.basis.symm w,fun v => ?_,fun t ht => ?_⟩
      · rw [rep,Equiv.apply_symm_apply,hw,F.covector_components h a ha v]
      · apply F.basis.injective
        rw [Equiv.apply_symm_apply]
        apply uniq
        intro v
        have he := ht (F.basis.symm v)
        rw [rep,F.covector_components h a ha,Equiv.apply_symm_apply] at he
        exact he

end Frame
end GR.Synthetic
