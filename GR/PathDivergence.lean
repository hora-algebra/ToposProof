import GR.PathCovariant
import GR.PairTrace

/-!
# Divergence without coordinates

Fix the last argument of the measured derivative. The perfect pairing
raises the first slot. The trace of this endomorphism, tested in every
finite frame, is the divergence evaluated on the fixed argument.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth GR.PerfectPairing
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {A : Stage} {x : X.obj A}

def Connector.DivergesAt (K : Connector X) (h : K.Complete) (g t : Bilinear X)
    (w : TangentAt X x) (r : A.ring) : Prop :=
  ∃ L : TangentAt X x → TangentAt X x,
    (∀ a b, g.value a (L b) = K.slope h t a b w) ∧ HasTrace L r

theorem Connector.divergence_unique (K : Connector X) (h : K.Complete) (g : MetricTensor X)
    (frame : Framed X) {t : Bilinear X} {w : TangentAt X x} {r s : A.ring}
    (u : K.DivergesAt h g.val t w r) (v : K.DivergesAt h g.val t w s) : r = s := by
  obtain ⟨L,hL,l⟩ := u
  obtain ⟨N,hN,n⟩ := v
  have e : L = N := by
    funext b
    apply separates g frame
    intro a
    exact ((g.property A x).1 _ _).trans ((hL a b).trans
      ((hN a b).symm.trans ((g.property A x).1 _ _)))
  subst N
  exact HasTrace.unique frame l n

def Conserved (g : MetricTensor X) (t : Bilinear X) : Prop :=
  ∃ (K : Connector X) (_ : K.LeviCivita g.val) (h : K.Complete),
    ∀ (A : Stage) (x : X.obj A) (w : TangentAt X x), K.DivergesAt h g.val t w 0

private theorem trace_direction {I R S : Type*} [Fintype I] [CommRing R] [CommRing S]
    (d : I → S → S) (Γ : I → I → I → S) (h t : I → I → S)
    (f : S →+* R) (w : I → R) :
    trace (fun i j => f (h i j)) (fun k i => ∑ j, f (cov2 d Γ t k i j) * w j) =
      form (fun j => f (div d Γ h t j)) w := by
  simp only [trace,form,div,map_sum,map_mul,Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

namespace Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {p : M}
  (g : MetricTensor (glued I M)) (t : Bilinear (glued I M))

def chartDiv (p : M) (j : I) : Functions (Smooth.Manifold.patch I p) :=
  div Synthetic.diff ((fromPaths g).gamma p) ((fromPaths g).h p) ((bilinear I M t).val p) j

theorem divergence_read (z : Here I p A) (w : TangentAt (glued I M) ((into I p).app z)) :
    (connection g).DivergesAt (horizontal_exists g) g.val t w
      (form (fun j => Grid.read z (chartDiv g t p j)) ((localFrame z).basis w)) := by
  let R := fun k i => ∑ j, derivativeAt g t z k i j * (localFrame z).basis w j
  have e : trace (inverseAt g z) R =
      form (fun j => Grid.read z (chartDiv g t p j)) ((localFrame z).basis w) :=
    trace_direction Synthetic.diff ((fromPaths g).gamma p) ((fromPaths g).h p)
      ((bilinear I M t).val p) (Grid.read z) ((localFrame z).basis w)
  rw [← e]
  exact (localFrame z).contractAt (glued_fans I M) g.val
    (fun a b => (connection g).slope (horizontal_exists g) t a b w)
    _ _ R (inverse_law g z) (local_gram g.val z) (fun a b => slope_components g t z a b w)

theorem conserved_iff : Conserved g t ↔ ∀ p j, chartDiv g t p j = 0 := by
  constructor
  · rintro ⟨K,lc,lift,zero⟩
    have eq := K.unique _ (connection g) lc (compatible g) g.property
      (separates g (frames I M)) (squares I M)
    subst K
    intro p j
    let U := Smooth.Manifold.patch I p
    let z : Here I p (chartStage U) := genericPoint U
    let w := (localFrame z).basis.symm (axis j)
    have e := (connection g).divergence_unique (horizontal_exists g) g (frames I M)
      (divergence_read g t z w) (zero _ _ w)
    rw [show (localFrame z).basis w = axis j from Equiv.apply_symm_apply _ _,coordinate] at e
    apply (smoothEquiv U).symm.injective
    rw [map_zero]
    exact e
  · intro e
    refine ⟨connection g,compatible g,horizontal_exists g,?_⟩
    intro A y w
    obtain ⟨p,z,rfl⟩ := representatives y
    have k := divergence_read g t z w
    simp only [e,map_zero,form,mul_zero,Finset.sum_const_zero] at k
    exact k

end Spacetime
end GR.Synthetic
