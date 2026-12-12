import GR.Minkowski
import GR.IntrinsicGeodesic

/-!
# Complete inertial motion

Every initial infinitesimal path in Minkowski spacetime determines a
straight line defined for all real times. All other free falls with
the same initial path agree as natural maps on connected intervals.
-/
noncomputable section
namespace GR.Synthetic.Minkowski
open GR.Smooth GR.Synthetic.Patch GR.Synthetic.Motion Set Cubical

def straight (a : ℝ) (p v : Vec Four) (t : ℝ) : Vec Four := p + (t-a) • v

theorem force_zero (x v w : Vec Four) : force (gamma eta eta) x v w = 0 := by
  funext i
  have e : Motion.value (0 : Functions space) x = 0 := by
    change readout 0 x = _
    rw [Cubical.readout_at _ (⟨x,mem_univ _⟩ : Point space),map_zero]
  simp [force,PerfectPairing.gram,flat_connection,e]

theorem straight_motion (J : Set ℝ) (a : ℝ) (p v : Vec Four) :
    Geodesic (gamma eta eta) J (straight a p v) (fun _ => v) := by
  intro t _
  refine ⟨mem_univ _,?_,?_⟩
  · have d := (((hasDerivAt_id' t).sub_const a).smul_const v).const_add p
    rw [one_smul] at d
    exact d
  · rw [force_zero]
    exact hasDerivAt_const _ _

theorem complete (a : ℝ) (z : Pt space body.tangent) :
    ∃ c : LineOf (J:=Set.univ) isOpen_univ (openSpace space),
      FreeFall (data inverse).connection c ∧
      (velocity isOpen_univ c).app (instant isOpen_univ (mem_univ a)) = z ∧
      (∀ t : ℝ, (track c).path t = straight a ((chartTangent space).component body z).1.val
        ((chartTangent space).component body z).2 t) ∧
      ∀ (J : Set ℝ) (o : IsOpen J), IsPreconnected J → ∀ (m : a ∈ J)
        (d : LineOf o (openSpace space)), FreeFall (data inverse).connection d →
        (velocity o d).app (instant o m) = z → d = c.comp (cut isOpen_univ o (subset_univ J)) := by
  let p := ((chartTangent space).component body z).1.val
  let v := ((chartTangent space).component body z).2
  obtain ⟨c,h,k,l⟩ := (straight_motion Set.univ a p v).asLine isOpen_univ
  have ip : straight a p v a = p := by simp [straight]
  refine ⟨c,h,(initial_iff (mem_univ a) z).mpr ⟨(k (mem_univ a)).trans ip,l (mem_univ a)⟩,
    fun t => k (mem_univ t),?_⟩
  intro J o conn m d hd init
  obtain ⟨e,f⟩ := (initial_iff m z).mp init
  have r := (freeFall_equation (gamma eta eta) d).mp hd
  have b := (r.unique (straight_motion J a p v) o conn m (e.trans ip.symm) f).1
  apply track_ext
  intro t ht
  exact (b ht).trans (((k (mem_univ t)).symm).trans
    ((track_restriction c o (subset_univ J)) ht).symm)

end GR.Synthetic.Minkowski
