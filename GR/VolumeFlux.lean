import GR.VolumeElement

/-!
# From an infinitesimal divergence to a differential form

Read a scalar on ordinary points to integrate it. Equality of these
readings on an open chart reflects equality of the original natural
scalars, including their values on thickened points.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth
open scoped ContDiff Topology
variable {n : ℕ} {U : Domain (Fin n)}

def sample (x : Point U) : Functions U →+* ℝ :=
  (eval x).comp (smoothEquiv U).symm.toRingHom

def readout (f : Functions U) : Coord n → ℝ := extFn ((smoothEquiv U).symm f).val

theorem readout_at (f : Functions U) (x : Point U) :
    readout f x.val = sample x f := ext_val _ x

theorem sample_ext {f g : Functions U} (e : ∀ x : Point U, sample x f = sample x g) :
    f = g := (smoothEquiv U).symm.injective (Smooth.ext e)

theorem sample_diff (f : Functions U) (x : Point U) (i : Fin n) :
    sample x (Synthetic.diff i f) = fderiv ℝ (readout f) x.val (dir i) := by
  obtain ⟨f,rfl⟩ := (smoothEquiv U).surjective f
  rw [diff_eq,readout,RingEquiv.symm_apply_apply]
  change eval x ((smoothEquiv U).symm (smoothEquiv U (d i f))) = _
  rw [RingEquiv.symm_apply_apply,d_apply]

theorem readout_smooth (f : Functions U) : ContDiffOn ℝ ∞ (readout f) U.carrier :=
  smooth _

def volumeForm (f : Functions U) : Form (openSpace U) n :=
  Form.lift U (fun x => readout f x • orientedVolume n)
    ((readout_smooth f).smul contDiffOn_const)

theorem volume_value (f : Functions U) (x : Point U) :
    Form.ordinary (volumeForm f) x.val dir = sample x f := by
  rw [volumeForm,Form.lift_apply,readout_at]
  simp [oriented_basis]

variable {V : Domain (Fin (n+1))}

def current (P : Fin (n+1) → Functions V) : Form (openSpace V) n :=
  Form.lift V (fun x => (orientedVolume (n+1)).curryLeft (fun i => readout (P i) x))
    ((orientedVolume (n+1)).curryLeft.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr (fun i => readout_smooth (P i))))

theorem current_at (P : Fin (n+1) → Functions V) (i : Fin (n+1)) (x : Point V) :
    Form.ordinary (current P) x.val (i.removeNth dir) = Box.sign i * sample x (P i) := by
  rw [current,Form.lift_apply,volume_face,readout_at]

theorem sign_twice (i : Fin (n+1)) (v : ℝ) : Box.sign i * (Box.sign i * v) = v := by
  rw [← mul_assoc,Box.sign,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

def divergence (P : Fin (n+1) → Functions V) : Functions V :=
  ∑ i, Synthetic.diff i (P i)

theorem current_divergence (P : Fin (n+1) → Functions V) :
    Form.exterior (current P) = volumeForm (divergence P) := by
  apply Form.ext
  intro x
  apply top_ext
  let b : Box (n+1) := ⟨V,x.val,x.val,le_rfl,by simp [x.property]⟩
  rw [volume_value,divergence,map_sum]
  refine (b.divergence (current P) x.val x.property).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : b.flux (current P) i =ᶠ[𝓝 x.val] readout (P i) := by
    filter_upwards [V.isOpen.mem_nhds x.property] with y hy
    unfold Box.flux Box.component
    rw [current_at P i ⟨y,hy⟩,sign_twice,readout_at _ ⟨y,hy⟩]
  rw [e.fderiv_eq,sample_diff]

end GR.Synthetic.Cubical
