import GR.WindowIntegral

/-!
# Localization of integrals

Every point lies strictly inside a closed coordinate box in a prescribed
neighbourhood. Nonnegative smooth test functions of zero integral vanish
at every interior point. Thus integrals over subboxes separate smooth
natural scalars.
-/
noncomputable section
namespace GR.Synthetic.Cubical.Window
open GR.Smooth Set MeasureTheory
open scoped Topology
variable {n : ℕ} {U : Domain (Fin n)}

def Interior (w : Window U) (x : Point U) : Prop :=
  ∀ i, w.lo i < x.val i ∧ x.val i < w.hi i

theorem within (x : Point U) {S : Set (Coord n)} (h : S ∈ 𝓝 x.val) :
    ∃ w : Window U, w.Interior x ∧ Icc w.lo w.hi ⊆ S := by
  obtain ⟨r,hr,e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (U.isOpen.mem_nhds x.property) h)
  have b : Metric.closedBall x.val r = Icc (fun i => x.val i - r) (fun i => x.val i + r) := by
    rw [closedBall_pi _ hr.le, ← Set.pi_univ_Icc]
    simp only [Real.closedBall_eq_Icc]
  rw [b] at e
  refine ⟨⟨_,_,?_,fun y hy => (e hy).1⟩,?_,fun y hy => (e hy).2⟩
  · exact fun i => le_trans (sub_le_self _ hr.le) (le_add_of_nonneg_right hr.le)
  · exact fun _ => ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩

theorem around (x : Point U) : ∃ w : Window U, w.Interior x := by
  obtain ⟨w,h,_⟩ := within x Filter.univ_mem
  exact ⟨w,h⟩

theorem Interior.nhds {w : Window U} {x : Point U} (hx : w.Interior x) :
    Icc w.lo w.hi ∈ 𝓝 x.val := by
  rw [← Set.pi_univ_Icc]
  exact (set_pi_mem_nhds_iff (finite_univ) _).mpr fun i _ =>
    Icc_mem_nhds (hx i).1 (hx i).2

theorem positive {w : Window U} {x : Point U} (hx : w.Interior x) (f : Functions U)
    (nn : ∀ y : Point U, y.val ∈ Icc w.lo w.hi → 0 ≤ sample y f)
    (p : sample x f ≠ 0) : 0 < w.integrate f := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (w.integrable f)).mpr
  · have c := (readout_smooth f).continuousOn.continuousAt (U.isOpen.mem_nhds x.property)
    exact volume.measure_pos_of_mem_nhds (Filter.inter_mem
      (c.eventually_ne ((readout_at f x).trans_ne p)) hx.nhds)
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro y hy
    exact (nn ⟨y,w.inside hy⟩ hy).trans_eq (readout_at f ⟨y,w.inside hy⟩).symm

theorem detected {f : Functions U} {x : Point U} (h : 0 < sample x f) :
    ∃ w : Window U, 0 < w.integrate f := by
  have c := (readout_smooth f).continuousOn.continuousAt (U.isOpen.mem_nhds x.property)
  obtain ⟨w,hx,e⟩ := within x (c.preimage_mem_nhds (Ioi_mem_nhds
    (h.trans_eq (readout_at f x).symm)))
  refine ⟨w,positive hx f ?_ h.ne'⟩
  intro y hy
  have hp : 0 < readout f y.val := e hy
  exact hp.le.trans_eq (readout_at f y)

theorem separate {f g : Functions U} (e : ∀ w : Window U, w.integrate f = w.integrate g) :
    f = g := by
  apply sample_ext
  intro x
  apply le_antisymm <;> by_contra! l
  · obtain ⟨w,p⟩ := detected (x:=x) (f:=f-g) (by rw [map_sub]; exact sub_pos.mpr l)
    rw [map_sub,e,sub_self] at p
    exact (lt_irrefl _ p)
  · obtain ⟨w,p⟩ := detected (x:=x) (f:=g-f) (by rw [map_sub]; exact sub_pos.mpr l)
    rw [map_sub,e,sub_self] at p
    exact (lt_irrefl _ p)

end GR.Synthetic.Cubical.Window
