import GR.SmoothEvolution

/-!
# Uniqueness on an entire interval

A continuous solution cannot leave the coincidence set without
first meeting its boundary. Local uniqueness keeps that set open.
This argument needs no global Lipschitz bound on the vector field.
-/
noncomputable section
namespace GR.Evolution
open Set Filter
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {J : Set ℝ} {F : E → E} {u v : ℝ → E} {a : ℝ}

omit [NormedSpace ℝ E] in
theorem local_to_global (o : IsOpen J) (c : IsPreconnected J) (m : a ∈ J)
    (hu : ∀ t ∈ J, ContinuousAt u t) (hv : ∀ t ∈ J, ContinuousAt v t)
    (step : ∀ t ∈ J, u t = v t → u =ᶠ[𝓝 t] v) (e : u a = v a) :
    EqOn u v J := by
  let S := {t ∈ J | u t = v t}
  have op : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht =>
    inter_mem (o.mem_nhds ht.1) (step t ht.1 ht.2)
  have cl : closure S ∩ J ⊆ S := by
    rintro t ⟨h,ht⟩
    refine ⟨ht,?_⟩
    by_contra k
    have r := ((hu t ht).sub (hv t ht)).eventually_ne (sub_ne_zero.mpr k)
    exact (mem_closure_iff_frequently.mp h) (r.mono fun y d hy => d (sub_eq_zero.mpr hy.2))
  exact fun _ ht => (c.subset_of_closure_inter_subset op ⟨a,m,m,e⟩ cl ht).2

theorem Solves.unique (h : Solves U F J u) (k : Solves U F J v)
    (s : ContDiffOn ℝ ∞ F U) (op : IsOpen U) (o : IsOpen J) (c : IsPreconnected J)
    (m : a ∈ J) (e : u a = v a) : EqOn u v J :=
  local_to_global o c m (fun _ ht => (h _ ht).2.continuousAt) (fun _ ht => (k _ ht).2.continuousAt)
    (fun _ ht => h.unique_near k s op (o.mem_nhds ht)) e

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem fst_deriv {t : ℝ} {g : ℝ → E × D} {d : E × D} (h : HasDerivAt g d t) :
    HasDerivAt (fun t => (g t).1) d.1 t :=
  (ContinuousLinearMap.fst ℝ E D).hasFDerivAt.comp_hasDerivAt t h

theorem snd_deriv {t : ℝ} {g : ℝ → E × D} {d : E × D} (h : HasDerivAt g d t) :
    HasDerivAt (fun t => (g t).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ E D).hasFDerivAt.comp_hasDerivAt t h

end GR.Evolution
